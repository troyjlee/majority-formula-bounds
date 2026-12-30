import ExplicitMajority.Printer.Generator

/-!
# Handling a finite initial range on the machine

For a fixed query, a finite statement can test its complete bit string and print a
fixed answer on a match. On a mismatch it restores every inspected bit and delegates
to the old program. Iterating this construction removes an arbitrary fixed lower
cutoff in a running-time proof. The statements can be large but are independent of
the input length once the cutoff is fixed.
-/

namespace ExplicitMajority.Printer

open Turing TM2.Stmt Polynomial

theorem query_injective : Function.Injective encodeQuery := by
  intro q r e
  have h := readQuery_encodeQuery q []
  rw [e, readQuery_encodeQuery] at h
  simpa using h.symm

namespace Program

variable {K S L : Type} [DecidableEq K]

def single (i : K) (x : List Bool) : K → List Bool := fun j => if j = i then x else []

@[simp] theorem single_self (i : K) (x : List Bool) : single i x i = x := by simp [single]

@[simp] theorem single_nil (i : K) : single i [] = fun _ => [] := by funext j; simp [single]

@[simp] theorem single_update (i : K) (x y : List Bool) :
    Function.update (single i x) i y = single i y := by
  funext j
  by_cases h : j = i <;> simp [single, h]

def putWord (o : K) : List Bool → BitStmt K L S → BitStmt K L S
  | [], p => p
  | b :: bs, p => putWord o bs (push o (fun _ => b) p)

theorem putWord_step (o : K) (x : List Bool) (p : BitStmt K L S) (s : S) :
    TM2.stepAux (putWord o x p) s (fun _ => []) = TM2.stepAux p s (single o x) := by
  induction x generalizing p with
  | nil => rw [single_nil]; rfl
  | cons b bs ih => rw [putWord, ih]; simp

abbrev Test (K L S : Type) := BitStmt K L (S × Option Bool)

def testWord (i : K) : List Bool → Test K L S → Test K L S → Test K L S
  | [], yes, no =>
    peek i (fun s b => (s.1, b))
      (branch (fun s => s.2.isNone) yes (load (fun s => (s.1, none)) no))
  | b :: bs, yes, no =>
    peek i (fun s a => (s.1, a))
      (branch (fun s => s.2 == some b)
        (pop i (fun s _ => (s.1, none)) (testWord i bs yes (push i (fun _ => b) no)))
        (load (fun s => (s.1, none)) no))

theorem testWord_step (i : K) (w x : List Bool) (yes no : Test K L S) (s : S) :
    TM2.stepAux (testWord i w yes no) (s, none) (single i x) =
      if x = w then TM2.stepAux yes (s, none) (fun _ => [])
      else TM2.stepAux no (s, none) (single i x) := by
  induction w generalizing x no with
  | nil =>
    cases x with
    | nil => rw [single_nil]; rfl
    | cons b x => simp [testWord]
  | cons b w ih =>
    cases x with
    | nil => simp [testWord]
    | cons a x =>
      by_cases h : a = b
      · subst a
        simp only [testWord, TM2.stepAux, single_self, List.head?_cons, beq_self_eq_true,
          Bool.cond_true, List.tail_cons, single_update, ih]
        simp
      · simp [testWord, h]

def patch (A : Program K) (i o : K) (w v : List Bool) : Program K where
  Label := Option A.Label
  State := A.State × Option Bool
  init := (A.init, none)
  main := none
  code
    | none => testWord i w (putWord o v halt) (goto (fun _ => some A.main))
    | some l => translate some Prod.fst (fun s => (s, none)) none (A.code l)

theorem patch_hit (A : Program K) (i o : K) (w v : List Bool) :
    (A.patch i o w v).Computes i o w v 1 := by
  apply Runs.one
  change some (TM2.stepAux (testWord i w (putWord o v halt)
    (goto (fun _ => some A.main))) (A.init, none) (single i w)) = _
  rw [testWord_step, ite_eq_left rfl, putWord_step]
  rfl

theorem patch_miss (A : Program K) {i o : K} {x y w : List Bool} (v : List Bool)
    {t : ℕ} (hne : x ≠ w) (h : A.Computes i o x y t) :
    (A.patch i o w v).Computes i o x y (1+t) := by
  let B := A.patch i o w v
  let φ := embed (K := K) (L := A.Label) some (fun s : A.State => (s, (none : Option Bool))) none
  have step : Runs (TM2.step B.code) (B.start i x) (φ (A.start i x)) 1 := by
    apply Runs.one
    change some (TM2.stepAux (testWord i w (putWord o v halt)
      (goto (fun _ => some A.main))) (A.init, none) (single i x)) = _
    rw [testWord_step, ite_eq_right hne]
    rfl
  have rest := Runs.lift _ (embed_step some Prod.fst (fun s => (s, (none : Option Bool)))
    (fun _ => rfl) none A.code B.code (fun _ => rfl)) h
  exact step.trans rest

def Covers (i o : K) (f : Query → List Bool) (P : Query → Prop) : Prop :=
  ∃ (A : Program K) (p : Polynomial ℕ), ∀ q, P q →
    A.Computes i o (encodeQuery q) (f q) (p.eval (encodeQuery q).length)

theorem Covers.extend {i o : K} {f : Query → List Bool} {P : Query → Prop}
    (h : Covers i o f P) (l : List Query) : Covers i o f (fun q => q ∈ l ∨ P q) := by
  induction l with
  | nil => simpa using h
  | cons a l ih =>
    obtain ⟨A, p, ha⟩ := ih
    refine ⟨A.patch i o (encodeQuery a) (f a), C 1 + p, ?_⟩
    intro q hq
    rw [eval_add, eval_C]
    by_cases he : q = a
    · subst q
      exact Runs.mono (A.patch_hit _ _ _ _) (Nat.le_add_right _ _)
    · have hn : encodeQuery q ≠ encodeQuery a := fun h' => he (query_injective h')
      exact A.patch_miss _ hn (ha q (by simpa [he] using hq))

def exceptions (N : ℕ) : List Query :=
  (List.range N).flatMap fun n => (List.finRange n).map (fun j => ⟨n, j⟩)

theorem Covers.of_cutoff {i o : K} {f : Query → List Bool} {N : ℕ}
    (h : Covers i o f (fun q => N ≤ q.1)) : Covers i o f (fun _ => True) := by
  obtain ⟨A, p, ha⟩ := h.extend (exceptions N)
  refine ⟨A, p, fun q _ => ha q ?_⟩
  rcases q with ⟨n, j⟩
  rcases lt_or_ge n N with hn | hn
  · exact .inl (List.mem_flatMap.mpr ⟨n, List.mem_range.mpr hn,
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)
  · exact .inr hn

end Program

end ExplicitMajority.Printer

namespace ExplicitMajority.Global.Scheme

open Printer Filter

/-- It suffices to generate the large-input circuit for all sufficiently large
arities. The machine itself handles the elementary exact branch. -/
theorem generationTime_of_eventually (S : Scheme) (A : Program Unfold.Stack)
    (i : Unfold.Stack) (p : Polynomial ℕ)
    (h : ∀ᶠ n : ℕ in atTop, ∀ j : Fin n, A.Computes i .tape (encodeQuery ⟨n, j⟩)
      ((S.construction n).circuit n j).compile (p.eval (encodeQuery ⟨n, j⟩).length)) :
    S.GenerationTime := by
  obtain ⟨N, hn⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop S.cutoff))
  have cover : Program.Covers i .tape S.code (fun q => N ≤ q.1) := by
    refine ⟨A, p, fun q hq => ?_⟩
    rw [code, circuit, ite_eq_left (hn _ hq).2]
    exact (hn _ hq).1 q.2
  obtain ⟨A', p', ha⟩ := cover.of_cutoff
  exact ⟨A', i, p', fun q => ha q trivial⟩

end ExplicitMajority.Global.Scheme
