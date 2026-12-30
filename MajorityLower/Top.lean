import MajorityLower.Geometry

/-! The account at a common true input. -/
open Finset
namespace MajorityLower
noncomputable section
variable {n : ℕ} {f g : Fn n} {T : Cube n} {i j : Fin n}

def takeSide (f g : Fn n) (v : Cube n) (j : Fin n) :=
  share (deg g v) (cnt g f (flip v j)) (cnt f g (flip v j)) +
    ∑ k ∈ bot f g v, offer (deg g v) (cnt g f (flip v k))

def request (f g : Fn n) (v T : Cube n) :=
  ∑ j ∈ mid g f T, takeSide f g v j

def credit (f g : Fn n) (T v : Cube n) :=
  θ * gain (deg f T) (deg (meet f g) T) (deg f v)

def invoice (f g : Fn n) (T : Cube n) :=
  ∑ i ∈ mid f g T, (request f g (flip T i) T + credit f g T (flip T i))

def shared (f g : Fn n) (T : Cube n) :=
  ∑ k ∈ bot f g T, budget (deg f (flip T k)) (deg g (flip T k))

theorem takeSide_nn (f g : Fn n) (v : Cube n) (j : Fin n) : 0 ≤ takeSide f g v j :=
  add_nonneg (share_nn (deg_nn _ _) (cnt_nn _ _ _) (cnt_nn _ _ _))
    (sum_nonneg fun _ _ => offer_nn (deg_nn _ _) _)

theorem request_nn (f g : Fn n) (v T : Cube n) : 0 ≤ request f g v T :=
  sum_nonneg fun _ _ => takeSide_nn _ _ _ _

theorem credit_nn (f g : Fn n) (T v : Cube n) : 0 ≤ credit f g T v :=
  mul_nonneg θ_nn (le_max_right _ _)

theorem invoice_nn (f g : Fn n) (T : Cube n) : 0 ≤ invoice f g T :=
  sum_nonneg fun _ _ => add_nonneg (request_nn _ _ _ _) (credit_nn _ _ _ _)

theorem shared_nn (f g : Fn n) (T : Cube n) : 0 ≤ shared f g T :=
  sum_nonneg fun _ _ => budget_nn (deg_nn _ _)

theorem budget_swap (x y : ℝ) : budget x y = budget y x := by unfold budget; rw [max_comm]

theorem shared_swap (f g : Fn n) (T : Cube n) : shared f g T = shared g f T := by
  unfold shared; rw [bot_symm f g]
  exact sum_congr rfl (fun _ _ => budget_swap _ _)

theorem side_bound (law : PoolLaw) (hf : Mono f) (hg : Mono g)
    (h : f T = false) (k : g T = true) :
    ∑ i ∈ top f g T, request f g T (flip T i) ≤ (1-θ)*deg g T ^ q +
      ∑ j ∈ bot f g T, feed (cnt g f (flip T j)) (cnt f g (flip T j)) := by
  unfold request
  rw [square_sum hf hg h k (takeSide f g T)]
  have e := side_cost law (bot f g T) (fun j => cnt g f (flip T j)) (fun j => cnt f g (flip T j))
    (fun _ _ => cnt_nn _ _ _) (fun _ _ => cnt_nn _ _ _)
  have he : ((bot f g T).card : ℝ) = deg g T := by rw [bot_side hf hg h k]; rfl
  dsimp only at e
  rw [he] at e
  exact e

theorem top_to_side (h : f T = true) (k : g T = true) (i : Fin n) :
    i ∈ top f g (flip T i) := by simp [h,k]

theorem corner (hf : Mono f) (hg : Mono g) (h : f T = true) (k : g T = true)
    (hi : i ∈ mid f g T) (hj : j ∈ mid g f T) :
    j ∈ bot f g (flip T i) ∧ i ∈ mid g f (flip (flip T i) j) := by
  obtain ⟨a,b⟩ := mem_mid.mp hi
  have e := side_index hf hg a b (top_to_side h k i)
  rw [flip_flip] at e
  exact mem_filter.mp (e ▸ hj : j ∈ (bot f g (flip T i)).filter
    (fun j => i ∈ mid g f (flip (flip T i) j)))

def cost (f g : Fn n) (T : Cube n) := ∑ j ∈ bot f g T, δ*deg f (flip T j)^p/deg g T^2

theorem cost_le {f g : Fn n} {T : Cube n} (h : f T = true) (k : g T = true)
    (ha : 0 < cnt f g T) (hb : 0 < cnt g f T)
    (hh : deg f T ≤ 3*deg g T ∧ deg g T ≤ 3*deg f T) :
    cost f g T + cost g f T ≤ shared f g T / (cnt f g T * cnt g f T) := by
  have ma : cnt f g T ≤ deg f T := by rw [deg_high h g]; simp
  have mb : cnt g f T ≤ deg g T := by rw [deg_high k f]; simp
  rw [le_div_iff₀ (mul_pos ha hb), mul_comm, cost, cost, bot_symm g f,
    ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun _ _ => shared_budget ha.le hb.le ma mb (ha.trans_le ma) (hb.trans_le mb)
    hh (deg_nn _ _) (deg_nn _ _)

theorem one_branch (hf : Mono f) (hg : Mono g) (h : f T = true) (k : g T = true)
    (hi : i ∈ mid f g T) (hj : j ∈ mid g f T) :
    let W := flip (flip T i) j
    let x := cnt g f W
    let y := cnt f g W
    let A := deg f T
    let B := deg g T
    let c := ((bot f g T).card : ℝ)
    let H := deg (meet f g) T
    let b := cnt g f T
    let l := share B x y + θ * (gain A H x / b)
    let R := takeSide f g (flip T i) j + credit f g T (flip T i) / b
    l ≤ R ∧ l + lam*c*B^(r-1) ≤ R + cost f g T := by
  intro W x y A B c H b l R
  obtain ⟨hU,kU⟩ := mem_mid.mp hi
  obtain ⟨hj',hi'⟩ := corner hf hg h k hi hj
  have hT := top_to_side h k i
  have hb : 0 < b := cnt_pos hj
  have hB : 0 < B := hb.trans_le (by
    dsimp [B,b]; rw [deg_high k f]; simp)
  have hd := side_deg hf hg hU kU hT
  rw [flip_flip] at hd
  have hs := shared_subset hf hg hU kU hT
  rw [flip_flip] at hs
  have hn : c ≤ B := by
    unfold B c; rw [deg_high k f, bot_symm g f]; exact le_add_of_nonneg_left (cnt_nn _ _ _)
  have hx : 0 < x := cnt_pos hi'
  have he : θ * (gain A H x / b) ≤ credit f g T (flip T i) / b := by
    have hm : x ≤ deg f (flip T i) := restore_deg hf hg hU kU hj'
    rw [credit, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ θ_nn
    apply div_le_div_of_nonneg_right _ hb.le
    refine max_le_max (sub_le_sub ?_ le_rfl) le_rfl
    exact Real.rpow_le_rpow (le_min (deg_nn _ _) hx.le) (min_le_min le_rfl hm) p_pos.le
  have hz (l : Fin n) (hl : l ∈ bot f g T) :
      cnt g f (flip (flip T i) l) ≤ deg f (flip T l) := by
    have z := shared_deg hf hg hU kU hT (j := l)
    rw [flip_flip] at z
    exact z hl
  have hh := shared_gain hs (X := fun l => cnt g f (flip (flip T i) l))
    (Z := fun l => deg f (flip T l)) (fun _ _ => cnt_nn _ _ _) hz hB hd hn hx (y := y)
  have hp : share B x y ≤ takeSide f g (flip T i) j :=
    (share_mono hB.le hd hx.le _).trans (le_add_of_nonneg_right
      (sum_nonneg fun _ _ => offer_nn (deg_nn _ _) _))
  constructor
  · exact add_le_add hp he
  · change share B x y + lam*c*B^(r-1) ≤ takeSide f g (flip T i) j + cost f g T at hh
    unfold l R; linarith only [he, hh]

def slot (f g : Fn n) (T : Cube n) (i j : Fin n) : ℝ :=
  takeSide f g (flip T i) j + credit f g T (flip T i) / cnt g f T

theorem slots (f g : Fn n) (T : Cube n) (h : 0 < cnt g f T) :
    ∑ i ∈ mid f g T, ∑ j ∈ mid g f T, slot f g T i j = invoice f g T := by
  apply sum_congr rfl; intro i _
  unfold slot request
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← show cnt g f T = ((mid g f T).card : ℝ) from rfl,
      mul_div_cancel₀ _ h.ne']

def deficit (f g : Fn n) (T : Cube n) : ℝ :=
  deg (meet f g) T ^ q - deg f T ^ q - deg g T ^ q

set_option maxHeartbeats 800000 in
theorem one_square (law : SquareLaw) (hf : Mono f) (hg : Mono g)
    (h : f T = true) (k : g T = true) (hi : i ∈ mid f g T) (hj : j ∈ mid g f T) :
    (rho^2 * deficit f g T - shared f g T) / (cnt f g T * cnt g f T) ≤
      slot f g T i j + slot g f T j i := by
  have ha := cnt_pos hi
  have hb := cnt_pos hj
  have he := one_branch hf hg h k hi hj
  have he' := one_branch hg hf k h hj hi
  have hx := cnt_pos (corner hf hg h k hi hj).2
  have hy := cnt_pos (corner hg hf k h hj hi).2
  rw [flip_comm T j i] at hy
  dsimp only at he he'
  rw [flip_comm T j i, bot_symm g f, meet_symm g f] at he'
  have l := law _ _ ((bot f g T).card : ℝ) _ _ ha hb (by positivity) hx hy
  dsimp only at l
  rw [← deg_meet_high h k, ← deg_high h g, ← bot_symm g f, ← deg_high k f] at l
  rw [mul_comm (cnt f g T * cnt g f T)] at l
  have ld := (div_le_iff₀ (mul_pos ha hb)).mpr l
  rw [sub_div]
  unfold deficit slot
  by_cases hh : deg f T ≤ 3*deg g T ∧ deg g T ≤ 3*deg f T
  · rw [ite_eq_left hh, bot_symm g f] at ld
    linarith only [ld, he.2, he'.2, cost_le h k ha hb hh]
  · rw [ite_eq_right hh] at ld
    linarith only [ld, he.1, he'.1, div_nonneg (shared_nn f g T) (mul_pos ha hb).le]

theorem top_bound (law : SquareLaw) (hf : Mono f) (hg : Mono g)
    (h : f T = true) (k : g T = true) :
    rho^2 * deficit f g T ≤ invoice f g T + invoice g f T + shared f g T := by
  have no (f g : Fn n) (h : f T = true) (k : g T = true)
      (hz : cnt f g T = 0) : deficit f g T ≤ 0 := by
    have e : deg (meet f g) T = deg g T := by
      rw [deg_meet_high h k, hz, zero_add, deg_high k f, bot_symm]
    unfold deficit
    rw [e]
    linarith only [Real.rpow_nonneg (deg_nn f T) q]
  have simple (e : deficit f g T ≤ 0) :
      rho^2 * deficit f g T ≤ invoice f g T + invoice g f T + shared f g T :=
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) e).trans
      (add_nonneg (add_nonneg (invoice_nn _ _ _) (invoice_nn _ _ _)) (shared_nn _ _ _))
  rcases (cnt_nn f g T).eq_or_lt with ha|ha
  · exact simple (no _ _ h k ha.symm)
  rcases (cnt_nn g f T).eq_or_lt with hb|hb
  · apply simple
    have l := no _ _ k h hb.symm
    rw [deficit, meet_symm] at l; unfold deficit; linarith
  have z := sum_le_sum (s := mid f g T) (fun i hi => sum_le_sum (s := mid g f T)
    (fun j hj => one_square law hf hg h k hi hj))
  simp only [sum_const, nsmul_eq_mul, sum_add_distrib] at z
  rw [slots f g T hb, sum_comm (s := mid f g T) (t := mid g f T), slots g f T ha] at z
  apply sub_le_iff_le_add.mp
  convert z using 1
  unfold cnt at ha hb ⊢
  field_simp
end
end MajorityLower
