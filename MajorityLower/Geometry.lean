import MajorityLower.Payments

/-! Four states, with the first coordinate false on the distinguished side.
All the statements for the opposite side are obtained by swapping the functions. -/
open Finset
namespace MajorityLower
noncomputable section
variable {n : ℕ} {f g : Fn n} {v : Cube n} {i j : Fin n}

def mid (f g : Fn n) (v : Cube n) :=
  univ.filter fun i => f (flip v i) = false ∧ g (flip v i) = true
def bot (f g : Fn n) (v : Cube n) :=
  univ.filter fun i => f (flip v i) = false ∧ g (flip v i) = false
def top (f g : Fn n) (v : Cube n) :=
  univ.filter fun i => f (flip v i) = true ∧ g (flip v i) = true

@[simp] theorem mem_mid : i ∈ mid f g v ↔ f (flip v i) = false ∧ g (flip v i) = true := by
  simp [mid]
@[simp] theorem mem_bot : i ∈ bot f g v ↔ f (flip v i) = false ∧ g (flip v i) = false := by
  simp [bot]
@[simp] theorem mem_top : i ∈ top f g v ↔ f (flip v i) = true ∧ g (flip v i) = true := by
  simp [top]

theorem bot_symm (f g : Fn n) (v : Cube n) : bot f g v = bot g f v := by
  ext; simp [and_comm]
theorem top_symm (f g : Fn n) (v : Cube n) : top f g v = top g f v := by
  ext; simp [and_comm]
theorem meet_symm (f g : Fn n) : meet f g = meet g f := by
  funext; simp [meet, Bool.and_comm]

def cnt (f g : Fn n) (v : Cube n) : ℝ := (mid f g v).card
theorem cnt_nn (f g : Fn n) (v : Cube n) : 0 ≤ cnt f g v := by unfold cnt; positivity
theorem cnt_pos (hi : i ∈ mid f g v) : 0 < cnt f g v := by
  unfold cnt; exact_mod_cast card_pos.mpr ⟨i,hi⟩

theorem deg_high (h : f v = true) (g : Fn n) :
    deg f v = cnt f g v + (bot f g v).card := by
  have he : piv f v = mid f g v ∪ bot f g v := by
    ext k; cases hg : g (flip v k) <;> simp [piv, h, hg]
  have hd : Disjoint (mid f g v) (bot f g v) := by
    rw [disjoint_left]; intro k hk hk'
    simp only [mem_mid, mem_bot] at hk hk'
    simp [hk.2] at hk'
  simp [deg, he, card_union_of_disjoint hd, cnt]

theorem deg_low (h : f v = false) (g : Fn n) :
    deg f v = cnt g f v + (top f g v).card := by
  have he : piv f v = mid g f v ∪ top f g v := by
    ext k; cases hg : g (flip v k) <;> simp [piv, h, hg]
  have hd : Disjoint (mid g f v) (top f g v) := by
    rw [disjoint_left]; intro k hk hk'
    simp only [mem_mid, mem_top] at hk hk'
    simp [hk.1] at hk'
  simp [deg, he, card_union_of_disjoint hd, cnt]

theorem deg_meet_high (h : f v = true) (k : g v = true) :
    deg (meet f g) v = cnt f g v + cnt g f v + (bot f g v).card := by
  have he : piv (meet f g) v = piv f v ∪ mid g f v := by
    ext l; cases e : f (flip v l) <;> simp [piv, meet, h, k, e]
  have hd : Disjoint (piv f v) (mid g f v) := by
    rw [disjoint_left]; intro l hl hl'
    simp [piv, h, (mem_mid.mp hl').2] at hl
  have e : deg (meet f g) v = deg f v + cnt g f v := by
    simp [deg, cnt, he, card_union_of_disjoint hd]
  rw [e, deg_high h g]; ring

theorem deg_meet_low (h : f v = false) (g : Fn n) :
    deg (meet f g) v = (top f g v).card := by
  have he : piv (meet f g) v = top f g v := by ext l; simp [piv, meet, h]
  rw [deg, he]

theorem side_same (hf : Mono f) (hg : Mono g) (h : f v = false) (k : g v = true) :
    deg (meet f g) v = deg f v := by
  rw [deg_meet_low h, deg]
  have he : top f g v = piv f v := by
    ext l; by_cases e : f (flip v l) = true
    · simp [piv,h,e,hg.up (hf.restored h e) k]
    · simp [piv,h,e]
  rw [he]

theorem bot_side (hf : Mono f) (hg : Mono g) (h : f v = false) (k : g v = true) :
    bot f g v = piv g v := by
  ext l; by_cases e : g (flip v l) = false
  · simp [piv,k,e,hf.down (hg.broken k e) h]
  · simp [piv,k,e]

/-- Squaring from a side. A restoring flip and a downward flip are distinct. -/
theorem side_distinct (hf : Mono f) (hg : Mono g) (h : f v = false) (k : g v = true)
    (hi : i ∈ top f g v) (hj : j ∈ bot f g v) : i ≠ j := by
  intro eq; subst j
  have a := hf.restored h (mem_top.mp hi).1
  have b := hg.broken k (mem_bot.mp hj).2
  simp [a] at b

theorem broken_subset (hf : Mono f) (hg : Mono g) (h : f v = false) (k : g v = true)
    (hi : i ∈ top f g v) : piv g (flip v i) ⊆ bot f g v := by
  rw [bot_side hf hg h k]
  intro j hj
  have he := (mem_top.mp hi).2
  have ej : g (flip (flip v i) j) = false := by simpa [piv,he] using hj
  have ne : i ≠ j := by intro eq; subst j; simp [k] at ej
  have he' : flip v j i = false := by simp [flip, ne, hf.restored h (mem_top.mp hi).1]
  rw [flip_comm] at ej
  by_cases e : g (flip v j) = true
  · simp [hg.up he' e] at ej
  · simpa [piv, k] using e

theorem side_deg (hf : Mono f) (hg : Mono g) (h : f v = false) (k : g v = true)
    (hi : i ∈ top f g v) : deg g (flip v i) ≤ deg g v := by
  have hs := broken_subset hf hg h k hi
  rw [bot_side hf hg h k] at hs
  unfold deg; exact_mod_cast card_le_card hs

theorem restored_subset (hf : Mono f) (hg : Mono g) (h : f v = false) (k : g v = true)
    (hj : j ∈ bot f g v) : mid g f (flip v j) ⊆ top f g v := by
  intro i hi
  have h₁ := (mem_mid.mp hi).2
  have h₂ := hf.restored (mem_bot.mp hj).1 h₁
  have ne : i ≠ j := by intro eq; subst j; simp [h] at h₁
  have hi' : v i = false := by simpa [flip, ne] using h₂
  have hj' : flip v i j = true := by
    simp [flip, Ne.symm ne, hg.broken k (mem_bot.mp hj).2]
  rw [flip_comm] at h₁
  exact mem_top.mpr ⟨by
    by_contra! hh
    have z := hf.down hj' (by simpa using hh)
    simp [z] at h₁, hg.up hi' k⟩

theorem restore_deg (hf : Mono f) (hg : Mono g) (h : f v = false) (k : g v = true)
    (hj : j ∈ bot f g v) : cnt g f (flip v j) ≤ deg f v := by
  rw [← side_same hf hg h k, deg_meet_low h]
  unfold cnt
  exact_mod_cast card_le_card (restored_subset hf hg h k hj)

theorem shared_subset (hf : Mono f) (hg : Mono g) (h : f v = false) (k : g v = true)
    (hi : i ∈ top f g v) : bot f g (flip v i) ⊆ bot f g v := by
  intro j hj
  apply broken_subset hf hg h k hi
  simp [piv, (mem_bot.mp hj).2, (mem_top.mp hi).2]

theorem shared_deg (hf : Mono f) (hg : Mono g) (h : f v = false) (k : g v = true)
    (hi : i ∈ top f g v) (hj : j ∈ bot f g (flip v i)) :
    cnt g f (flip v j) ≤ deg f (flip (flip v i) j) := by
  have hj' := shared_subset hf hg h k hi hj
  have ne := side_distinct hf hg h k hi hj'
  have hi' : flip v j i = false := by simp [flip,ne,hf.restored h (mem_top.mp hi).1]
  have he := (mem_bot.mp hj).1
  rw [flip_comm] at he ⊢
  unfold cnt deg
  suffices mid g f (flip v j) ⊆ piv f (flip (flip v j) i) by exact_mod_cast card_le_card this
  intro l hl
  have hl' := (mem_mid.mp hl).2
  have nl : i ≠ l := by intro eq; subst l; simp [he] at hl'
  have he' : flip (flip v j) l i = false := by
    simp only [flip, nl, ↓reduceIte]; exact hi'
  have z := hf.up he' hl'
  rw [flip_comm (flip v j) l i] at z
  simp [piv, he, z]

theorem side_index (hf : Mono f) (hg : Mono g) (h : f v = false) (k : g v = true)
    (hi : i ∈ top f g v) :
    mid g f (flip v i) = (bot f g v).filter (fun j => i ∈ mid g f (flip v j)) := by
  ext j
  rw [mem_filter, show (i ∈ mid g f (flip v j)) ↔ j ∈ mid g f (flip v i) by
    simp only [mem_mid, flip_comm v j i]]
  exact ⟨fun e => ⟨broken_subset hf hg h k hi (by
    simp [piv, (mem_top.mp hi).2, (mem_mid.mp e).1]), e⟩, And.right⟩

/-- The two ways of summing a quantity indexed by the bottom edge of a square. -/
theorem square_sum (hf : Mono f) (hg : Mono g) (h : f v = false) (k : g v = true)
    (F : Fin n → ℝ) :
    ∑ i ∈ top f g v, ∑ j ∈ mid g f (flip v i), F j =
    ∑ j ∈ bot f g v, cnt g f (flip v j) * F j := by
  trans ∑ i ∈ top f g v, ∑ j ∈ bot f g v, if i ∈ mid g f (flip v j) then F j else 0
  · apply sum_congr rfl; intro i hi; rw [side_index hf hg h k hi, sum_filter]
  · rw [sum_comm]; apply sum_congr rfl
    intro j hj
    rw [← sum_filter, show (top f g v).filter (fun i => i ∈ mid g f (flip v j)) =
        mid g f (flip v j) by
          ext i; rw [mem_filter]; exact ⟨And.right, fun e => ⟨restored_subset hf hg h k hj e,e⟩⟩,
        sum_const, nsmul_eq_mul]; rfl
end
end MajorityLower
