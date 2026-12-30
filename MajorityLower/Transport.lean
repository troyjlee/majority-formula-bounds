import MajorityLower.Top

/-! Combining the accounts. Requests go down the cube. An edge correction
is booked at one endpoint, with both children treated symmetrically. -/
open Finset
namespace MajorityLower
noncomputable section
variable {n : ℕ} {f g : Fn n} {v : Cube n} {μ : Cube n → ℝ}

def both (f g : Fn n) (v : Cube n) := f v = true ∧ g v = true
def neither (f g : Fn n) (v : Cube n) := f v = false ∧ g v = false
def atSide (f g : Fn n) (v : Cube n) := f v = false ∧ g v = true

open scoped Classical in
def bill (μ : Cube n → ℝ) (f g : Fn n) (v : Cube n) (i : Fin n) : ℝ :=
  if both f g v ∧ atSide f g (flip v i) then edge μ f v i - edge μ (meet f g) v i
  else if atSide f g v ∧ neither f g (flip v i) then edge μ g v i
  else if neither f g v ∧ both f g (flip v i) then edge μ f v i - edge μ (meet f g) v i / 2 else 0

open scoped Classical in
def move (μ : Cube n → ℝ) (f g : Fn n) (v : Cube n) (i : Fin n) : ℝ :=
  if both f g v ∧ atSide f g (flip v i) then μ v / rho^2 * request f g (flip v i) v
  else if atSide f g v ∧ neither f g (flip v i) then
    μ v / rho * feed (cnt g f (flip v i)) (cnt f g (flip v i))
  else 0

open scoped Classical in
def common (μ : Cube n → ℝ) (f g : Fn n) (v : Cube n) (i : Fin n) : ℝ :=
  if both f g v ∧ neither f g (flip v i) then
    μ v / rho^2 * budget (deg f (flip v i)) (deg g (flip v i))
  else 0

def rail (μ : Cube n → ℝ) (f g : Fn n) (v : Cube n) (i : Fin n) :=
  move μ f g v i - move μ f g (flip v i) i - θ * bill μ f g v i

def net (μ : Cube n → ℝ) (f g : Fn n) (v : Cube n) (i : Fin n) :=
  rail μ f g v i + rail μ g f v i + (common μ f g v i - common μ f g (flip v i) i)

theorem net_swap (μ : Cube n → ℝ) (f g : Fn n) (v : Cube n) (i : Fin n) :
    net μ f g v i = net μ g f v i := by
  have e : common μ f g = common μ g f := by
    funext x j; unfold common both neither
    rw [budget_swap]; simp only [and_comm, and_assoc]
  unfold net; rw [e, add_comm (rail μ f g v i)]

theorem edge_symm (μ : Cube n → ℝ) (f : Fn n) (v : Cube n) (i : Fin n) :
    edge μ f (flip v i) i = edge μ f v i := by
  unfold edge; rw [flip_flip, min_comm (μ _), min_comm (deg _ _)]

def raw (μ : Cube n → ℝ) (f : Fn n) (v : Cube n) (i : Fin n) :=
  if f (flip v i) ≠ f v then edge μ f v i else 0

theorem raw_sum (μ : Cube n → ℝ) (f : Fn n) :
    ∑ v, ∑ i, raw μ f v i = penalty μ f := by simp [raw, penalty, piv, sum_filter]

theorem raw_symm (μ : Cube n → ℝ) (f : Fn n) (v : Cube n) (i : Fin n) :
    raw μ f (flip v i) i = raw μ f v i := by
  unfold raw; simp only [flip_flip, edge_symm, ne_comm]

theorem meet_pair (hf : Mono f) (hg : Mono g) (v : Cube n) (i : Fin n)
    (h : f v = false) (k : g v = true) (a : f (flip v i) = true)
    (b : g (flip v i) = false) : False := by
  have e := hf.restored h a
  rw [hg.broken k b] at e; contradiction

set_option maxHeartbeats 600000 in
theorem bill_pair (μ : Cube n → ℝ) (hf : Mono f) (hg : Mono g) (v : Cube n) (i : Fin n) :
    bill μ f g v i + bill μ g f v i + bill μ f g (flip v i) i + bill μ g f (flip v i) i =
      raw μ f v i + raw μ g v i - raw μ (meet f g) v i := by
  have H : meet f g v = (f v && g v) := rfl
  have H' : meet f g (flip v i) = (f (flip v i) && g (flip v i)) := rfl
  unfold bill raw both neither atSide
  rw [meet_symm g f]
  simp only [flip_flip, edge_symm, H, H']
  cases h : f v <;> cases k : g v <;> cases a : f (flip v i) <;> cases b : g (flip v i) <;>
    simp <;> first | exact (meet_pair hf hg v i h k a b).elim |
      exact (meet_pair hg hf v i k h b a).elim | ring

theorem sum_flip (F : Cube n → Fin n → ℝ) :
    ∑ v, ∑ i, F (flip v i) i = ∑ v, ∑ i, F v i := by
  rw [sum_comm, sum_comm (f := F)]
  apply sum_congr rfl; intro i _
  exact Equiv.sum_comp (⟨fun v => flip v i, fun v => flip v i,
    fun v => flip_flip v i, fun v => flip_flip v i⟩ : Cube n ≃ Cube n) (fun v => F v i)

theorem net_sum (μ : Cube n → ℝ) (hf : Mono f) (hg : Mono g) :
    ∑ v, ∑ i, net μ f g v i = -(θ/2) * (penalty μ f + penalty μ g - penalty μ (meet f g)) := by
  have eq := sum_congr (s₁ := univ) rfl (fun v _ =>
    sum_congr (s₁ := univ) rfl (fun i _ => bill_pair μ hf hg v i))
  simp only [sum_add_distrib, sum_sub_distrib, sum_flip, raw_sum] at eq
  simp only [net, rail, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_flip]
  linarith only [congrArg (θ * ·) eq]

theorem and_of_net (hf : Mono f) (hg : Mono g)
    (h : ∀ v, μ v * deficit f g v ≤ ∑ i, net μ f g v i) :
    score θ μ (meet f g) ≤ score θ μ f + score θ μ g := by
  have e := sum_le_sum (s := univ) (fun v _ => h v)
  rw [net_sum μ hf hg] at e
  simp only [deficit, mul_sub, sum_sub_distrib] at e
  unfold score moment
  linarith only [e]

theorem from_near (hm : Good μ) (v : Cube n) (i : Fin n) :
    μ v / rho ≤ μ (flip v i) := by
  rw [div_le_iff₀ rho_pos, mul_comm]; exact hm.step _ _

theorem from_far (hm : Good μ) (v : Cube n) (i : Fin n) :
    μ v / rho^2 ≤ μ (flip v i) / rho := by
  rw [sq, ← div_div]; exact div_le_div_of_nonneg_right (from_near hm v i) rho_pos.le

theorem edge_nn (hm : Good μ) (f : Fn n) (v : Cube n) (i : Fin n) : 0 ≤ edge μ f v i :=
  mul_nonneg (le_min (hm.pos _).le (hm.pos _).le)
    (Real.rpow_nonneg (le_min (deg_nn _ _) (deg_nn _ _)) _)

theorem edge_le (hm : Good μ) (f : Fn n) (v : Cube n) (i : Fin n) :
    edge μ f v i ≤ μ v * (deg f v)^p := by
  exact mul_le_mul (min_le_left _ _)
    (Real.rpow_le_rpow (le_min (deg_nn _ _) (deg_nn _ _)) (min_le_left _ _) p_pos.le)
    (Real.rpow_nonneg (le_min (deg_nn _ _) (deg_nn _ _)) _) (hm.pos _).le

theorem credit_bound (hm : Good μ) (hf : Mono f) (hg : Mono g)
    (h : f v = true) (k : g v = true) (i : Fin n) (hi : i ∈ mid f g v) :
    μ v / rho^2 * credit f g v (flip v i) ≤
      θ * (edge μ (meet f g) v i - edge μ f v i) := by
  have H : deg f v ≤ deg (meet f g) v := by
    rw [deg_meet_high h k, deg_high h g]
    linarith only [cnt_nn g f v]
  have hm' : μ v / rho^2 ≤ min (μ v) (μ (flip v i)) := by
    have he : μ v / rho^2 ≤ μ v / rho := by
      rw [div_le_div_iff₀ (sq_pos_of_pos rho_pos) rho_pos]
      exact mul_le_mul_of_nonneg_left (by nlinarith [rho_one]) (hm.pos _).le
    exact le_min (he.trans (div_le_self (hm.pos _).le rho_one)) (he.trans (from_near hm v i))
  have e := side_same hf hg (mem_mid.mp hi).1 (mem_mid.mp hi).2
  unfold edge credit gain
  rw [e, ← mul_sub, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ θ_nn
  have hz : 0 ≤ min (deg f v) (deg f (flip v i)) := le_min (deg_nn _ _) (deg_nn _ _)
  refine mul_le_mul hm' (max_le ?_ ?_) (le_max_right _ _) (le_min (hm.pos _).le (hm.pos _).le)
  · exact sub_le_sub le_rfl (Real.rpow_le_rpow hz (min_le_left _ _) p_pos.le)
  · exact sub_nonneg.mpr (Real.rpow_le_rpow hz (min_le_min H le_rfl) p_pos.le)

theorem high_rail (hm : Good μ) (hf : Mono f) (hg : Mono g) (h : f v = true) (k : g v = true) :
    μ v / rho^2 * invoice f g v ≤ ∑ i, rail μ f g v i := by
  rw [invoice, mul_sum, mid, sum_filter]
  apply sum_le_sum; intro i _
  by_cases hi : f (flip v i) = false ∧ g (flip v i) = true
  · have a := credit_bound hm hf hg h k i (mem_mid.mpr hi)
    simp [rail, move, bill, atSide, neither, both, h,k,hi.1,hi.2]
    linarith only [a]
  · cases x : f (flip v i) <;> cases y : g (flip v i) <;>
      simp_all [rail, move, bill, atSide, neither, both]

theorem high_bound (law : SquareLaw) (hm : Good μ) (hf : Mono f) (hg : Mono g)
    (h : f v = true) (k : g v = true) :
    μ v * deficit f g v ≤ ∑ i, net μ f g v i := by
  have H : ∑ i, (common μ f g v i - common μ f g (flip v i) i) =
      μ v / rho^2 * shared f g v := by
    rw [shared, mul_sum, bot, sum_filter]
    apply sum_congr rfl; intro i _
    simp [common, neither, both,h,k]
  simp only [net,sum_add_distrib]
  have hr := rho_pos
  have e := mul_le_mul_of_nonneg_left (top_bound law hf hg h k)
    (div_nonneg (hm.pos v).le (sq_nonneg rho))
  rw [← mul_assoc, div_mul_cancel₀ _ (sq_pos_of_pos hr).ne', mul_add, mul_add] at e
  refine e.trans (add_le_add (add_le_add (high_rail hm hf hg h k)
    (high_rail hm hg hf k h)) ?_)
  rw [← H, sum_sub_distrib]


theorem side_net (law : PoolLaw) (hm : Good μ) (hf : Mono f) (hg : Mono g)
    (h : f v = false) (k : g v = true) :
    μ v * deficit f g v ≤ ∑ i, net μ f g v i := by
  let d := deg g v
  let X (j : Fin n) := cnt g f (flip v j)
  let Y (j : Fin n) := cnt f g (flip v j)
  have hv := hm.pos v
  have hr := rho_pos
  have lower : (∑ j ∈ bot f g v, (μ v / rho * feed (X j) (Y j) - θ*(μ v*d^p))) -
      (∑ i ∈ top f g v, μ v / rho * request f g v (flip v i)) ≤ ∑ i, net μ f g v i := by
    rw [bot, top, sum_filter, sum_filter, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have a := mul_le_mul_of_nonneg_right (from_far hm (flip v i) i)
      (request_nn f g v (flip v i))
    rw [flip_flip] at a
    have b := mul_le_mul_of_nonneg_left (edge_le hm g v i) θ_nn
    cases e : f (flip v i) <;> cases l : g (flip v i)
    · simp [net,rail,move,bill,common,neither,atSide,both,h,k,e,l,X,Y,d]
      linarith only [b]
    · simp [net,rail,move,bill,common,neither,atSide,both,h,k,e,l]
    · exact (meet_pair hf hg v i h k e l).elim
    · simp [net,rail,move,bill,common,neither,atSide,both,h,k,e,l]
      linarith only [a]
  apply le_trans _ lower
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum]
  have eq : ((bot f g v).card : ℝ) = d := by rw [bot_side hf hg h k]; rfl
  have H := mul_le_mul_of_nonneg_left (side_bound law hf hg h k) (div_nonneg hv.le hr.le)
  have hx := mul_le_mul_of_nonneg_right (div_le_self hv.le rho_one)
    (mul_nonneg (show 0 ≤ 1-θ by linarith [θ_le]) (Real.rpow_nonneg (deg_nn g v) q))
  rw [eq, deficit, side_same hf hg h k]
  unfold X Y d
  rw [powq (deg_nn g v)] at H hx ⊢
  linarith only [H,hx]

theorem low_rail (hm : Good μ) (h : f v = false) (k : g v = false) :
    -(cnt f g v * (μ v * feed (cnt g f v) (cnt f g v))) -
      (top f g v).card * (θ * (μ v * (max (deg f v) (deg g v))^p))
      ≤ ∑ i, rail μ f g v i := by
  let A := μ v * feed (cnt g f v) (cnt f g v)
  let B := θ * (μ v * (max (deg f v) (deg g v))^p)
  have eq : -(∑ _i ∈ mid f g v, A) - ∑ _i ∈ top f g v, B ≤ ∑ i, rail μ f g v i := by
    rw [mid,top,sum_filter,sum_filter, ← sum_neg_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have a := mul_le_mul_of_nonneg_right (from_near hm (flip v i) i)
      (feed_nn (cnt_nn g f v) (cnt_nn f g v))
    rw [flip_flip] at a
    have b := mul_le_mul_of_nonneg_left ((edge_le hm f v i).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (deg_nn f v) (le_max_left _ (deg g v))
        p_pos.le) (hm.pos v).le)) θ_nn
    have c := mul_nonneg θ_nn (edge_nn hm (meet f g) v i)
    cases e : f (flip v i) <;> cases l : g (flip v i) <;>
      simp [rail,move,bill,both,neither,atSide,h,k,e,l,A,B] <;> linarith only [a,b,c]
  simpa only [sum_const, nsmul_eq_mul, A,B,cnt] using eq

theorem low_net (hm : Good μ) (h : f v = false) (k : g v = false) :
    μ v * deficit f g v ≤ ∑ i, net μ f g v i := by
  have cm : -((top f g v).card * (μ v * budget (deg f v) (deg g v))) ≤
      ∑ i, (common μ f g v i - common μ f g (flip v i) i) := by
    rw [← nsmul_eq_mul, ← sum_const, top, sum_filter, ← sum_neg_distrib]
    apply sum_le_sum
    intro i _
    have hm' := (from_far hm (flip v i) i).trans
      (div_le_self (hm.pos _).le rho_one)
    rw [flip_flip] at hm'
    have a := mul_le_mul_of_nonneg_right hm' (budget_nn (Y := deg g v) (deg_nn f v))
    cases e : f (flip v i) <;> cases l : g (flip v i) <;>
      simp [common,both,neither,h,k,e,l] ; linarith only [a]
  simp only [net, sum_add_distrib] at cm ⊢
  have L := low_rail hm h k
  have R := low_rail hm k h
  rw [top_symm g f, max_comm (deg g v)] at R
  apply le_trans _ (add_le_add (add_le_add L R) cm)
  have t := mul_le_mul_of_nonneg_left
    (bottom_cost (cnt_nn g f v) (cnt_nn f g v) (Nat.cast_nonneg (α := ℝ) (top f g v).card))
    (hm.pos v).le
  have e := deg_low k f
  rw [top_symm g f] at e
  rw [← deg_low h g, ← e] at t
  rw [deficit, deg_meet_low h]
  linarith only [t]

theorem gate_of_payments (n : ℕ) (pool : PoolLaw) (squares : SquareLaw) : AndLaw n θ := by
  intro μ hm f g hf hg
  apply and_of_net hf hg
  intro v
  cases h : f v <;> cases k : g v
  · exact low_net hm h k
  · exact side_net pool hm hf hg h k
  · have e := side_net pool hm hg hf k h
    rw [deficit, meet_symm g f] at e
    simp_rw [net_swap μ f g v]
    unfold deficit; linarith only [e]
  · exact high_bound squares hm hf hg h k
end
end MajorityLower
