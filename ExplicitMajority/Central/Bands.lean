import ExplicitMajority.Central.LaneVariance
import ExplicitMajority.Global.Slack

/-!
# Applying the spectral estimate to ordinary and special sources

An ordinary band contributes its mark count. A special band contributes
the distance of the two endpoints from the reference interval. The
number of bands and the logarithm of their heights enter explicitly.
-/

namespace ExplicitMajority.Central

open Finset Routing Mixer Global.Scale

structure Bands (r : ℕ) where
  depth : ℕ
  bits : ℕ
  ordinary : ℕ
  special : ℕ
  start : Fin ordinary → Fin r → ℕ
  len : Fin ordinary → Fin r → ℕ
  anchor : Fin ordinary → ℕ
  lo : Fin special → Fin r → ℕ
  hi : Fin special → Fin r → ℕ
  left : Fin special → ℕ
  right : Fin special → ℕ

namespace Bands

variable {r l : ℕ} (B : Bands r) (σ : Fin 3 → Equiv.Perm (Fin r))

def mixed (k : Fin r) : ℕ :=
  (∑ b, mixCount (rowPerm σ B.depth) (B.start b) (B.len b) k) +
    ∑ b, mixCount (rowPerm σ B.depth) (B.lo b) (fun j => B.hi b j - B.lo b j) k

noncomputable def charge : ℝ :=
  (∑ b, ∑ j, (B.len b j : ℝ)) +
    ∑ b, ((∑ j, |(B.hi b j:ℝ) - B.right b|) + ∑ j, |(B.lo b j:ℝ) - B.left b|)

structure Valid (l : ℕ) : Prop where
  walk : B.bits ≤ B.depth
  count : B.ordinary + B.special ≤ T l ^ 2
  height : B.bits + 1 ≤ 7 * T l
  anchored (b) : Anchored (B.start b) (B.len b) (B.anchor b)
  size (b j) : B.len b j ≤ 2 ^ B.bits
  ordered (b j) : B.lo b j ≤ B.hi b j
  upper (b j) : B.hi b j ≤ 2 ^ B.bits
  left (b) : B.left b ≤ 2 ^ B.bits
  right (b) : B.right b ≤ 2 ^ B.bits

theorem charge_nonneg : 0 ≤ B.charge := by
  unfold charge
  positivity

theorem multiplier (ht : (4096:ℝ) ≤ T l) (hb : B.Valid l) :
    ((B.ordinary+B.special:ℕ):ℝ) * (576*((B.bits:ℝ)+1)^5) ≤ (T l:ℝ)^9 := by
  have hc : ((B.ordinary+B.special:ℕ):ℝ) ≤ (T l:ℝ)^2 := by exact_mod_cast hb.count
  have hh : (B.bits:ℝ)+1 ≤ 7*T l := by exact_mod_cast hb.height
  calc
    _ ≤ (T l:ℝ)^2 * (576*(7*(T l:ℝ))^5) := by gcongr
    _ = (576*7^5)*(T l:ℝ)^7 := by ring
    _ ≤ (T l:ℝ)^2*(T l:ℝ)^7 := by
      gcongr
      exact le_trans (by norm_num : (576:ℝ)*7^5 ≤ 4096^2)
        (pow_le_pow_left₀ (by norm_num) ht 2)
    _ = _ := by ring

theorem mix (hs : Spectral σ) (ht : (4096:ℝ) ≤ T l) (hb : B.Valid l) :
    variance (fun k => (B.mixed σ k:ℝ)) ≤ (T l:ℝ)^9 * B.charge := by
  simp only [variance, mixed, Nat.cast_add, Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (B.multiplier ht hb) B.charge_nonneg)
  exact arrivals_var_le σ hs hb.walk _ _ _ hb.anchored hb.size _ _ _ _ hb.ordered hb.upper
    hb.left hb.right

end Bands

end ExplicitMajority.Central
