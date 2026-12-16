module

public import PriceAnchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

namespace MNW

/-- Elementary comparison used before taking the exposed limit.
Neither convergence nor existence of maximizers is asserted here. -/
theorem perturb_order {e p q d d' : ℝ} (he : 0 < e)
    (anchor : p ≤ q) (perturbed : q + e * d' ≤ p + e * d) : d' ≤ d := by
  apply le_of_mul_le_mul_left _ he
  linarith only [anchor, perturbed]

/-- The rational upper witness's strict gain. -/
theorem gain :
    (2 : ℝ) * (5 / 16) + 1 - (2 * (1 / 4) + 1) = 1 / 8 ∧ (0 : ℝ) < 1 / 8 := by
  norm_num

variable {G I : Type} [Fintype G] [Fintype I]
variable {p v f t w : G → ℝ} {A : I → G → ℝ} {B : ℝ}

theorem Bid.budget_value (a : Bid p v B) : a.rate * (∑ g, a.x g * v g) = B := by
  rw [Finset.mul_sum]
  refine Eq.trans ?_ a.money
  apply Finset.sum_congr rfl
  intro g _
  rw [mul_left_comm]
  by_cases h : 0 < a.x g
  · rw [a.tight g h]
  · have k := le_antisymm (le_of_not_gt h) (a.xn g)
    rw [k, zero_mul, zero_mul]

/-- Protection transfers to arbitrary common opponents, including a
zero-budget unknown. These are the quantities of the actual allocations,
not optimized post-hoc tie choices. -/
theorem no_gain_of_cover (O : Board A f f 1) (F : Board A f w B) (T : Board A t w B)
    (hB : B ≤ 1) (hf : O.covers f) (ht : O.covers t)
    (hfd : ∀ g, f g ≤ O.p g) (htd : ∀ g, t g ≤ O.p g) :
    ∑ g, F.main.x g * t g ≤ ∑ g, T.main.x g * t g := by
  apply le_of_mul_le_mul_left _ T.main.rp
  rw [T.main.budget_value, Finset.mul_sum]
  have rate := O.rate_compare F T hB hf ht hfd
  have bd : ∀ g, T.main.rate * t g ≤ F.p g := by
    intro g
    calc
      T.main.rate * t g ≤ T.main.rate * O.p g :=
        mul_le_mul_of_nonneg_left (htd g) T.main.rp.le
      _ ≤ F.main.rate * O.p g := mul_le_mul_of_nonneg_right rate (O.main.pn g)
      _ ≤ F.p g := O.floor_all F hB hf g
  refine le_trans ?_ (le_of_eq F.main.money)
  apply Finset.sum_le_sum
  intro g _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bd g) (F.main.xn g)

/-- The main finite-market implication. Four equilibrium certificates,
exposure and weak safety at the anchor suffice to compare the actual
focal utilities at any fixed completion of the opponents' reports. -/
theorem no_gain (O : Board A f f 1) (R : Board A t f 1)
    (F : Board A f w B) (T : Board A t w B) (hB : B ≤ 1) (H : Exposure O R) :
    ∑ g, F.main.x g * t g ≤ ∑ g, T.main.x g * t g :=
  no_gain_of_cover O F T hB H.f_cover H.t_cover H.f_le H.t_le

end MNW
