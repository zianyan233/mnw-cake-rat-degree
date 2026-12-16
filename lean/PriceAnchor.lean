module

public import PriceFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

namespace MNW

variable {G I : Type} [Fintype G] [Fintype I]
variable {A : I → G → ℝ} {f t : G → ℝ}

/-- What is supplied by the exposed limit allocation in the paper.
The exchange inequality compares expenditures without dividing by a
possibly zero cell price. The two markets have the same known buyers. -/
structure Exposure (O : Board A f f 1) (R : Board A t f 1) : Prop where
  m_one : O.main.rate = 1
  a_one : O.aux.rate = 1
  t_one : R.main.rate = 1
  safe : 1 ≤ ∑ g, O.main.x g * t g
  free : ∀ g, O.p g = 0 → O.main.x g * t g = 0
  exchange : ∀ g h, 0 < O.main.spend g → 0 < O.aux.spend h →
      t g * O.p h ≤ t h * O.p g

namespace Exposure

variable {O : Board A f f 1} {R : Board A t f 1} (H : Exposure O R)
include H

theorem f_le (g : G) : f g ≤ O.p g := by
  simpa only [H.m_one, one_mul] using O.main.dom g

theorem t_le_r (g : G) : t g ≤ R.p g := by
  simpa only [H.t_one, one_mul] using R.main.dom g

theorem f_cover : O.covers f := by
  intro g hg
  rcases hg with h | h
  · simpa only [H.m_one, one_mul] using (O.main.edge h).symm.le
  · simpa only [H.a_one, one_mul] using (O.aux.edge h).symm.le

/-- No positive main expenditure can have an above-price true bid:
otherwise all auxiliary purchases move to the higher-price region. -/
theorem no_overbid (g : G) (hg : 0 < O.main.spend g) : t g ≤ O.p g := by
  apply le_of_not_gt
  intro hgt
  let D := region O.p R.p 1
  have hit : ∀ j, 0 < O.aux.spend j → j ∈ D := by
    intro j hj
    have k : O.p j * O.p g < t j * O.p g := by
      rw [mul_comm (O.p j)]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hgt (O.aux.price hj))
        (H.exchange g j hg hj)
    exact mem_high.mpr (lt_of_lt_of_le
      (lt_of_mul_lt_mul_right k (O.main.pn g)) (H.t_le_r j))
  have oh : O.aux.bill D = 1 := O.aux.full hit
  have hz : R.aux.bill D = 0 := by
    have hc := O.cap R le_rfl R.aux H.f_cover
    apply R.aux.none
    intro j hj h
    have k : R.p j ≤ O.p j := by
      calc
        R.p j = R.aux.rate * f j := (R.aux.edge hj).symm
        _ ≤ R.aux.rate * O.p j := mul_le_mul_of_nonneg_left (H.f_le j) R.aux.rp.le
        _ ≤ O.p j := mul_le_of_le_one_left (O.main.pn j) hc
    exact not_lt_of_ge k (mem_high.mp h)
  have hl : ∀ j, R.p j ≤ O.p j := by
    apply O.compare_one R
    change R.main.bill D + R.aux.bill D ≤ O.main.bill D + O.aux.bill D
    rw [oh, hz]
    linarith only [R.main.bill_le D, O.main.bill_nn D]
  exact not_lt_of_ge (le_trans (H.t_le_r g) (hl g)) hgt

theorem x_bound (g : G) : O.main.x g * t g ≤ O.main.spend g := by
  by_cases hs : 0 < O.main.spend g
  · exact mul_le_mul_of_nonneg_left (H.no_overbid g hs) (O.main.xn g)
  · by_cases hp : 0 < O.p g
    · have hx : O.main.x g = 0 := le_antisymm
        (le_of_not_gt fun h => hs (mul_pos h hp)) (O.main.xn g)
      rw [hx, zero_mul]
      exact O.main.spend_nn g
    · rw [H.free g (le_antisymm (le_of_not_gt hp) (O.main.pn g))]
      exact O.main.spend_nn g

/-- Safety forces equality on every main purchase, not only on average. -/
theorem x_eq (g : G) (hg : 0 < O.main.spend g) : t g = O.p g := by
  apply le_antisymm (H.no_overbid g hg)
  apply le_of_not_gt
  intro h
  have hs : (∑ i, O.main.x i * t i) < ∑ i, O.main.spend i :=
    Finset.sum_lt_sum (fun i _ => H.x_bound i)
      ⟨g, Finset.mem_univ g, mul_lt_mul_of_pos_left h (O.main.receipt hg)⟩
  have he : (∑ i, O.main.spend i) = 1 := O.main.money
  exact not_lt_of_ge H.safe (lt_of_lt_of_eq hs he)

theorem t_cover : O.covers t := by
  intro g hg
  rcases hg with h | h
  · exact (H.x_eq g h).ge
  · obtain ⟨i, hi⟩ := O.main.buys
    have k := H.exchange i g hi h
    rw [H.x_eq i hi, mul_comm (O.p i)] at k
    exact le_of_mul_le_mul_right k (O.main.price hi)

/-- On a price decrease neither clone spent before. Reversing the
common-buyer comparison excludes all decreases. -/
theorem no_drop (g : G) : O.p g ≤ R.p g := by
  let D := region R.p O.p 1
  have miss : ∀ i, 0 < O.main.spend i ∨ 0 < O.aux.spend i → i ∉ D := by
    intro i hi h
    exact not_lt_of_ge (le_trans (H.t_cover i hi) (H.t_le_r i)) (mem_high.mp h)
  have hm : O.main.bill D = 0 := O.main.none fun i k => miss i (Or.inl k)
  have ha : O.aux.bill D = 0 := O.aux.none fun i k => miss i (Or.inr k)
  refine R.compare_one O ?_ g
  change O.main.bill D + O.aux.bill D ≤ R.main.bill D + R.aux.bill D
  rw [hm, ha]
  exact add_le_add (R.main.bill_nn D) (R.aux.bill_nn D)

theorem prices_eq (g : G) : O.p g = R.p g := by
  apply le_antisymm (H.no_drop g)
  apply le_of_not_gt
  intro h
  have hs : ∑ i, O.p i < ∑ i, R.p i :=
    Finset.sum_lt_sum (fun i _ => H.no_drop i) ⟨g, Finset.mem_univ g, h⟩
  rw [O.total, R.total] at hs
  exact lt_irrefl _ hs

theorem t_le (g : G) : t g ≤ O.p g := by
  rw [H.prices_eq g]
  exact H.t_le_r g

end Exposure
end MNW
