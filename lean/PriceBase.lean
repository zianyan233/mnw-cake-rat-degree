module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

namespace MNW

variable {G : Type} [Fintype G]

/-- A buyer's part of the finite equilibrium certificate. Inactive
buyers may be represented with zero coefficients and budget zero. -/
structure Bid (p v : G → ℝ) (B : ℝ) where
  x : G → ℝ
  xn : ∀ g, 0 ≤ x g
  pn : ∀ g, 0 ≤ p g
  rate : ℝ
  rp : 0 < rate
  dom : ∀ g, rate * v g ≤ p g
  tight : ∀ g, 0 < x g → rate * v g = p g
  money : (∑ g, x g * p g) = B

/-- The set where the first price falls below the scaled second price. -/
def region (p q : G → ℝ) (c : ℝ) : Finset G :=
  Finset.univ.filter fun g => p g < c * q g

variable {p q v : G → ℝ} {B c : ℝ} {g : G}

theorem mem_region : g ∈ region p q c ↔ p g < c * q g := by
  simp [region]

theorem mem_high : g ∈ region p q 1 ↔ p g < q g := by
  rw [mem_region, one_mul]

namespace Bid

variable (a : Bid p v B)

def spend (g : G) := a.x g * p g

def bill (D : Finset G) := ∑ g ∈ D, a.spend g

theorem spend_nn (g : G) : 0 ≤ a.spend g := mul_nonneg (a.xn g) (a.pn g)

theorem receipt (hg : 0 < a.spend g) : 0 < a.x g :=
  pos_of_mul_pos_left hg (a.pn g)

theorem price (hg : 0 < a.spend g) : 0 < p g :=
  pos_of_mul_pos_right hg (a.xn g)

theorem edge (hg : 0 < a.spend g) : a.rate * v g = p g :=
  a.tight g (a.receipt hg)

theorem value (hg : 0 < a.spend g) : 0 < v g := by
  have k := a.price hg
  rw [← a.edge hg] at k
  exact pos_of_mul_pos_right k a.rp.le

theorem bill_nn (D : Finset G) : 0 ≤ a.bill D :=
  Finset.sum_nonneg fun i _ => a.spend_nn i

theorem bill_all : a.bill Finset.univ = B := a.money

theorem bill_le (D : Finset G) : a.bill D ≤ B := by
  exact le_trans (Finset.sum_le_univ_sum_of_nonneg a.spend_nn) (le_of_eq a.bill_all)

theorem full {D : Finset G} (h : ∀ i, 0 < a.spend i → i ∈ D) : a.bill D = B := by
  refine Eq.trans ?_ a.bill_all
  apply Finset.sum_subset (Finset.subset_univ D)
  intro i _ hi
  exact le_antisymm (le_of_not_gt fun k => hi (h i k)) (a.spend_nn i)

theorem none {D : Finset G} (h : ∀ i, 0 < a.spend i → i ∉ D) : a.bill D = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact le_antisymm (le_of_not_gt fun k => h i k hi) (a.spend_nn i)

theorem buys (b : Bid p v 1) : ∃ i, 0 < b.spend i := by
  by_contra hn
  have hx : b.bill Finset.univ = 0 :=
    b.none (fun i h _ => hn ⟨i, h⟩)
  rw [b.bill_all] at hx
  exact one_ne_zero hx

/-- If a common buyer's multiplier rises past the relative threshold,
all of its first expenditure lies in the region. Otherwise none of its
second expenditure does. -/
theorem moved (b : Bid q v B) (hc : 0 < c) :
    b.bill (region p q c) ≤ a.bill (region p q c) := by
  by_cases hr : a.rate < c * b.rate
  · apply le_trans (b.bill_le _)
    apply le_of_eq
    symm
    apply a.full
    intro i hi
    apply mem_region.mpr
    calc
      p i = a.rate * v i := (a.edge hi).symm
      _ < c * b.rate * v i := mul_lt_mul_of_pos_right hr (a.value hi)
      _ = c * (b.rate * v i) := mul_assoc _ _ _
      _ ≤ c * q i := mul_le_mul_of_nonneg_left (b.dom i) hc.le
  · have k : b.bill (region p q c) = 0 := by
      apply b.none
      intro i hi h
      apply not_lt_of_ge _ (mem_region.mp h)
      calc
        c * q i = c * (b.rate * v i) := congrArg (c * ·) (b.edge hi).symm
        _ = c * b.rate * v i := (mul_assoc _ _ _).symm
        _ ≤ a.rate * v i := mul_le_mul_of_nonneg_right (le_of_not_gt hr) (b.value hi).le
        _ ≤ p i := a.dom i
    rw [k]
    exact a.bill_nn _

end Bid

variable {I : Type} [Fintype I]

/-- Two distinguished seats plus an arbitrary finite set of common
unit-budget buyers. Only clearing in money is needed. -/
structure Board (A : I → G → ℝ) (v w : G → ℝ) (B : ℝ) where
  p : G → ℝ
  main : Bid p v 1
  aux : Bid p w B
  fixed : ∀ i, Bid p (A i) 1
  clear : ∀ g, p g = main.spend g + aux.spend g + ∑ i, (fixed i).spend g

namespace Board

variable {A : I → G → ℝ} {v₁ v₂ w₁ w₂ : G → ℝ} {C : ℝ}
variable (P : Board A v₁ w₁ B) (Q : Board A v₂ w₂ C)

theorem clear_set (D : Finset G) :
    ∑ g ∈ D, P.p g =
      P.main.bill D + P.aux.bill D + ∑ i, (P.fixed i).bill D := by
  calc
    _ = ∑ g ∈ D, (P.main.spend g + P.aux.spend g + ∑ i, (P.fixed i).spend g) :=
      Finset.sum_congr rfl fun g _ => P.clear g
    _ = _ := by
      simp only [Bid.bill, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := D)]

theorem total : ∑ g, P.p g = 1 + B + ∑ _i : I, (1 : ℝ) := by
  rw [P.clear_set]
  simp only [Bid.bill_all]

/-- A scaled price test. If the two non-common seats cannot fund a
price rise on the region, the region must be empty. -/
theorem compare (hc : 0 < c) (hc1 : c ≤ 1)
    (h : Q.main.bill (region P.p Q.p c) + Q.aux.bill (region P.p Q.p c) ≤
         P.main.bill (region P.p Q.p c) + P.aux.bill (region P.p Q.p c)) :
    ∀ i, c * Q.p i ≤ P.p i := by
  let D := region P.p Q.p c
  intro i
  apply le_of_not_gt
  intro hi
  have hne : D.Nonempty := ⟨i, mem_region.mpr hi⟩
  have hlt : ∑ j ∈ D, P.p j < ∑ j ∈ D, Q.p j := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro j hj
    exact lt_of_lt_of_le (mem_region.mp hj) (mul_le_of_le_one_left (Q.main.pn j) hc1)
  apply not_le_of_gt hlt
  rw [P.clear_set, Q.clear_set]
  exact add_le_add h (Finset.sum_le_sum fun j _ => (P.fixed j).moved (Q.fixed j) hc)

theorem compare_one
    (h : Q.main.bill (region P.p Q.p 1) + Q.aux.bill (region P.p Q.p 1) ≤
         P.main.bill (region P.p Q.p 1) + P.aux.bill (region P.p Q.p 1)) :
    ∀ i, Q.p i ≤ P.p i := by
  simpa only [one_mul] using P.compare Q zero_lt_one le_rfl h

end Board
end MNW
