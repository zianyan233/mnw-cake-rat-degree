module

public import PriceBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

namespace MNW

variable {G I : Type} [Fintype G] [Fintype I]
variable {A : I → G → ℝ} {f t v w b : G → ℝ} {B C : ℝ}

namespace Board

/-- A type meets the old price on every cell bought by either clone.
The definition asks only for the needed side of the equality. -/
def covers (O : Board A f f 1) (typeVal : G → ℝ) : Prop :=
  ∀ g, 0 < O.main.spend g ∨ 0 < O.aux.spend g → O.p g ≤ typeVal g

variable (O : Board A f f 1) (N : Board A v w B)

/-- Even if the other incoming budget vanishes, no buyer covering
both old clone budgets can have multiplier above one. -/
theorem cap (hB : B ≤ 1) (a : Bid N.p b C) (hc : O.covers b) : a.rate ≤ 1 := by
  apply le_of_not_gt
  intro hr
  let D := region O.p N.p 1
  have hit : ∀ g, 0 < O.main.spend g ∨ 0 < O.aux.spend g → g ∈ D := by
    intro g hg
    have hpos : 0 < O.p g := hg.elim (fun u => O.main.price u) (fun u => O.aux.price u)
    apply mem_high.mpr
    calc
      O.p g < a.rate * O.p g := by
        simpa only [one_mul] using (mul_lt_mul_of_pos_right hr hpos)
      _ ≤ a.rate * b g := mul_le_mul_of_nonneg_left (hc g hg) a.rp.le
      _ ≤ N.p g := a.dom g
  have hm : O.main.bill D = 1 := O.main.full fun g k => hit g (Or.inl k)
  have ha : O.aux.bill D = 1 := O.aux.full fun g k => hit g (Or.inr k)
  have hle : ∀ g, N.p g ≤ O.p g := by
    apply O.compare_one N
    change N.main.bill D + N.aux.bill D ≤ O.main.bill D + O.aux.bill D
    rw [hm, ha]
    exact add_le_add (N.main.bill_le D) (le_trans (N.aux.bill_le D) hB)
  obtain ⟨g, hg⟩ := O.main.buys
  exact not_lt_of_ge (hle g) (mem_high.mp (hit g (Or.inl hg)))

/-- Reverse the comparison at the focal multiplier. This is a bound
on every cell, not just on purchases or on the anchor support. -/
theorem floor_all (hB : B ≤ 1) (hc : O.covers v) :
    ∀ g, N.main.rate * O.p g ≤ N.p g := by
  let D := region N.p O.p N.main.rate
  have miss : ∀ g, 0 < O.main.spend g ∨ 0 < O.aux.spend g → g ∉ D := by
    intro g hg h
    exact not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_left (hc g hg) N.main.rp.le)
      (N.main.dom g)) (mem_region.mp h)
  have hm : O.main.bill D = 0 := O.main.none fun g k => miss g (Or.inl k)
  have ha : O.aux.bill D = 0 := O.aux.none fun g k => miss g (Or.inr k)
  apply N.compare O N.main.rp (O.cap N hB N.main hc)
  change O.main.bill D + O.aux.bill D ≤ N.main.bill D + N.aux.bill D
  rw [hm, ha]
  exact add_le_add (N.main.bill_nn D) (N.aux.bill_nn D)

theorem price_on_purchase (hB : B ≤ 1) (hc : O.covers v) (hd : ∀ g, v g ≤ O.p g)
    {g : G} (hg : 0 < N.main.spend g) : N.p g = N.main.rate * O.p g := by
  apply le_antisymm _ (O.floor_all N hB hc g)
  exact (N.main.edge hg).symm.le.trans (mul_le_mul_of_nonneg_left (hd g) N.main.rp.le)

variable (F : Board A f w B) (T : Board A t w B)

/-- Compare two markets with exactly the same opponent, even if that
opponent is inactive. The focal lies at F and tells the truth at T. -/
theorem rate_compare (hB : B ≤ 1) (hf : O.covers f) (ht : O.covers t)
    (hd : ∀ g, f g ≤ O.p g) : T.main.rate ≤ F.main.rate := by
  apply le_of_not_gt
  intro h
  let D := region F.p T.p 1
  have hit : ∀ g, 0 < F.main.spend g → g ∈ D := by
    intro g hg
    have he := O.price_on_purchase F hB hf hd hg
    have hpos : 0 < O.p g := pos_of_mul_pos_right
      (lt_of_lt_of_eq (F.main.price hg) he) F.main.rp.le
    apply mem_high.mpr
    calc
      F.p g = F.main.rate * O.p g := he
      _ < T.main.rate * O.p g := mul_lt_mul_of_pos_right h hpos
      _ ≤ T.p g := O.floor_all T hB ht g
  have hle : ∀ g, T.p g ≤ F.p g := by
    apply F.compare_one T
    change T.main.bill D + T.aux.bill D ≤ F.main.bill D + F.aux.bill D
    have hm : F.main.bill D = 1 := F.main.full hit
    rw [hm]
    exact add_le_add (T.main.bill_le D) (F.aux.moved T.aux zero_lt_one)
  obtain ⟨g, hg⟩ := F.main.buys
  exact not_lt_of_ge (hle g) (mem_high.mp (hit g hg))

end Board
end MNW
