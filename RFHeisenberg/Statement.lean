import RFHeisenberg.Model
import RFHeisenberg.FieldLaw
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory

namespace RFHeisenberg

/-- The threshold in (T.2) is the ceiling of (t / J)⁻². -/
noncomputable def wallWidth (lam0 : ℝ) : ℕ := ⌈(lam0⁻¹)^2⌉₊

/-- The continuous-circle assertion (T.2) on page 1. The constants depend only
on the dimension. The integral takes the maximum over ground states inside it. -/
def ContinuousT2 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∃ C : ℝ, 0 < C ∧ ∃ lamD : ℝ, 0 < lamD ∧
    ∀ J t : ℝ, 0 < J → 0 < t → t / J ≤ lamD →
    ∀ N : ℕ, wallWidth (t / J) ≤ N →
      (∫ g : Field d N, groundMax J g ∂squareFieldLaw (Site d N) t) ≤ C * (t / J)^2

end RFHeisenberg
