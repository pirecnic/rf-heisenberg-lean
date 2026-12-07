import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RFHeisenberg

/-- The final absorption in the proof following (T.5), with an explicit constant. -/
theorem close_mean_square {x lam0 a b : ℝ} (hx : 0 ≤ x)
    (h : x ≤ a * lam0 * Real.sqrt x + b * lam0^2) :
    x ≤ (a^2 + 2*b) * lam0^2 := by
  nlinarith [sq_nonneg (Real.sqrt x - a * lam0), Real.sq_sqrt hx]

end RFHeisenberg
