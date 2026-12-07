import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Algebra in (QD.2) and (QS.2). All quantities are in microscopic units. -/

open scoped BigOperators
namespace RFHeisenberg.FourthOrder

/-- Moments of a standard symmetric uniform coordinate give a negative cumulant. -/
theorem square_cumulant_arithmetic : (1 : ℝ)/5 - 3 * (1/3 : ℝ)^2 = -(2/15) := by
  norm_num

/-- The part of the fourth torque supported at the source site. The third response
at that site includes both the Green diagonal and its nonlinear gradient energy. -/
theorem source_torque (f a g w : ℝ) :
    f * ((f^2*a-a^3/2)*g^3 + (a^3/6)*w)
      + a * (a*g) * (-f*a*g^2) - f*(a*g)^3/6 =
      (f^3*a-(5/3)*f*a^3)*g^3 + f*a^3*w/6 := by ring

/-- Contract the longitudinal and transverse components in the two spin directions. -/
theorem angular_contractions (s : ℝ) :
    Real.cos s ^ 3 * (-Real.sin s) + Real.sin s ^ 3 * Real.cos s = -Real.sin (4*s)/4 ∧
    Real.cos s * (-Real.sin s)^3 + Real.sin s * Real.cos s^3 = Real.sin (4*s)/4 := by
  have h : Real.sin (4*s) =
      4 * Real.sin s * Real.cos s * (Real.cos s ^ 2 - Real.sin s ^ 2) := by
    rw [show 4*s = 2*(2*s) by ring, Real.sin_two_mul, Real.sin_two_mul,
      Real.cos_two_mul']
    ring
  rw [h]
  constructor <;> ring

/-- A fourth-moment bound for a Green column expressed in weighted edge and mass
coordinates. At a Dirichlet pole, its second-moment energy is the diagonal entry. -/
theorem fourth_energy_le {ι : Type*} [Fintype ι] (weight v : ι → ℝ) (a : ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hv : ∀ i, (v i)^2 ≤ a^2)
    (he : ∑ i, weight i * (v i)^2 = a) :
    ∑ i, weight i * (v i)^4 ≤ a^3 := by
  calc
    ∑ i, weight i * (v i)^4 ≤ ∑ i, a^2 * (weight i * (v i)^2) := by
      apply Finset.sum_le_sum
      intro i _
      have hnon : 0 ≤ weight i * (v i)^2 := mul_nonneg (hw i) (sq_nonneg _)
      calc
        weight i * (v i)^4 = (v i)^2 * (weight i * (v i)^2) := by ring
        _ ≤ a^2 * (weight i * (v i)^2) := mul_le_mul_of_nonneg_right (hv i) hnon
    _ = a^3 := by rw [← Finset.mul_sum, he]; ring

/-- Positive lower bound on the angular drift once the two Green estimates in
(QS.1) have been inserted, retaining the sign reversal of the fourth cumulant. -/
theorem coefficient_lower_bound (a w z : ℝ) (hw : w ≤ a^3) (hz : z ≤ 4*a^3) :
    a^3/60 ≤ (-(2/15 : ℝ)) * (-(2/3 : ℝ)*a^3 + w/24 + z/8) := by
  linarith

end RFHeisenberg.FourthOrder
