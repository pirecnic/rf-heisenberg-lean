import RFHeisenberg.WickTorque
import RFHeisenberg.SingleSiteTorque
import RFHeisenberg.PhysicalGreenCube

/-! # Exact angular drift of the square-disorder model (QD.2) -/

namespace RFHeisenberg
open MeasureTheory
noncomputable section

/-- The expectation is taken in the physical square product measure; the
coefficient uses the actual Green inverse with both Dirichlet boundaries. -/
theorem mean_fourth_torque {d N : ℕ} (hd : 0 < d) (μ s : ℝ) (x : Site d N) :
    (∫ ξ : Field d N, (torqueJet ξ μ s (pinnedAngularJet ξ μ s) x).coeff 4
       ∂squareFieldLaw (Site d N) 1) =
      massiveFourthCoefficient d N (μ^2) x * Real.sin (4*s) := by
  rw [fourth_torque_square_coordinate_formula, Fintype.sum_prod_type]
  exact singleCoordinate_torque_cumulant hd μ s x

/-- A single angle-independent coefficient at every physical point, with
the stated positive lower bound throughout every box in dimension ≥5. -/
theorem positive_fourth_torque {d N : ℕ} (hd : 5 ≤ d) (μ : ℝ) (x : Site d N) :
    ∃ b : ℝ, 1/(60*(2*d+μ^2)^3) ≤ b ∧ ∀ s : ℝ,
      (∫ ξ : Field d N, (torqueJet ξ μ s (pinnedAngularJet ξ μ s) x).coeff 4
        ∂squareFieldLaw (Site d N) 1) = b * Real.sin (4*s) :=
  ⟨_, KilledWalk.physical_coefficient_QS2 hd (sq_nonneg μ) x,
    fun s => mean_fourth_torque (by omega) μ s x⟩

end
end RFHeisenberg
