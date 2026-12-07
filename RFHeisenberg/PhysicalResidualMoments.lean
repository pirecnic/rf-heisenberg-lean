import RFHeisenberg.PhysicalResidualDecay

/-! # Moments of the physical edge residual in (QD.5)

The derivative estimate carries one power of the mass. Its square is
summable over source sites in dimensions at least five, with a bound
independent of the finite box. The bilinear identity then supplies the
moments of the actual difference of the second bond coefficient and the
curl-adjoint of the face potential.
-/
namespace RFHeisenberg
open MeasureTheory Real KilledWalk
open scoped Matrix
noncomputable section

theorem physicalResidual_square_uniform (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ e : PinnedEdgeSlot d N,
        (∫ g, (edgeResidual μ g e)^2 ∂squareFieldLaw (Site d N) 1) ≤ C*μ^2 := by
  obtain ⟨a,ha,hA⟩ := edgeResidual_budget_decay d hd
  let K : ℝ := 8*(4*exp 10.4)
  let S := ∑' u : Grid d, (spatialKernel 2 u)^2
  have hK : 0≤K := by dsimp [K]; positivity
  have hS : 0≤S := tsum_nonneg fun _ => sq_nonneg _
  refine ⟨K*a^2*S/12,by positivity,?_⟩
  intro N μ hm h₁ hN e
  let ν := squareFieldLaw (Site d N) 1
  let k (z : Site d N) := spatialKernel 2 (gridSite z-gridSite e.1)
  let D (z : Site d N) (g : Field d N) := deriv (fun r => edgeResidual μ (perturbField g z 0 r) e) 0
  have hpt (z : Site d N) : (∫ g, (D z g)^2 ∂ν) ≤ (K*(a*μ)^2/4)*(k z)^2 := by
    have hk : 0≤k z := rpow_nonneg (by positivity) _
    have hE : faceEnvelope 2 (μ/512) e.1 z ≤ k z := by
      change k z * exp _ ≤ k z
      apply mul_le_of_le_one_right hk
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
    have hB := (hA hm h₁ hN e z).trans (mul_le_mul_of_nonneg_left hE (mul_nonneg ha.le hm.le))
    have hpos : 0≤edgeSensitivityBudget μ e z := by unfold edgeSensitivityBudget; positivity
    have h := (edgeResidual_coordinate_square hd hm e z 0).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hB 2) hK)
    change (∫ g, (2*D z g)^2 ∂ν) ≤ K*(a*μ*k z)^2 at h
    simp only [mul_pow,integral_const_mul] at h
    nlinarith only [h]
  rw [edgeResidual_square_from_derivatives]
  change (1/3:ℝ)*(∑ z, ∫ g, (D z g)^2 ∂ν) ≤ _
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hpt z) (by norm_num : 0≤(1/3:ℝ))).trans
  rw [← Finset.mul_sum]
  have hh : ∑ z, (k z)^2 ≤ S := spatialKernel_square_row hd e.1
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (by positivity : 0≤K*(a*μ)^2/4)) (by norm_num)).trans_eq (by ring)

theorem physicalResidual_even_uniform (d : ℕ) (hd : 5≤d) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ e : PinnedEdgeSlot d N,
        (∫ g, (secondBondCoefficient g μ e -
            ((relativeCurlMatrix d N)ᵀ *ᵥ currentFacePotential g μ) e)^(2*v+2)
          ∂squareFieldLaw (Site d N) 1) ≤ C*μ^(2*v+2) := by
  obtain ⟨b,hb,h⟩ := physicalResidual_square_uniform d hd
  let D := (coordinateDamping v)⁻¹^4
  have hD : 0≤D := by dsimp [D]; positivity
  refine ⟨(D*b)^(v+1),by positivity,?_⟩
  intro N μ hm h₁ hN e
  simp_rw [edgeResidual_physical hm]
  apply (edgeResidual_moment_from_square μ e v).trans
  apply (pow_le_pow_left₀ (mul_nonneg hD (integral_nonneg fun _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_left (h hm h₁ hN e) hD) (v+1)).trans_eq
  rw [← mul_assoc,mul_pow,← pow_mul,Nat.mul_add,Nat.mul_one]

end
end RFHeisenberg
