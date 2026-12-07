import RFHeisenberg.FaceMomentDecay
import RFHeisenberg.RelativePhysicalDecay

/-! # Uniform and localized square-field moments of the actual face potential -/
namespace RFHeisenberg
open MeasureTheory Real KilledWalk
noncomputable section

theorem physicalFace_square_uniform (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N → ∀ (F : RelativeFace d N),
      let ν := squareFieldLaw (Site d N) 1
      (∫ g, (currentFacePotential g μ F)^2 ∂ν) ≤ C ∧
      ∀ r : ℕ, (∫ g,(currentFacePotential g μ F-localFacePotential μ F F.1.1 r g)^2 ∂ν) ≤
        C*exp (-(μ/32)*r) := by
  obtain ⟨a,ha,hA⟩ := relativePhysicalGreen_M7 d (by omega)
  obtain ⟨b,hb,hB⟩ := face_derivative_decay_from_row d hd
  let S := ∑' u : Grid d,(spatialKernel 2 u)^2
  have hS : 0≤S := tsum_nonneg (fun _ => sq_nonneg _)
  let C := b*a^2
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨2*C*S/3,by positivity,?_⟩
  intro N μ hm h₁ hN F
  have Hrow (e : PinnedEdgeSlot d N) :
      |relativeFaceGreen d N μ F e|≤a*faceEnvelope 1 (μ/64) F.1.1 e.1 := by
    simpa only [faceEnvelope,mul_assoc] using (hA hm h₁ hN).2 F e
  have H := hB F hm h₁ hN (by positivity) le_rfl ha.le Hrow
  obtain ⟨habs,hloc⟩ := face_square_moments_from_sensitivity hd μ (μ/64) C F (by positivity) hC H
  refine ⟨habs.trans ?_,?_⟩
  · change C*S/3 ≤ 2*C*S/3
    nlinarith only [mul_nonneg hC hS]
  · intro r
    simpa only [show 2*(μ/64)=μ/32 by ring] using hloc r

theorem physicalFace_even_uniform (d : ℕ) (hd : 5≤d) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N → ∀ (F : RelativeFace d N),
      let ν := squareFieldLaw (Site d N) 1
      (∫ g, (currentFacePotential g μ F)^(2*v+2) ∂ν) ≤ C ∧
      ∀ r : ℕ, (∫ g,(currentFacePotential g μ F-localFacePotential μ F F.1.1 r g)^(2*v+2) ∂ν) ≤
        C*exp (-(μ/32)*r*(v+1)) := by
  obtain ⟨b,hb,hB⟩ := physicalFace_square_uniform d hd
  let D := (coordinateDamping v)⁻¹^4
  have hD : 0≤D := by dsimp [D]; positivity
  refine ⟨(D*b)^(v+1),by positivity,?_⟩
  intro N μ hm h₁ hN F
  obtain ⟨habs,hloc⟩ := hB hm h₁ hN F
  constructor
  · exact (face_even_moment_from_variance μ F v).trans
      (pow_le_pow_left₀ (mul_nonneg hD (integral_nonneg (fun _ => sq_nonneg _)))
        (mul_le_mul_of_nonneg_left habs hD) _)
  · intro r
    have h := (face_local_even_moment_from_variance μ F F.1.1 r v).trans
      (pow_le_pow_left₀ (mul_nonneg hD (integral_nonneg (fun _ => sq_nonneg _)))
        (mul_le_mul_of_nonneg_left (hloc r) hD) _)
    apply h.trans_eq
    rw [← mul_assoc,mul_pow,← Real.exp_nat_mul]
    congr 2
    push_cast
    ring

end
end RFHeisenberg
