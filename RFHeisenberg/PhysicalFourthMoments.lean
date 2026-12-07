import RFHeisenberg.FourthSensitivityBound
import RFHeisenberg.CenteredFourthPolynomial

/-! Uniform square and even moments for the solved centered fourth-order
physical response, including sites next to a pin. -/
namespace RFHeisenberg
open MeasureTheory KilledWalk
noncomputable section

theorem physical_fourth_square (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
    ∀ (s : ℝ) (x : Site d N),
      (∫ g, (centeredAngularFourth g μ s x)^2 ∂squareFieldLaw (Site d N) 1) ≤ C := by
  obtain ⟨A,hA,H⟩ := physical_fourth_sensitivity_M8 d hd
  let S := ∑' u : Grid d, coordinateSensitivityEnvelope d 4 u ^2
  have hS : 0≤S := tsum_nonneg (fun _ => sq_nonneg _)
  refine ⟨2*A^2*S,by positivity,?_⟩
  intro N μ hμ h₁ hN s x
  let ν := squareFieldLaw (Site d N) 1
  let b (z : Site d N) := envelopeAt (coordinateSensitivityEnvelope d 4) (μ/256) x z
  apply (centered_fourth_poincare μ s x).trans
  have hb (i : Site d N × Fin 2) :
      (∫ g, (deriv (fun r => centeredAngularFourth (perturbField g i.1 i.2 r) μ s x) 0)^2 ∂ν) ≤
        (A*b i.1)^2 := by
    simpa only [sq_abs] using (H hμ h₁ hN s i.1 x i.2).moment
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb i)).trans
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_pow,mul_assoc,←Finset.mul_sum]
  have h := envelope_square_row (j:=4) hd (by decide) (s:=μ/256) (by positivity) x
  change A^2*(2*∑ z, b z^2) ≤ 2*(A^2*S)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg A)) (by norm_num)

theorem physical_fourth_even_moments (d : ℕ) (hd : 5≤d) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
    ∀ (s : ℝ) (x : Site d N),
      (∫ g, (centeredAngularFourth g μ s x)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ C := by
  obtain ⟨A,hA,H⟩ := physical_fourth_square d hd
  let b := (coordinateDamping v)⁻¹^8
  have hb : 0≤b := by dsimp [b];positivity
  refine ⟨(b*A)^(v+1),by positivity,?_⟩
  intro N μ hμ h₁ hN s x
  exact (centered_fourth_even_moment_comparison μ s x v).trans
    (pow_le_pow_left₀ (mul_nonneg hb (integral_nonneg fun _ => sq_nonneg _))
      (mul_le_mul_of_nonneg_left (H hμ h₁ hN s x) hb) _)

end
end RFHeisenberg
