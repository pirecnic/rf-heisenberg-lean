import RFHeisenberg.ThirdSensitivityBound
import RFHeisenberg.SquareFieldVariance
import RFHeisenberg.QuarticTorqueField

/-! Uniform moments of the physical third response at a fixed angle and
site, from the derivative of the solved cubic and the coordinate Poincaré
inequality under the actual square-field law. -/
namespace RFHeisenberg
open MeasureTheory MvPolynomial Real KilledWalk
noncomputable section
variable {d N : ℕ}

theorem envelope_square_row {j : ℕ} (hd : 5≤d) (hj : j≤4) {s : ℝ} (hs : 0≤s)
    (x : Site d N) :
    (∑ z, envelopeAt (coordinateSensitivityEnvelope d j) s x z ^2) ≤
      ∑' u : Grid d, coordinateSensitivityEnvelope d j u ^ 2 := by
  let δ (z : Site d N) := gridSite z-gridSite x
  have hinj : Function.Injective δ := by
    intro y z he
    have h := sub_left_inj.mp he
    funext i
    apply Fin.ext
    have h' := congrFun h i
    change ((y i).val:ℤ)=((z i).val:ℤ) at h'
    exact_mod_cast h'
  have hsum := Summable.tsum_le_tsum_of_inj
    (f:=fun z => coordinateSensitivityEnvelope d j (δ z)^2)
    (g:=fun u => coordinateSensitivityEnvelope d j u ^ 2)
    δ hinj (fun _ _ => sq_nonneg _) (fun _ => le_rfl) (hasSum_fintype _).summable
    (coordinateSensitivityEnvelope_sq_summable d j hd hj)
  rw [tsum_fintype] at hsum
  apply le_trans _ hsum
  apply Finset.sum_le_sum
  intro z _
  have he : exp (-s*responseRadius x z) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (Nat.cast_nonneg _))
  have hb := coordinateSensitivityEnvelope_nonneg d j (δ z)
  exact pow_le_pow_left₀ (mul_nonneg hb (exp_pos _).le) (mul_le_of_le_one_right hb he) _

theorem physical_third_square (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (s : ℝ) (x : Site d N),
        (∫ g, ((pinnedAngularJet g μ s).third x)^2 ∂squareFieldLaw (Site d N) 1) ≤ C := by
  obtain ⟨A,hA,H⟩ := physical_third_sensitivity_M8 d hd
  let S := ∑' u : Grid d, coordinateSensitivityEnvelope d 3 u ^2
  have hS : 0≤S := tsum_nonneg fun _ => sq_nonneg _
  refine ⟨2*A^2*S,by positivity,?_⟩
  intro N μ hm h₁ hN s x
  let ν := squareFieldLaw (Site d N) 1
  let b (z : Site d N) := envelopeAt (coordinateSensitivityEnvelope d 3) (μ/256) x z
  obtain ⟨P,hP,hrep⟩ := exists_homogeneous_angular_third μ s x
  have hzero := cubic_square_mean_zero P hP
  have hvar := physical_polynomial_poincare P (hP.totalDegree_le.trans (by decide))
  dsimp only at hvar
  rw [hzero] at hvar
  simp only [sub_zero] at hvar
  have hb (i : Site d N × Fin 2) :
      (∫ g, (evalField (pderiv i P) g)^2 ∂ν) ≤ (A*b i.1)^2 := by
    obtain ⟨z,k⟩ := i
    have h := (H hm h₁ hN s z x k).moment
    simp only [sq_abs] at h
    have hder (g : Field d N) : evalField (pderiv (z,k) P) g =
        deriv (fun r => (pinnedAngularJet (perturbField g z k r) μ s).third x) 0 := by
      rw [←evalField_perturb_derivative]
      simp only [hrep]
    simpa only [hder] using h
  simp_rw [←hrep]
  apply le_trans hvar
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb i))
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,mul_pow,mul_assoc,←Finset.mul_sum]
  have h := envelope_square_row (j:=3) hd (by decide) (s:=μ/256) (by positivity) x
  change A^2*(2*∑ z, b z^2) ≤ 2*(A^2*S)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg A))
    (by norm_num : (0:ℝ)≤2)

theorem physical_third_even_moments (d : ℕ) (hd : 5≤d) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (s : ℝ) (x : Site d N),
        (∫ g, ((pinnedAngularJet g μ s).third x)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ C := by
  obtain ⟨A,hA,ha⟩ := physical_third_square d hd
  let b := (coordinateDamping v)⁻¹^(2*3)
  have hb : 0≤b := by dsimp [b];positivity
  refine ⟨(b*A)^(v+1),by positivity,?_⟩
  intro N μ hm h₁ hN s x
  obtain ⟨P,hP,hrep⟩ := exists_homogeneous_angular_third μ s x
  have H := square_polynomial_even_moment P 3 hP.totalDegree_le (by decide) v
  simp only [hrep] at H
  exact H.trans (pow_le_pow_left₀ (mul_nonneg hb (integral_nonneg fun _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_left (ha hm h₁ hN s x) hb) _)

end
end RFHeisenberg
