import RFHeisenberg.PhysicalFaceOverlap
import RFHeisenberg.PhysicalCurrentLp

/-! The actual quadratic current in (T.5), with the full-box corrector
and physical pins. Its random energy payment is independent of the spins. -/
namespace RFHeisenberg.Wall
open Matrix MeasureTheory Real
open scoped Matrix
noncomputable section
variable {d N : ℕ}

def currentPayment (t μ η : ℝ) (g : Field d N) :=
  (4*π/η^2)*t^6*(∑ F, |currentFacePotential g μ F|^3) +
    (t^4/(4*η))*(∑ e, (edgeResidual μ g e)^2)

private theorem residual_young (β r t : ℝ) {η : ℝ} (hη : 0 < η) :
    |t^2*r*β| ≤ η*β^2 + (t^4/(4*η))*r^2 := by
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t)]
  apply (le_of_mul_le_mul_left (a := 4*η) _ (by positivity))
  have he : 4*η*(η*β^2+(t^4/(4*η))*r^2) = (2*η*|β|)^2+(t^2*|r|)^2 := by
    simp only [mul_pow,sq_abs]
    field_simp
    ring
  rw [he]
  nlinarith only [sq_nonneg (2*η*|β|-t^2*|r|)]

theorem physical_current_payment (a : Config d N) (g : Field d N) (t : ℝ)
    {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) :
    |∑ e, t^2 * secondBondCoefficient g μ e * Seed.labelBond a e| ≤
      (((2/π)*η*(8*(d:ℝ)))+η)*(∑ i, ∑ x, bondCost a i x) + currentPayment t μ η g := by
  let k := currentFacePotential g μ
  let β := Seed.labelBond a
  let D := relativeCurlMatrix d N
  let E := ∑ i, ∑ x, bondCost a i x
  have hpair : (∑ e, t^2*((Dᵀ *ᵥ k) e)*β e) = ∑ F, t^2*k F*((D *ᵥ β) F) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    change (Dᵀ *ᵥ k) ⬝ᵥ β = k ⬝ᵥ (D *ᵥ β)
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hsplit : (∑ e, t^2*secondBondCoefficient g μ e*β e) =
      (∑ F, t^2*k F*((D *ᵥ β) F)) + ∑ e, t^2*edgeResidual μ g e*β e := by
    rw [← hpair, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← edgeResidual_physical hμ]
    dsimp only [D,k];ring
  have hF := (Finset.abs_sum_le_sum_abs _ _).trans (winding_payment_all_faces a k t hη)
  have hR := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s:=Finset.univ)
    (fun e _ => residual_young (β e) (edgeResidual μ g e) t hη))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hR
  change |∑ e, t^2*secondBondCoefficient g μ e*β e| ≤ _
  rw [hsplit]
  apply (abs_add_le ..).trans
  apply (add_le_add hF hR).trans_eq
  dsimp only [β, currentPayment, k]
  rw [labelBond_square_sum]
  ring

private theorem card_faces_le :
    (Fintype.card (RelativeFace d N):ℝ) ≤ (2*(d:ℝ))^2 * (N:ℝ)^d := by
  have h := Fintype.card_le_of_injective (Subtype.val : RelativeFace d N → _) Subtype.val_injective
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Site,Fintype.card_fun] at h
  exact_mod_cast (show Fintype.card (RelativeFace d N) ≤ (2*d)^2*N^d from h.trans_eq (by ring))

/-- At the mass `μ=t²` of (T.5) the current error per box has mean
at most `C t⁶ V`, simultaneously for all `N ≥ ceil(t⁻²)`. -/
theorem physical_current_payment_mean (d : ℕ) (hd : 5 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} {t : ℝ}, 0 < t → t ≤ 1 → wallWidth t ≤ N →
      Integrable (currentPayment (d:=d) (N:=N) t (t^2) η) (squareFieldLaw (Site d N) 1) ∧
      (∫ g, currentPayment t (t^2) η g ∂squareFieldLaw (Site d N) 1) ≤ C*t^6*(N:ℝ)^d := by
  obtain ⟨B,hB,hF⟩ := physicalCurrent_moments d hd (by norm_num : (0:ℝ)<(3:ℕ))
  obtain ⟨A,hA,hR⟩ := physicalResidual_square_uniform d hd
  let C := (4*π/η^2)*B*(2*(d:ℝ))^2 + (1/(4*η))*A*(2*d)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro N t ht ht1 hN
  let ν := squareFieldLaw (Site d N) 1
  have hμ : 0<t^2 := sq_pos_of_pos ht
  have h₁ : t^2≤1 := pow_le_one₀ ht.le ht1
  have hn : 1 ≤ t^2*N := by
    have hh : t⁻¹^2 ≤ (N:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
    calc 1 = t^2*t⁻¹^2 := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left hh hμ.le
  let k (F : RelativeFace d N) (g : Field d N) := |currentFacePotential g (t^2) F|^3
  let r (e : PinnedEdgeSlot d N) (g : Field d N) := (edgeResidual (t^2) g e)^2
  have hkI (F) : Integrable (k F) ν := by
    apply integrable_continuous_square (by norm_num)
    dsimp [k];simp only [physical_face_bilinear,cartesianBilinear];fun_prop
  have hrI (e) : Integrable (r e) ν := by
    apply integrable_continuous_square (by norm_num)
    dsimp [r];simp only [edgeResidual_bilinear,cartesianBilinear];fun_prop
  have hk' := (integrable_finset_sum Finset.univ (fun F _ => hkI F)).const_mul ((4*π/η^2)*t^6)
  have hr' := (integrable_finset_sum Finset.univ (fun e _ => hrI e)).const_mul (t^4/(4*η))
  refine ⟨hk'.add hr',?_⟩
  unfold currentPayment
  rw [integral_add hk' hr',integral_const_mul,integral_const_mul,
    integral_finset_sum _ (fun F _ => hkI F),integral_finset_sum _ (fun e _ => hrI e)]
  have hf (F) : (∫ g, k F g ∂ν) ≤ B := by simpa [k] using ((hF hμ h₁ hn).1 F).1
  have hr (e) : (∫ g, r e g ∂ν) ≤ A*(t^2)^2 := hR hμ h₁ hn e
  have hfs := Finset.sum_le_sum (s:=Finset.univ) (fun F _ => hf F)
  have hrs := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => hr e)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hfs hrs
  have hfaces := hfs.trans (mul_le_mul_of_nonneg_right (card_faces_le (d:=d) (N:=N)) hB.le)
  have hbudget := add_le_add (mul_le_mul_of_nonneg_left hfaces
    (show 0 ≤ (4*π/η^2)*t^6 by positivity))
    (mul_le_mul_of_nonneg_left hrs (show 0 ≤ t^4/(4*η) by positivity))
  apply hbudget.trans
  simp only [PinnedEdgeSlot, Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Site,
    Fintype.card_fun,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  dsimp only [C]
  have hsmall := pow_le_one₀ ht.le ht1 (n:=2)
  have hdrop := mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ (1/(4*η))*A*(2*d)*t^6*(N:ℝ)^d by positivity)
  ring_nf at hdrop ⊢
  linarith only [hdrop]

end
end RFHeisenberg.Wall
