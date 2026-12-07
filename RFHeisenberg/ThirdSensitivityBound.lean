import RFHeisenberg.ThirdSensitivityWords

/-! # (M.8) for the third physical angle response

The bound keeps the field coordinate and the observation site fixed.
Moment estimates precede every spatial sum, with no decorrelation of the
random factors.
-/
namespace RFHeisenberg
open Matrix Real KilledWalk MeasureTheory
open scoped Matrix
noncomputable section

set_option maxHeartbeats 1000000 in
theorem physical_third_sensitivity_M8 (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (s : ℝ) (z x : Site d N) (k : Fin 2),
      ResponseSquareBudget (fun g : Field d N =>
        deriv (fun r => (pinnedAngularJet (perturbField g z k r) μ s).third x) 0)
        (C*envelopeAt (coordinateSensitivityEnvelope d 3) (μ/256) x z) := by
  obtain ⟨C,hC,H⟩ := physical_augmented_green_bounds d (by omega)
  obtain ⟨b,hb,Hb⟩ := third_sensitivity_product_budgets d hd
  let m := 2*(d:ℝ)+1
  let M := 1+b*C+2*(b*C^2*m)+b*C^3*m^2
  have hm : 0≤m := by dsimp [m];positivity
  refine ⟨M,by dsimp [M];positivity,?_⟩
  intro N μ hμ h₁ hN s z x k
  let G := (angularOperator d N μ)⁻¹
  let D := angularMassGradient d N μ
  let L := D*G
  let K := D*G*Dᵀ
  let e : ResponseEndIndex d N := (z,x,k)
  let E (j : ℕ) := derivativeEnd j μ s e
  let c (j : ℕ) (i : AngularMassSlot d N) := randomInsertion j μ s i
  let q := μ/256
  have hq : 0≤q := by dsimp [q];positivity
  let W (j : ℕ) := envelopeAt (d:=d) (N:=N) (spatialKernel j) q
  have Wp (j y t) : 0≤W j y t := mul_nonneg (rpow_nonneg (by positivity) _) (exp_pos _).le
  obtain ⟨hG,hL,hK⟩ := H hμ h₁ hN
  have gbound : |G x z| ≤ C*W 2 x z := by simpa only [massiveEnvelope_eq] using hG x z
  have left (i) : |L i x| ≤ C*W 1 x (rowSite i) := by
    simpa only [massiveEnvelope_symm 1 256 μ (rowSite i) x,massiveEnvelope_eq] using hL i x
  have right (i) : |L i z| ≤ C*W 1 (rowSite i) z := by simpa only [massiveEnvelope_eq] using hL i z
  have middle (i j) : |K i j| ≤ C*W 0 (rowSite i) (rowSite j) := by simpa only [massiveEnvelope_eq] using hK i j
  let S (j : ℕ) := envelopeAt (sensitivitySpatialKernel d j) q x z
  have sp (j) : 0≤S j := mul_nonneg (tsum_nonneg (fun y => mul_nonneg
    (spatialInsertion_nonneg d j y) (rpow_nonneg (by positivity) _))) (exp_pos _).le
  let i₀ : AngularMassSlot d N := .inr x
  have hdir : ResponseSquareBudget (fun g => G x z*E 2 g) (b*C*W 2 x z) := by
    apply ((Hb μ s e i₀ i₀).1.const_mul (G x z)).mono
    exact (mul_le_mul_of_nonneg_right gbound hb).trans_eq (by ring)
  have hsingle (j l : ℕ) (hjl : ∀ i, ResponseSquareBudget (fun g => E j g*c l i g) b) :
      ResponseSquareBudget (fun g => ∑ i, (L i x*L i z)*(E j g*c l i g)) (b*C^2*m*S 0) := by
    have h (i) : ResponseSquareBudget (fun g => (L i x*L i z)*(E j g*c l i g))
        ((b*C^2)*(W 1 x (rowSite i)*W 1 (rowSite i) z)) := by
      apply ((hjl i).const_mul _).mono
      rw [abs_mul]
      have ht := mul_le_mul (left i) (right i) (abs_nonneg _) (mul_nonneg hC.le (Wp ..))
      exact (mul_le_mul_of_nonneg_right ht hb).trans_eq (by ring)
    apply (responseSquareBudget_sum _ _ h).mono
    rw [← Finset.mul_sum]
    have H₀ := finiteInsertionPath_close hd q hq 0 (by decide) x z
    change (∑ i, W 1 x (rowSite i)*W 1 (rowSite i) z) ≤ m^1*S 0 at H₀
    rw [pow_one] at H₀
    exact (mul_le_mul_of_nonneg_left H₀ (by positivity : 0≤b*C^2)).trans_eq (by ring)
  have ht : ResponseSquareBudget (fun g => ∑ j, ∑ i, (L i x*K i j*L j z)*(E 0 g*c 1 i g*c 1 j g))
      (b*C^3*m^2*S 1) := by
    have h (j i) : ResponseSquareBudget (fun g => (L i x*K i j*L j z)*(E 0 g*c 1 i g*c 1 j g))
        ((b*C^3)*(W 1 x (rowSite i)*W 0 (rowSite i) (rowSite j)*W 1 (rowSite j) z)) := by
      apply ((Hb μ s e i j).2.2.2.const_mul _).mono
      simp only [abs_mul]
      have h1 := mul_le_mul (left i) (middle i j) (abs_nonneg _) (mul_nonneg hC.le (Wp ..))
      have h2 := mul_le_mul h1 (right j) (abs_nonneg _) (mul_nonneg (mul_nonneg hC.le (Wp ..)) (mul_nonneg hC.le (Wp ..)))
      exact (mul_le_mul_of_nonneg_right h2 hb).trans_eq (by ring)
    apply (responseSquareBudget_sum _ _ (fun j => responseSquareBudget_sum _ _ (h j))).mono
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    have H₁ := finiteInsertionPath_close hd q hq 1 (by decide) x z
    change (∑ j, (∑ i, W 1 x (rowSite i)*W 0 (rowSite i) (rowSite j))* W 1 (rowSite j) z)≤m^2*S 1 at H₁
    exact (mul_le_mul_of_nonneg_left H₁ (by positivity : 0≤b*C^3)).trans_eq (by ring)
  have h1 := hsingle 0 2 (fun i => (Hb μ s e i i).2.2.1)
  have h2 := hsingle 1 1 (fun i => (Hb μ s e i i).2.1)
  apply (((ht.sub h1).sub h2).add hdir).mono ?_ |>.congr
  · intro g
    have he := physical_third_coordinate (by omega : 0<d) g hμ s z x k
    dsimp only at he
    rw [Matrix.sub_apply,Matrix.neg_apply,physical_second_insertion_entry (by omega : 0<d),
      physical_first_insertion_entry (by omega : 0<d),physical_first_insertion_entry (by omega : 0<d)] at he
    rw [he]
    change (∑ j, ∑ i, (L i x*K i j*L j z)*(E 0 g*c 1 i g*c 1 j g)) -
      (∑ i, (L i x*L i z)*(E 0 g*c 2 i g)) - (∑ i, (L i x*L i z)*(E 1 g*c 1 i g)) + G x z*E 2 g =
        E 0 g*((∑ j, ∑ i, L i x*K i j*L j z*(c 1 i g*c 1 j g))-
          ∑ i, L i x*L i z*c 2 i g) + E 1 g*(-∑ i, L i x*L i z*c 1 i g) + E 2 g*G x z
    rw [mul_sub]
    simp only [mul_neg,Finset.mul_sum,sub_eq_add_neg,mul_comm,mul_left_comm,mul_assoc]
  · have he : envelopeAt (coordinateSensitivityEnvelope d 3) q x z = W 2 x z+S 0+S 1 := by
      simp [envelopeAt,coordinateSensitivityEnvelope,W,S,Finset.sum_range_succ,add_mul,add_assoc]
    rw [he]
    have hb₁ : b*C≤M := by
      dsimp [M]
      linarith only [mul_nonneg (mul_nonneg hb (sq_nonneg C)) hm,
        mul_nonneg (mul_nonneg hb (pow_nonneg hC.le 3)) (sq_nonneg m)]
    have hb₂ : 2*(b*C^2*m)≤M := by dsimp [M];nlinarith only [mul_nonneg hb hC.le,mul_nonneg (mul_nonneg hb (pow_nonneg hC.le 3)) (sq_nonneg m)]
    have hb₃ : b*C^3*m^2≤M := by dsimp [M];nlinarith only [mul_nonneg hb hC.le,mul_nonneg (mul_nonneg hb (sq_nonneg C)) hm]
    nlinarith only [mul_le_mul_of_nonneg_right hb₁ (Wp 2 x z),mul_le_mul_of_nonneg_right hb₂ (sp 0),
      mul_le_mul_of_nonneg_right hb₃ (sp 1)]

end
end RFHeisenberg
