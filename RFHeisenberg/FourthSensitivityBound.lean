import RFHeisenberg.FourthLocalMoments

/-! Volume-uniform coordinate sensitivity of the centered fourth correction.
All eight terms of the physical inverse expansion use one disorder sample. -/
namespace RFHeisenberg
open Matrix Real KilledWalk MeasureTheory
open scoped Matrix
noncomputable section

private theorem third_insertion_entry {d N : ℕ} (hd : 0<d) (μ : ℝ)
    (a b c : AngularMassSlot d N → ℝ) (x z : Site d N) :
    let G := (angularOperator d N μ)⁻¹
    let D := angularMassGradient d N μ
    let L := D*G
    let K := D*G*Dᵀ
    (G*angularInsertion μ a*G*angularInsertion μ b*G*angularInsertion μ c*G) x z =
      ∑ k, ∑ j, ∑ i, L i x*K i j*K j k*L k z*(a i*b j*c k) := by
  dsimp only
  let G := (angularOperator d N μ)⁻¹
  let D := angularMassGradient d N μ
  have hg : Gᵀ=G := by ext y w;exact massiveColumn_symm hd (sq_nonneg μ) w y
  have ht : G*Dᵀ=(D*G)ᵀ := by rw [Matrix.transpose_mul,hg]
  rw [three_insertions_factor]
  change ((G*Dᵀ)*diagonal a*(D*G*Dᵀ)*diagonal b*(D*G*Dᵀ)*diagonal c*(D*G)) x z = _
  rw [ht,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal,Matrix.mul_apply,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal,Matrix.transpose_apply]
  ring

private theorem scalar_weight_one {ι : Type*} [Fintype ι] (w c : ι → ℝ) (e : ℝ) :
    e*(∑ i, w i*c i) = ∑ i, w i*(e*c i) := by
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intros;ring

private theorem scalar_weight_two {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (a b : ι → ℝ) (e : ℝ) :
    e*(∑ j, ∑ i, w i j*(a i*b j)) = ∑ j, ∑ i, w i j*(e*a i*b j) := by
  simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intros;ring

private theorem scalar_weight_three {ι : Type*} [Fintype ι] (w : ι → ι → ι → ℝ) (a : ι → ℝ) (e : ℝ) :
    e*(∑ k, ∑ j, ∑ i, w i j k*(a i*a j*a k)) = ∑ k, ∑ j, ∑ i, w i j k*(e*a i*a j*a k) := by
  simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro k _
  apply Finset.sum_congr rfl;intro j _;apply Finset.sum_congr rfl;intros;ring

set_option maxHeartbeats 1400000 in
theorem physical_fourth_sensitivity_M8 (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (s : ℝ) (z x : Site d N) (k : Fin 2),
      ResponseSquareBudget (fun g : Field d N =>
        deriv (fun r => centeredAngularFourth (perturbField g z k r) μ s x) 0)
        (C*envelopeAt (coordinateSensitivityEnvelope d 4) (μ/256) x z) := by
  obtain ⟨C,hC,H⟩ := physical_augmented_green_bounds d (by omega)
  obtain ⟨b,hb,Hb⟩ := fourth_sensitivity_product_budgets d hd
  let m := 2*(d:ℝ)+1
  let M := 1+b*C+3*(b*C^2*m)+3*(b*C^3*m^2)+b*C^4*m^3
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
  have hdir : ResponseSquareBudget (fun g => G x z*E 3 g) (b*C*W 2 x z) := by
    apply ((Hb hμ h₁ hN s e i₀ i₀ i₀).1.const_mul (G x z)).mono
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
  have hdouble (j₁ j₂ j₃ : ℕ) (H : ∀ i j, ResponseSquareBudget (fun g => E j₁ g*c j₂ i g*c j₃ j g) b) : ResponseSquareBudget (fun g => ∑ j, ∑ i, (L i x*K i j*L j z)*(E j₁ g*c j₂ i g*c j₃ j g))
      (b*C^3*m^2*S 1) := by
    have h (j i) : ResponseSquareBudget (fun g => (L i x*K i j*L j z)*(E j₁ g*c j₂ i g*c j₃ j g))
        ((b*C^3)*(W 1 x (rowSite i)*W 0 (rowSite i) (rowSite j)*W 1 (rowSite j) z)) := by
      apply ((H i j).const_mul _).mono
      simp only [abs_mul]
      have h1 := mul_le_mul (left i) (middle i j) (abs_nonneg _) (mul_nonneg hC.le (Wp ..))
      have h2 := mul_le_mul h1 (right j) (abs_nonneg _) (mul_nonneg (mul_nonneg hC.le (Wp ..)) (mul_nonneg hC.le (Wp ..)))
      exact (mul_le_mul_of_nonneg_right h2 hb).trans_eq (by ring)
    apply (responseSquareBudget_sum _ _ (fun j => responseSquareBudget_sum _ _ (h j))).mono
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    have H₁ := finiteInsertionPath_close hd q hq 1 (by decide) x z
    change (∑ j, (∑ i, W 1 x (rowSite i)*W 0 (rowSite i) (rowSite j))* W 1 (rowSite j) z)≤m^2*S 1 at H₁
    exact (mul_le_mul_of_nonneg_left H₁ (by positivity : 0≤b*C^3)).trans_eq (by ring)
  let B := fun i j k => Hb hμ h₁ hN s e i j k
  have hquad : ResponseSquareBudget (fun g => ∑ k, ∑ j, ∑ i,
      (L i x*K i j*K j k*L k z)*(E 0 g*c 1 i g*c 1 j g*c 1 k g)) (b*C^4*m^3*S 2) := by
    have h (k j i) : ResponseSquareBudget (fun g =>
        (L i x*K i j*K j k*L k z)*(E 0 g*c 1 i g*c 1 j g*c 1 k g))
        ((b*C^4)*(W 1 x (rowSite i)*W 0 (rowSite i) (rowSite j)*
          W 0 (rowSite j) (rowSite k)*W 1 (rowSite k) z)) := by
      apply ((B i j k).2.2.2.2.2.2.2.const_mul _).mono
      simp only [abs_mul]
      have h₁ := mul_le_mul (left i) (middle i j) (abs_nonneg _) (mul_nonneg hC.le (Wp ..))
      have h₂ := mul_le_mul h₁ (middle j k) (abs_nonneg _) (mul_nonneg (mul_nonneg hC.le (Wp ..)) (mul_nonneg hC.le (Wp ..)))
      have h₃ := mul_le_mul h₂ (right k) (abs_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg hC.le (Wp ..)) (mul_nonneg hC.le (Wp ..))) (mul_nonneg hC.le (Wp ..)))
      exact (mul_le_mul_of_nonneg_right h₃ hb).trans_eq (by ring)
    apply (responseSquareBudget_sum _ _ (fun k => responseSquareBudget_sum _ _
      (fun j => responseSquareBudget_sum _ _ (h k j)))).mono
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    have H₂ := finiteInsertionPath_close hd q hq 2 (by decide) x z
    change (∑ k, (∑ j, (∑ i, W 1 x (rowSite i)*W 0 (rowSite i) (rowSite j))*
      W 0 (rowSite j) (rowSite k))*W 1 (rowSite k) z) ≤ m^3*S 2 at H₂
    exact (mul_le_mul_of_nonneg_left H₂ (by positivity : 0≤b*C^4)).trans_eq (by ring)
  have a := hsingle 2 1 (fun i => (B i i i).2.1)
  have b₁ := hsingle 1 2 (fun i => (B i i i).2.2.1)
  have c₁ := hsingle 0 3 (fun i => (B i i i).2.2.2.1)
  have u := hdouble 1 1 1 (fun i j => (B i j i).2.2.2.2.1)
  have v := hdouble 0 1 2 (fun i j => (B i j i).2.2.2.2.2.1)
  have w := hdouble 0 2 1 (fun i j => (B i j i).2.2.2.2.2.2.1)
  apply (((((((hquad.neg.add v).add w).sub c₁).add u).sub b₁).sub a).add hdir).mono ?_ |>.congr
  · intro g
    let Cj := fun j => angularInsertion μ (fun i => c j i g)
    have h := physical_fourth_coordinate (by omega : 0<d) g hμ s z x k
    change _ = E 0 g*inverseThird G (Cj 1) (Cj 2) (Cj 3) x z +
      E 1 g*inverseSecond G (Cj 1) (Cj 2) x z + E 2 g*inverseFirst G (Cj 1) x z + E 3 g*G x z at h
    rw [(inverse_jet_words G (Cj 1) (Cj 2) (Cj 3)).2,
      (inverse_jet_words G (Cj 1) (Cj 2) (Cj 3)).1] at h
    simp only [inverseFirst,Matrix.sub_apply,Matrix.add_apply,Matrix.neg_apply] at h
    dsimp only [Cj,G] at h
    rw [third_insertion_entry (by omega : 0<d)] at h
    simp only [physical_second_insertion_entry (by omega : 0<d),
      physical_first_insertion_entry (by omega : 0<d),firstInsertionEntry,secondInsertionEntry] at h
    rw [h]
    change _ = E 0 g*((-(∑ k, ∑ j, ∑ i, L i x*K i j*K j k*L k z*(c 1 i g*c 1 j g*c 1 k g)))+
      (∑ j, ∑ i, L i x*K i j*L j z*(c 1 i g*c 2 j g))+
      (∑ j, ∑ i, L i x*K i j*L j z*(c 2 i g*c 1 j g))-(∑ i, L i x*L i z*c 3 i g)) +
      E 1 g*((∑ j, ∑ i, L i x*K i j*L j z*(c 1 i g*c 1 j g))-(∑ i, L i x*L i z*c 2 i g))+
      E 2 g*(-∑ i, L i x*L i z*c 1 i g)+E 3 g*G x z
    let w1 := fun i => L i x*L i z
    let w2 := fun i j => L i x*K i j*L j z
    let w3 := fun i j k => L i x*K i j*K j k*L k z
    let a := fun i => c 1 i g
    let b := fun i => c 2 i g
    let p := fun i => c 3 i g
    simp only [mul_sub,mul_add,mul_neg]
    rw [scalar_weight_three w3 a (E 0 g),scalar_weight_two w2 a b (E 0 g),
      scalar_weight_two w2 b a (E 0 g),scalar_weight_one w1 p (E 0 g),
      scalar_weight_two w2 a a (E 1 g),scalar_weight_one w1 b (E 1 g),
      scalar_weight_one w1 a (E 2 g),mul_comm (E 3 g) (G x z)]
    abel
  · have he : envelopeAt (coordinateSensitivityEnvelope d 4) q x z = W 2 x z+S 0+S 1+S 2 := by
      simp [envelopeAt,coordinateSensitivityEnvelope,W,S,Finset.sum_range_succ,add_mul,add_assoc]
    rw [he]
    have hC₁ : 0≤b*C := by positivity
    have hC₂ : 0≤b*C^2*m := by positivity
    have hC₃ : 0≤b*C^3*m^2 := by positivity
    have hC₄ : 0≤b*C^4*m^3 := by positivity
    have h₁ : b*C≤M := by dsimp [M];linarith only [hC₂,hC₃,hC₄]
    have h₂ : 3*(b*C^2*m)≤M := by dsimp [M];linarith only [hC₁,hC₃,hC₄]
    have h₃ : 3*(b*C^3*m^2)≤M := by dsimp [M];linarith only [hC₁,hC₂,hC₄]
    have h₄ : b*C^4*m^3≤M := by dsimp [M];linarith only [hC₁,hC₂,hC₃]
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (Wp 2 x z),mul_le_mul_of_nonneg_right h₂ (sp 0),
      mul_le_mul_of_nonneg_right h₃ (sp 1),mul_le_mul_of_nonneg_right h₄ (sp 2)]

end
end RFHeisenberg
