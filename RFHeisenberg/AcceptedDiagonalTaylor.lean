import RFHeisenberg.BlockTaylorRemainder

/-! Point and edge expansion for the accepted angular transform that occurs
in the physical Hamiltonian. Replacing the uncut chart costs fifth order. -/
namespace RFHeisenberg
noncomputable section
open MeasureTheory Real Set KilledWalk
variable {d N : ℕ}

private theorem diagonal_trig_lip (a b : ℝ) : |sin a-sin b| ≤ |a-b| ∧ |cos a-cos b| ≤ |a-b| := by
  constructor
  · simpa only [Real.norm_eq_abs,one_mul] using
      (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le (f:=sin)
        (fun _ _ => differentiableAt_sin) (C:=1)
        (fun z _ => by simpa [(hasDerivAt_sin z).deriv] using abs_cos_le_one z) (mem_univ b) (mem_univ a)
  · simpa only [Real.norm_eq_abs,one_mul] using
      (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le (f:=cos)
        (fun _ _ => differentiableAt_cos) (C:=1)
        (fun z _ => by simpa [(hasDerivAt_cos z).deriv] using abs_sin_le_one z) (mem_univ b) (mem_univ a)

private theorem diagonal_field_lip (g : Field d N) (x : Site d N) (hg : ∀ i, |g x i| ≤ 1)
    (a b : ℝ) {t : ℝ} (ht : 0≤t) (ht₁ : t≤1) :
    |-t*longitudinal g a x-(-t*longitudinal g b x)| ≤ 2*|a-b| := by
  obtain ⟨hs,hc⟩ := diagonal_trig_lip a b
  have he : longitudinal g a x-longitudinal g b x =
      g x 0*(cos a-cos b)+g x 1*(sin a-sin b) := by unfold longitudinal;ring
  rw [←mul_sub,abs_mul,abs_neg,abs_of_nonneg ht,he]
  have h := abs_add_le (g x 0*(cos a-cos b)) (g x 1*(sin a-sin b))
  simp only [abs_mul] at h
  apply (mul_le_mul_of_nonneg_right ht₁ (abs_nonneg _)).trans
  rw [one_mul]
  linarith only [h,mul_le_mul (hg 0) hc (abs_nonneg _) zero_le_one,mul_le_mul (hg 1) hs (abs_nonneg _) zero_le_one]

private theorem diag_bond_lip (v w : Site d N → ℝ → ℝ) (e : PinnedEdgeSlot d N) (s : ℝ)
    (k : ℝ) (B : Site d N → ℝ) (h : ∀ x, |v x s-w x s| ≤ k*B x) :
    |transformedBond (siteLift v e.1) (otherLift v e) s s-transformedBond (siteLift w e.1) (otherLift w e) s s|
      ≤ k*(B e.1+(edgeNext e).elim 0 B) := by
  let a := siteLift v e.1 s-otherLift v e s
  let b := siteLift w e.1 s-otherLift w e s
  have he : |(1-cos a)-(1-cos b)|=|cos a-cos b| := by rw [show 1-cos a-(1-cos b)= -(cos a-cos b) by ring,abs_neg]
  change |(1-cos a)-(1-cos b)| ≤ _
  rw [he]
  apply (diagonal_trig_lip a b).2.trans
  cases hh : edgeNext e with
  | none => simpa [a,b,siteLift,otherLift,hh] using h e.1
  | some y =>
    have he : a-b=(v e.1 s-w e.1 s)-(v y s-w y s) := by simp [a,b,siteLift,otherLift,hh];ring
    rw [he,mul_add]
    exact (abs_sub ..).trans (add_le_add (h e.1) (h y))

private theorem weighted_sample_moment {ι : Type*} [Fintype ι] (p : ℕ) (hp : 0<p)
    (Y : ι → Field d N → ℝ) (hc : ∀ i, Continuous (Y i)) (h₀ : ∀ i g,0≤Y i g)
    (b : ℝ) (hb : 0≤b) (hi : ∀ i,(∫ g,(Y i g)^p ∂squareFieldLaw (Site d N) 1)≤b^p)
    (w : ι → ℝ) (hw : ∀ i,0≤w i) :
    (∫ g, (∑ i,w i*Y i g)^p ∂squareFieldLaw (Site d N) 1) ≤ ((∑ i,w i)*b)^p := by
  have h := moment_sum_le (squareFieldLaw (Site d N) 1) p hp (fun i g => w i*Y i g)
    (fun i => w i*b) (fun i => mul_nonneg (hw i) hb) (fun i g => mul_nonneg (hw i) (h₀ i g))
    (fun i => integrable_continuous_square (by norm_num) ((continuous_const.mul (hc i)).pow p))
    (fun i => by simp only [mul_pow,integral_const_mul];exact mul_le_mul_of_nonneg_left (hi i) (pow_nonneg (hw i) _))
  simpa only [Finset.sum_mul] using h

theorem acceptedDiagonalTaylor_moments (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 → ∀ r : ℕ,
      (∀ x : Site d N, ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g,0≤Y g) ∧
        (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C ∧
        ∀ᵐ g ∂squareFieldLaw (Site d N) 1, ∀ s,
          let w := fun y => acceptedLocalCorrection μ t δ r y g
          |-t*longitudinal g (siteLift w x s) x-
            readSiteTaylor t (longitudinal g s x) (transverse g s x) (fun j => blockReadJet j μ r g s x)|≤t^5*Y g) ∧
      (∀ e : PinnedEdgeSlot d N, ActivePinnedSlot e → ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g,0≤Y g) ∧
        (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C ∧ ∀ g s,
          let w := fun y => acceptedLocalCorrection μ t δ r y g
          |transformedBond (siteLift w e.1) (otherLift w e) s s-
            readBondTaylor t (fun j => pinnedGradient (blockReadJet j μ r g s) e)|≤t^5*Y g) := by
  obtain ⟨c,hc,H⟩ := readDiagonalTaylor_uniform_moments d hd v
  obtain ⟨b,hb,B⟩ := physical_fifth_cutoff_error d hd hδ v
  let n := 2*v+2
  let K := max 1 (c+b)
  have hn : 0<n := by dsimp [n];omega
  have hK : 1≤K := le_max_left ..
  have hk₀ : 0≤K := zero_le_one.trans hK
  have hsum : c+b≤K^n := (le_max_right 1 (c+b)).trans (by simpa only [pow_one] using pow_le_pow_right₀ hK hn)
  have hcK : c≤K^n := by linarith
  have hbK : b≤K^n := by linarith
  refine ⟨(3*K)^n,by positivity,?_⟩
  intro N μ t hm hμ hN ht ht₁ r
  obtain ⟨hP,hE⟩ := H hm hμ hN r
  choose S hSc hS₀ hSm hS using hP
  choose E hEc hE₀ hEm hE using hE
  choose D hDc hD₀ hD hDm using B hm hμ hN ht ht₁ r
  let ν := squareFieldLaw (Site d N) 1
  let V (g : Field d N) (y) := localAngleCorrection μ t r y g
  let W (g : Field d N) (y) := acceptedLocalCorrection μ t δ r y g
  have sum_three (A B F : Field d N → ℝ) (hA : Continuous A) (hB : Continuous B) (hF : Continuous F)
      (hA₀ : ∀ g,0≤A g) (hB₀ : ∀ g,0≤B g) (hF₀ : ∀ g,0≤F g)
      (HA : (∫ g,(A g)^n ∂ν)≤K^n) (HB : (∫ g,(B g)^n ∂ν)≤K^n) (HF : (∫ g,(F g)^n ∂ν)≤K^n) :
      (∫ g,(A g+B g+F g)^n ∂ν)≤(3*K)^n := by
    let X : Fin 3 → Field d N → ℝ := ![A,B,F]
    have hc i : Continuous (X i) := by fin_cases i <;> assumption
    have h₀ i g : 0≤X i g := by fin_cases i;exact hA₀ g;exact hB₀ g;exact hF₀ g
    have hi i : (∫ g,(X i g)^n ∂ν)≤K^n := by fin_cases i <;> assumption
    simpa [X,Fin.sum_univ_three,add_assoc] using weighted_sample_moment n hn X hc h₀ K hk₀ hi
      (fun _ => 1) (fun _ => zero_le_one)
  constructor
  · intro x
    refine ⟨fun g => D x g+D x g+S x g,((hDc x).add (hDc x)).add (hSc x),
      fun g => add_nonneg (add_nonneg (hD₀ x g) (hD₀ x g)) (hS₀ x g),
      sum_three _ _ _ (hDc x) (hDc x) (hSc x) (hD₀ x) (hD₀ x) (hS₀ x)
        ((hDm x).trans hbK) ((hDm x).trans hbK) ((hSm x).trans hcK),?_⟩
    filter_upwards [hS x,ae_field_in_square (Site d N) (by norm_num : 0<(1:ℝ))] with g hg hs
    intro s
    have h₁ := diagonal_field_lip g x (fun i => abs_le.mpr (hs x i)) (siteLift (W g) x s) (siteLift (V g) x s) ht ht₁
    simp only [siteLift,add_sub_add_left_eq_sub] at h₁
    have h₂ := (readSiteTaylor_error hd μ s ht ht₁ r g x).trans (mul_le_mul_of_nonneg_left (hg s) (pow_nonneg ht 5))
    apply (abs_sub_le _ (-t*longitudinal g (siteLift (V g) x s) x) _).trans
    have H₁ := h₁.trans (mul_le_mul_of_nonneg_left (hD x g s).1 (by norm_num : (0:ℝ)≤2))
    exact (add_le_add H₁ h₂).trans_eq (by ring)
  · intro e he
    let D' (g : Field d N) := (edgeNext e).elim 0 (fun y => D y g)
    have hC' : Continuous D' := by cases h : edgeNext e with
      | none => simpa [D',h] using (continuous_const : Continuous (fun _ : Field d N => (0:ℝ)))
      | some y => simpa [D',h] using hDc y
    have h₀' g : 0≤D' g := by cases h : edgeNext e <;> simp [D',h,hD₀]
    have hI' : (∫ g,(D' g)^n ∂ν)≤K^n := by cases h : edgeNext e with
      | none => simp [D',h,zero_pow hn.ne',pow_nonneg hk₀ n]
      | some y => simpa [D',h] using (hDm y).trans hbK
    refine ⟨fun g => D e.1 g+D' g+E e g,((hDc e.1).add hC').add (hEc e),
      fun g => add_nonneg (add_nonneg (hD₀ _ g) (h₀' g)) (hE₀ _ g),
      sum_three _ _ _ (hDc _) hC' (hEc _) (hD₀ _) h₀' (hE₀ _) ((hDm _).trans hbK) hI' ((hEm _).trans hcK),?_⟩
    intro g s
    have h₁ := diag_bond_lip (W g) (V g) e s (t^5) (fun y => D y g) (fun y => (hD y g s).1)
    have h₂ := (readBondTaylor_error hd μ s ht ht₁ r g e he).trans (mul_le_mul_of_nonneg_left (hE e g s) (pow_nonneg ht 5))
    apply (abs_sub_le _ (transformedBond (siteLift (V g) e.1) (otherLift (V g) e) s s) _).trans
    exact (add_le_add h₁ h₂).trans_eq (by dsimp [D'];ring)

def acceptedBlockTaylorResidual (μ t δ : ℝ) (r : ℕ) (P : Finset (Site d N))
    (edges : Finset (PinnedEdgeSlot d N)) (g : Field d N) (s : ℝ) :=
  let w := fun y => acceptedLocalCorrection μ t δ r y g
  ((∑ e ∈ edges, transformedBond (siteLift w e.1) (otherLift w e) s s)
    + ∑ x ∈ P,-t*longitudinal g (siteLift w x s) x) -
    ((∑ e ∈ edges, readBondTaylor t (fun j => pinnedGradient (blockReadJet j μ r g s) e))+
      ∑ x ∈ P, readSiteTaylor t (longitudinal g s x) (transverse g s x) (fun j => blockReadJet j μ r g s x))

theorem acceptedBlockTaylorResidual_moment (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 → ∀ (r : ℕ)
      (P : Finset (Site d N)) (edges : Finset (PinnedEdgeSlot d N)), (∀ e∈edges, ActivePinnedSlot e) →
      ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g,0≤Y g) ∧
      (∫ g,(Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ (C*((P.card:ℝ)+edges.card))^(2*v+2) ∧
      ∀ᵐ g ∂squareFieldLaw (Site d N) 1, ∀ s, |acceptedBlockTaylorResidual μ t δ r P edges g s|≤t^5*Y g := by
  obtain ⟨c,hc,H⟩ := acceptedDiagonalTaylor_moments d hd hδ v
  let n := 2*v+2
  let C := max 1 c
  have hn : 0<n := by dsimp [n];omega
  have hC : 1≤C := le_max_left ..
  have hC₀ := zero_le_one.trans hC
  have hcC : c≤C^n := (le_max_right 1 c).trans (by simpa only [pow_one] using pow_le_pow_right₀ hC hn)
  refine ⟨C,hC₀,?_⟩
  intro N μ t hm hμ hN ht ht₁ r P edges he
  obtain ⟨hP,hE⟩ := H hm hμ hN ht ht₁ r
  choose S hSc hS₀ hSm hS using hP
  choose E hEc hE₀ hEm hE using fun i : edges => hE i.val (he i.val i.property)
  let X (i : edges ⊕ P) : Field d N → ℝ := i.elim E (fun j => S j.val)
  have hX (i : edges ⊕ P) : Continuous (X i) := by cases i with
    | inl e => exact hEc e
    | inr x => exact hSc x.val
  have h₀ (i : edges ⊕ P) g : 0≤X i g := by cases i with
    | inl e => exact hE₀ e g
    | inr x => exact hS₀ x.val g
  have hM (i : edges ⊕ P) : (∫ g,(X i g)^n ∂squareFieldLaw (Site d N) 1)≤C^n := by cases i with
    | inl e => exact (hEm e).trans hcC
    | inr x => exact (hSm x.val).trans hcC
  let Y (g : Field d N) := ∑ i, X i g
  refine ⟨Y,continuous_finset_sum _ (fun i _ => hX i),fun g => Finset.sum_nonneg (fun i _ => h₀ i g),?_,?_⟩
  · have hs := moment_sum_le (squareFieldLaw (Site d N) 1) n hn X (fun _ => C) (fun _ => hC₀) h₀
      (fun i => integrable_continuous_square (by norm_num) ((hX i).pow n)) hM
    simpa only [Y,Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_coe,nsmul_eq_mul,Nat.cast_add,
      mul_comm C,add_comm (edges.card:ℝ)] using hs
  · filter_upwards [ae_all_iff.mpr hS] with g hg
    intro s
    unfold acceptedBlockTaylorResidual
    rw [add_sub_add_comm,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
    simp only [Y,Fintype.sum_sum_type,X,Sum.elim_inl,Sum.elim_inr,mul_add,Finset.mul_sum]
    apply (abs_add_le ..).trans
    apply add_le_add
    · rw [←Finset.sum_coe_sort edges]
      exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => hE i g s)
    · rw [←Finset.sum_coe_sort P]
      exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => hg i.val s)

end
end RFHeisenberg
