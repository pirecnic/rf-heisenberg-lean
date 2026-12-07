import RFHeisenberg.EdgeResidualMoments
import RFHeisenberg.RelativePhysicalDecay
import RFHeisenberg.AugmentedGreenDecay

/-! # The factor μ in the physical second-order residual flow -/
namespace RFHeisenberg
open MeasureTheory Matrix Real KilledWalk
open scoped Matrix
noncomputable section
variable {d N : ℕ}

private theorem massive_to_face (j : ℕ) (h μ : ℝ) (x y : Site d N) :
    massiveEnvelope j h μ x y=faceEnvelope j (μ/h) x y := by
  unfold massiveEnvelope faceEnvelope
  congr 2
  ring

private theorem face_envelope_weaken (j : ℕ) {a b : ℝ} (hab : a≤b) (x y : Site d N) :
    faceEnvelope j b x y ≤ faceEnvelope j a x y := by
  unfold faceEnvelope
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (by positivity) _)
  apply exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg (responseRadius x y) : (0:ℝ)≤_)]

private theorem face_envelope_pos (j : ℕ) (s : ℝ) (x y : Site d N) :
    0≤faceEnvelope j s x y := mul_nonneg (rpow_nonneg (by positivity) _) (exp_pos _).le

private theorem finite_site_convolution_le (d : ℕ) (hd : 3≤d) (N : ℕ)
    (x z : Site d N) (s : ℝ) (hs : 0≤s) :
    (∑ y : Site d N, faceEnvelope 1 s x y*faceEnvelope 1 s y z) ≤
      ∑ f : PinnedEdgeSlot d N, faceEnvelope 1 s x f.1 *faceEnvelope 1 s f.1 z := by
  let v := fun y : Site d N => faceEnvelope 1 s x y*faceEnvelope 1 s y z
  change (∑ y, v y) ≤ ∑ f : PinnedEdgeSlot d N, v f.1
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Nat.cast_mul,
    Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum]
  have hd' : (1:ℝ)≤d := by exact_mod_cast (by omega : 1≤d)
  have hv : 0≤∑ y,v y := Finset.sum_nonneg fun _ _ => mul_nonneg (face_envelope_pos ..) (face_envelope_pos ..)
  nlinarith only [mul_nonneg (show 0≤(d:ℝ)*2-1 by linarith) hv]

theorem edgeResidual_budget_decay (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (e : PinnedEdgeSlot d N) (z : Site d N),
        edgeSensitivityBudget μ e z ≤ C*μ*faceEnvelope 2 (μ/512) e.1 z := by
  obtain ⟨a,ha,hA⟩ := relativePhysicalGreen_M7 d (by omega)
  obtain ⟨b,hb,hB⟩ := physical_augmented_green_bounds d (by omega)
  obtain ⟨c,hc,hC⟩ := finite_edge_spatial_convolution d (by omega)
  let C := (a*b*129+b^2*513)*c
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro N μ hm h₁ hN e z
  let s := μ/512
  have hs : 0≤s := by dsimp [s]; positivity
  let E (x y : Site d N) := faceEnvelope 1 s x y
  have hp (x y) : 0≤E x y := face_envelope_pos .. 
  have hw (y u : Site d N) :
      μ*faceEnvelope 2 (μ/256) y u ≤ 513*E y u := by
    have h := envelope_mass 1 (by norm_num : 0<(256:ℝ)) hm.le h₁ y u
    norm_num only [Nat.reduceAdd,show (2*(256:ℝ))=512 by norm_num,show (1+(512:ℝ))=513 by norm_num] at h
    simpa only [massive_to_face] using h
  have hewa (y u : Site d N) :
      μ*faceEnvelope 2 (μ/64) y u ≤ 129*E y u := by
    have h := envelope_mass 1 (by norm_num : 0<(64:ℝ)) hm.le h₁ y u
    norm_num only [Nat.reduceAdd,show (2*(64:ℝ))=128 by norm_num,show (1+(128:ℝ))=129 by norm_num] at h
    simp only [massive_to_face] at h
    exact h.trans (mul_le_mul_of_nonneg_left (face_envelope_weaken 1 (by dsimp [s]; linarith : s≤μ/128) _ _) (by norm_num))
  have hgrad (f : PinnedEdgeSlot d N) (u : Site d N) : |gradientColumn μ u f| ≤ b*E f.1 u := by
    have h := (hB hm h₁ hN).2.1 (.inl f) u
    change |gradientColumn μ u f|≤ b*massiveEnvelope 1 256 μ f.1 u at h
    rw [massive_to_face] at h
    exact h.trans (mul_le_mul_of_nonneg_left (face_envelope_weaken 1 (by dsimp [s]; linarith : s≤μ/256) _ _) hb.le)
  have hg (u : Site d N) : μ*|(angularOperator d N μ)⁻¹ u z| ≤ (b*513)*E u z := by
    have h := (hB hm h₁ hN).1 u z
    rw [massive_to_face] at h
    calc _ ≤ b*(μ*faceEnvelope 2 (μ/256) u z) := (mul_le_mul_of_nonneg_left h hm.le).trans_eq (by ring)
         _ ≤ _ := (mul_le_mul_of_nonneg_left (hw u z) hb.le).trans_eq (by ring)
  have hfirst (f : PinnedEdgeSlot d N) :
      |μ^2*(edgeMassOperator d N μ)⁻¹ e f| * |gradientColumn μ z f| ≤
        (μ*a*b*129)*(E e.1 f.1*E f.1 z) := by
    by_cases hf : ActivePinnedSlot f
    · have H := (hA hm h₁ hN).1 e f hf
      change _≤a*spatialKernel 2 _*exp _ at H
      rw [mul_assoc] at H
      have HM : |μ^2*(edgeMassOperator d N μ)⁻¹ e f| ≤ (μ*a*129)*E e.1 f.1 := by
        rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
        calc _ ≤ (μ*a)*(μ*faceEnvelope 2 (μ/64) e.1 f.1) :=
                   (mul_le_mul_of_nonneg_left H (sq_nonneg μ)).trans_eq (by unfold faceEnvelope;ring)
             _ ≤ _ := (mul_le_mul_of_nonneg_left (hewa ..) (mul_nonneg hm.le ha.le)).trans_eq (by ring)
      exact (mul_le_mul HM (hgrad f z) (abs_nonneg _) (mul_nonneg (by positivity) (hp ..))).trans_eq (by ring)
    · have H := pinnedIncidence_green_eq_endpointDiff (μ^2) f z
      rw [if_neg hf] at H
      have hz : gradientColumn μ z f=0 := H
      rw [hz,abs_zero,mul_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (hp ..) (hp ..))
  have hsecond (u : Site d N) :
      |μ^2*gradientColumn μ u e| * |(angularOperator d N μ)⁻¹ u z| ≤
        (μ*b^2*513)*(E e.1 u*E u z) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    have h := mul_le_mul (hgrad e u) (hg u) (mul_nonneg hm.le (abs_nonneg _)) (mul_nonneg hb.le (hp ..))
    exact (show μ^2*|gradientColumn μ u e| * |(angularOperator d N μ)⁻¹ u z|=
      μ*(|gradientColumn μ u e| * (μ*|(angularOperator d N μ)⁻¹ u z|)) by ring).le.trans
        ((mul_le_mul_of_nonneg_left h hm.le).trans_eq (by ring))
  have hsE : (∑ f : PinnedEdgeSlot d N, E e.1 f.1 * E f.1 z) ≤ c*faceEnvelope 2 s e.1 z := hC e.1 z s hs
  have hsS := (finite_site_convolution_le d (by omega) N e.1 z s hs).trans hsE
  apply (add_le_add (Finset.sum_le_sum fun f _ => hfirst f) (Finset.sum_le_sum fun u _ => hsecond u)).trans
  simp only [← Finset.mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hsE (by positivity : 0≤μ*a*b*129))
    (mul_le_mul_of_nonneg_left hsS (by positivity : 0≤μ*b^2*513))).trans_eq (by dsimp [C,E,s];ring)

end
end RFHeisenberg
