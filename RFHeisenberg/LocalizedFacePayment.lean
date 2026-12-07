import RFHeisenberg.PhysicalFaceWinding
import RFHeisenberg.PhysicalCurrentLp

/-! # The random term in the winding payment for localized faces -/
namespace RFHeisenberg
open MeasureTheory Real Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

private theorem bilinear_continuous (A : Site d N → Site d N → ℝ) :
    Continuous (fun g => cartesianBilinear A g) := by unfold cartesianBilinear;fun_prop

theorem local_face_continuous (μ : ℝ) (F : RelativeFace d N) (r : ℕ) :
    Continuous (localFacePotential μ F F.1.1 r) := by
  have he (g) := face_localization_bilinear μ F F.1.1 r g
  have hi : localFacePotential μ F F.1.1 r = fun g =>
      cartesianBilinear (faceBilinearKernel μ F) g -
      cartesianBilinear (outsidePairKernel (faceBilinearKernel μ F) F.1.1 r) g := by
    funext g
    rw [← physical_face_bilinear,← he]
    ring
  rw [hi]
  exact (bilinear_continuous _).sub (bilinear_continuous _)

theorem localFace_third_uniform (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (F : RelativeFace d N) (r : ℕ),
        (∫ g, |localFacePotential μ F F.1.1 r g|^3 ∂squareFieldLaw (Site d N) 1) ≤ C := by
  obtain ⟨a,ha,h⟩ := physicalCurrent_moments d hd (by norm_num : 0<((3:ℕ):ℝ))
  refine ⟨8*a,by positivity,?_⟩
  intro N μ hm h₁ hN F r
  let ν := squareFieldLaw (Site d N) 1
  let f (g : Field d N) := currentFacePotential g μ F
  let g (h : Field d N) := f h-localFacePotential μ F F.1.1 r h
  have hf : Continuous f := by simpa [f,physical_face_bilinear] using bilinear_continuous (faceBilinearKernel μ F)
  have hg : Continuous g := hf.sub (local_face_continuous ..)
  have hI (X : Field d N → ℝ) (hX : Continuous X) : Integrable (fun h => |X h|^3) ν :=
    integrable_continuous_square (by norm_num) (hX.abs.pow _)
  have hx (h : Field d N) : |localFacePotential μ F F.1.1 r h|^3 ≤ 4*(|f h|^3+|g h|^3) := by
    have he : localFacePotential μ F F.1.1 r h = f h - g h := by dsimp [g];ring
    rw [he]
    apply (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 3).trans
    nlinarith only [mul_nonneg (add_nonneg (abs_nonneg (f h)) (abs_nonneg (g h)))
      (sq_nonneg (|f h|-|g h|))]
  obtain ⟨hf₁,hg₁⟩ := (h hm h₁ hN).1 F
  have hg₂ := hg₁ r
  simp only [rpow_natCast] at hf₁ hg₂
  have hex : exp (-(μ/64)*r*((3:ℕ):ℝ)) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _)) (by norm_num))
  have hbound : (∫ h, |g h|^3 ∂ν) ≤ a := hg₂.trans (mul_le_of_le_one_right ha.le hex)
  calc
    _ ≤ ∫ h, 4*(|f h|^3+|g h|^3) ∂ν := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => pow_nonneg (abs_nonneg _) 3)
        (((hI f hf).add (hI g hg)).const_mul 4) (Filter.Eventually.of_forall hx)
    _ = 4*((∫ h, |f h|^3 ∂ν)+(∫ h, |g h|^3 ∂ν)) := by rw [integral_const_mul,integral_add (hI f hf) (hI g hg)]
    _ ≤ _ := by change (∫ h, |f h|^3 ∂ν)≤a at hf₁;linarith

/-- The same nonnegative random charge pays the winding of every configuration
on each specified set of faces, including faces incident on pinned bonds. -/
theorem localized_winding_payment (d : ℕ) (hd : 5≤d) {η : ℝ} (hη : 0<η) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (r : ℕ) (t : ℝ) (s : Finset (RelativeFace d N)),
      let K (F : RelativeFace d N) (g : Field d N) := localFacePotential μ F F.1.1 r g
      let R (g : Field d N) := ∑ F ∈ s, (4*π/η^2)*t^6*|K F g|^3
      (∀ g (U : Config d N),
        (∑ F ∈ s, |t^2*K F g*((relativeCurlMatrix d N *ᵥ Seed.labelBond U) F)|) ≤
          (2/π)*η*(∑ F ∈ s, ∑ i, (Wall.faceEdges (Seed.labelBond U) F i)^2)+R g) ∧
      (∫ g, R g ∂squareFieldLaw (Site d N) 1) ≤ C*t^6*s.card := by
  obtain ⟨A,hA,ha⟩ := localFace_third_uniform d hd
  refine ⟨(4*π/η^2)*A,by positivity,?_⟩
  intro N μ hm h₁ hN r t s
  dsimp only
  constructor
  · intro g U
    apply (Finset.sum_le_sum fun F (_ : F∈s) =>
      Wall.physical_face_winding_payment U F t (localFacePotential μ F F.1.1 r g) hη).trans_eq
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
  · let b := (4*π/η^2)*t^6
    have hb : 0≤b := by dsimp [b];positivity
    have hi (F : RelativeFace d N) : Integrable (fun g => b*|localFacePotential μ F F.1.1 r g|^3)
        (squareFieldLaw (Site d N) 1) := integrable_continuous_square (by norm_num)
        (continuous_const.mul ((local_face_continuous μ F r).abs.pow 3))
    rw [integral_finset_sum _ (fun F _ => hi F)]
    simp only [integral_const_mul]
    apply (Finset.sum_le_sum fun F (_ : F∈s) => mul_le_mul_of_nonneg_left (ha hm h₁ hN F r) hb).trans_eq
    simp [b];ring

end
end RFHeisenberg
