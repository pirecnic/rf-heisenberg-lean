import RFHeisenberg.PhysicalFaceMoments
import RFHeisenberg.PhysicalResidualMoments

/-! # Every finite positive moment order in (QD.5) and (NF.6) -/
namespace RFHeisenberg
open MeasureTheory Real
open scoped Matrix
noncomputable section

private theorem moment_from_even {d N : ℕ} (f : Field d N → ℝ) (hf : Continuous f)
    {p z C : ℝ} (hp : 0<p) (hz : 0<z) (v : ℕ) (hpv : p≤((2*v+2:ℕ):ℝ))
    (h : (∫ g, (f g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ C*z^(2*v+2)) :
    (∫ g, |f g|^p ∂squareFieldLaw (Site d N) 1) ≤ (1+C)*z^p := by
  let ν := squareFieldLaw (Site d N) 1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  let q := 2*v+2
  let X := fun g => |f g|/z
  have hn (g) : 0≤X g := div_nonneg (abs_nonneg _) hz.le
  have he (g) : |f g|^q=(f g)^q := by
    rw [show q=2*(v+1) by dsimp [q];omega,pow_mul,pow_mul,sq_abs]
  have hmajor (g) : (X g)^p ≤ 1+(X g)^q := by
    by_cases hx : X g≤1
    · exact (rpow_le_one (hn g) hx hp.le).trans (le_add_of_nonneg_right (pow_nonneg (hn g) _))
    · have hh := rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hpv
      rw [rpow_natCast] at hh
      exact hh.trans (le_add_of_nonneg_left zero_le_one)
  have hc : Continuous X := hf.abs.div_const z
  have hi : Integrable (fun g => (X g)^q) ν := integrable_continuous_square (by norm_num) (hc.pow q)
  have hnorm : (∫ g, (X g)^q ∂ν)≤C := by
    simp only [X,div_pow,he,integral_div]
    exact (div_le_iff₀ (pow_pos hz _)).mpr h
  have hI := integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => rpow_nonneg (hn g) p)
    ((integrable_const (1:ℝ)).add hi) (Filter.Eventually.of_forall hmajor)
  change (∫ g, X g^p ∂ν) ≤ ∫ g, 1+X g^q ∂ν at hI
  rw [integral_add (integrable_const _) hi,integral_const] at hI
  simp only [measureReal_univ_eq_one,one_smul] at hI
  have hl := hI.trans (add_le_add_left hnorm 1)
  change (∫ g, |f g|^p ∂ν) ≤ _
  simp only [X,div_rpow (abs_nonneg _) hz.le,integral_div] at hl
  exact (div_le_iff₀ (rpow_pos_of_pos hz p)).mp hl

private theorem bilinear_cont {d N : ℕ} (A : Site d N → Site d N → ℝ) :
    Continuous (fun g => cartesianBilinear A g) := by
  unfold cartesianBilinear
  fun_prop

theorem physicalCurrent_moments (d : ℕ) (hd : 5≤d) {p : ℝ} (hp : 0<p) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      (∀ F : RelativeFace d N, (∫ g, |currentFacePotential g μ F|^p ∂squareFieldLaw (Site d N) 1) ≤ C ∧
        ∀ r : ℕ, (∫ g, |currentFacePotential g μ F-localFacePotential μ F F.1.1 r g|^p
          ∂squareFieldLaw (Site d N) 1) ≤ C*exp (-(μ/64)*r*p)) ∧
      ∀ e : PinnedEdgeSlot d N, (∫ g, |secondBondCoefficient g μ e -
        ((relativeCurlMatrix d N)ᵀ *ᵥ currentFacePotential g μ) e|^p ∂squareFieldLaw (Site d N) 1) ≤ C*μ^p := by
  let v := ⌈p⌉₊
  have hv : p ≤ ((2*v+2:ℕ):ℝ) :=
    (Nat.le_ceil p).trans (by exact_mod_cast (by omega : v≤2*v+2))
  obtain ⟨A,hA,ha⟩ := physicalFace_even_uniform d hd v
  obtain ⟨B,hB,hb⟩ := physicalResidual_even_uniform d hd v
  refine ⟨1+A+B,by positivity,?_⟩
  intro N μ hm h₁ hN
  constructor
  · intro F
    obtain ⟨hglobal,hlocal⟩ := ha hm h₁ hN F
    have hc : Continuous (fun g => currentFacePotential g μ F) := by
      simpa only [physical_face_bilinear] using bilinear_cont (faceBilinearKernel μ F)
    constructor
    · have h := moment_from_even _ hc hp (by norm_num : (0:ℝ)<1) v hv (by simpa using hglobal)
      simpa using h.trans (by simp; linarith : (1+A)*(1:ℝ)^p ≤ 1+A+B)
    · intro r
      let z := exp (-(μ/64)*r)
      have hz : 0<z := exp_pos _
      have hzq : z^(2*v+2) = exp (-(μ/32)*r*(v+1)) := by
        rw [← exp_nat_mul]; congr 1; push_cast; ring
      have hzp : z^p = exp (-(μ/64)*r*p) := by
        exact exp_mul .. |>.symm
      have hloc : Continuous (fun g => currentFacePotential g μ F-localFacePotential μ F F.1.1 r g) := by
        simpa only [face_localization_bilinear] using bilinear_cont (outsidePairKernel (faceBilinearKernel μ F) F.1.1 r)
      have h := moment_from_even _ hloc hp hz v hv (by rw [hzq]; exact hlocal r)
      rw [hzp] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)
  · intro e
    have hc : Continuous (fun g => edgeResidual μ g e) := by
      simpa only [edgeResidual_bilinear] using bilinear_cont (edgeResidualKernel μ e)
    simp_rw [edgeResidual_physical hm]
    have h := moment_from_even _ hc hp hm v hv (by simpa only [edgeResidual_physical hm] using hb hm h₁ hN e)
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (rpow_nonneg hm.le p))

end
end RFHeisenberg
