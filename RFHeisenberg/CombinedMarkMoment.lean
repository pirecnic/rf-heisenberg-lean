import RFHeisenberg.CombinedWallMark
import RFHeisenberg.WallMarkLpConversion

/-! The sum of the normal energy error and the true (Borel) baseline
fluctuation has a genuine integrable moment. This also verifies the moment
of the local envelope used for a disorder-dependent rotation. -/
namespace RFHeisenberg.Collar
open MeasureTheory Real
open scoped ENNReal
noncomputable section

theorem two_nonnegative_mark_moment {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (q : ℕ) (hq : 0<q) (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x, 0≤f x) (hg₀ : ∀ x, 0≤g x) {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hfi : Integrable (fun x => f x^q) ν) (hgi : Integrable (fun x => g x^q) ν)
    (hfm : (∫ x, f x^q ∂ν)≤a^q) (hgm : (∫ x, g x^q ∂ν)≤b^q) :
    Integrable (fun x => (f x+g x)^q) ν ∧ (∫ x,(f x+g x)^q ∂ν)≤(a+b)^q := by
  constructor
  · apply ((hfi.add hgi).const_mul ((2:ℝ)^q)).mono' (((hf.add hg).pow_const q).aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro x
    change ‖(f x+g x)^q‖≤2^q*(f x^q+g x^q)
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (add_nonneg (hf₀ x) (hg₀ x)) _)]
    rcases le_total (f x) (g x) with h | h
    · calc
        _ ≤ (2*g x)^q := pow_le_pow_left₀ (add_nonneg (hf₀ x) (hg₀ x)) (by linarith) _
        _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg (hf₀ x) _)) (by positivity)
    · calc
        _ ≤ (2*f x)^q := pow_le_pow_left₀ (add_nonneg (hf₀ x) (hg₀ x)) (by linarith) _
        _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (hg₀ x) _)) (by positivity)
  · let X (i : Bool) := if i then f else g
    let B (i : Bool) := if i then a else b
    have H := moment_sum_le ν q hq X B
      (fun i => by cases i <;> assumption)
      (fun i x => by cases i <;> first | exact hf₀ x | exact hg₀ x)
      (fun i => by cases i <;> assumption) (fun i => by cases i <;> assumption)
    simpa [X,B,Fintype.sum_bool] using H

theorem combinedWallMark_rotated_moment {d N w : ℕ} (hd : 0<d) (hw : 0<w) (hN : w≤N)
    {μ t δ W A B : ℝ} (ht : 0<t) (ht₁ : t≤1) (hW : 0<W) (hA : 0≤A) (hB : 0≤B)
    {r : ℕ} (p : ℕ) (hp : 0<p) (m : Seed.Cell d → ℝ) (Z : Seed.Cell d → Field d N → ℝ)
    (hZ : ∀ v, Continuous (Z v)) (h₀ : ∀ v g, 0≤Z v g)
    (hzM : ∀ v, (∫ g, Z v g^(12*p) ∂squareFieldLaw (Site d N) 1)≤(A*t^(1/2:ℝ))^(12*p))
    (hmM : ∀ v, let F (g : Field d N) := |rectBaseline hw hN v μ t δ r g-m v|/W
      let ν := squareFieldLaw (Site d N) 1
      Integrable (fun g => F g^(12*p)) ν ∧ (∫ g,F g^(12*p) ∂ν)≤(B*t^(1/2:ℝ))^(12*p)) :
    let M := combinedWallMark hw hN μ t δ W r m Z
    ∀ v, eLpNorm (fun g => (rotatedMarkEnvelope hw hN 1 M v g)^12) (ENNReal.ofReal (p:ℝ))
      (squareFieldLaw (Site d N) 1) ≤ ENNReal.ofReal ((8^( (2*1+1)^d )*(A+B)^12)*t^4) := by
  intro M
  let F v (g : Field d N) := |rectBaseline hw hN v μ t δ r g-m v|/W
  have hFm (v) : Measurable (F v) := by
    have H : Measurable (rectBaseline hw hN v μ t δ r) := physicalBlockBaseline_measurable hd _ _ μ t δ r
    exact ((H.sub measurable_const).abs).div_const W
  have hF₀ v g : 0≤F v g := div_nonneg (abs_nonneg _) hW.le
  have H (v) := two_nonnegative_mark_moment (squareFieldLaw (Site d N) 1) (12*p) (by omega)
    (Z v) (F v) (hZ v).measurable (hFm v) (h₀ v) (hF₀ v)
    (mul_nonneg hA (Real.rpow_nonneg ht.le _)) (mul_nonneg hB (Real.rpow_nonneg ht.le _))
    (integrable_continuous_square (by norm_num) ((hZ v).pow (12*p))) (hmM v).1 (hzM v) (hmM v).2
  apply rotated_mark_twelfth_moment hw hN 1 p hp M (fun v => (hZ v).measurable.add (hFm v))
    (fun v g => add_nonneg (h₀ v g) (hF₀ v g)) (add_nonneg hA hB) ht ht₁ (fun v => (H v).1)
  intro v
  simpa only [add_mul] using (H v).2

end
end RFHeisenberg.Collar
