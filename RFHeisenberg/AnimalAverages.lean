import RFHeisenberg.AnimalDensity
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Finite-family layer cake for (G.1)

All threshold integrals are nonnegative. No integrability or independence
hypothesis is needed for this part. The class of a site may be any fixed
map to a finite set, in particular its coordinate residues.
-/

namespace RFHeisenberg.Chaining
open MeasureTheory Set RFHeisenberg.Block
open scoped ENNReal Classical
noncomputable section

variable {d : ℕ} {Ω C : Type*}

private def thresholdMark (L : Set (LatticePoint d)) (W : LatticePoint d → Ω → ℝ)
    (x : LatticePoint d) (ω : Ω) (v : ℝ) : ℝ≥0∞ :=
  if x ∈ L ∧ v < W x ω then 1 else 0

/-- Fraction of sites in S belonging to L whose value exceeds v. -/
def densityRatio (S : Finset (LatticePoint d)) (L : Set (LatticePoint d))
    (W : LatticePoint d → Ω → ℝ) (v : ℝ) (ω : Ω) : ℝ≥0∞ :=
  (S.card : ℝ≥0∞)⁻¹ * ∑ x ∈ S, thresholdMark L W x ω v

/-- The largest fraction among the proposed supports; the empty family has maximum zero. -/
def animalMaxDensity (family : Finset (Finset (LatticePoint d))) (L : Set (LatticePoint d))
    (W : LatticePoint d → Ω → ℝ) (v : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ S : ↥family, densityRatio S.val L W v ω

def animalWeightAverage (S : Finset (LatticePoint d)) (W : LatticePoint d → Ω → ℝ)
    (ω : Ω) : ℝ≥0∞ := (S.card : ℝ≥0∞)⁻¹ * ∑ x ∈ S, ENNReal.ofReal (W x ω)

def animalMaxAverage (family : Finset (Finset (LatticePoint d))) (W : LatticePoint d → Ω → ℝ)
    (ω : Ω) : ℝ≥0∞ := ⨆ S : ↥family, animalWeightAverage S.val W ω

theorem densityRatio_eq_card (S : Finset (LatticePoint d)) (L : Set (LatticePoint d))
    (W : LatticePoint d → Ω → ℝ) (v : ℝ) (ω : Ω) :
    densityRatio S L W v ω = ENNReal.ofReal
      (((successes S L (fun x => {ω | v < W x ω}) ω).card : ℝ)/(S.card : ℝ)) := by
  by_cases hs : S.card = 0
  · have he := Finset.card_eq_zero.mp hs
    simp [he, densityRatio]
  have hp : (0:ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hs
  rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [div_eq_mul_inv, mul_comm]
  unfold densityRatio successes
  congr 1
  rw [Finset.card_filter]
  push_cast
  simp [thresholdMark]

theorem densityRatio_le_one (S : Finset (LatticePoint d)) (L : Set (LatticePoint d))
    (W : LatticePoint d → Ω → ℝ) (v : ℝ) (ω : Ω) : densityRatio S L W v ω ≤ 1 := by
  rw [densityRatio_eq_card, ENNReal.ofReal_le_one]
  by_cases hs : S.card = 0
  · simp [hs]
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hs : (0:ℝ) < S.card)).mpr
  rw [one_mul]
  exact_mod_cast Finset.card_filter_le S _

theorem animalMaxDensity_le_one (family : Finset (Finset (LatticePoint d)))
    (L : Set (LatticePoint d)) (W : LatticePoint d → Ω → ℝ) (v : ℝ) (ω : Ω) :
    animalMaxDensity family L W v ω ≤ 1 :=
  iSup_le (fun S => densityRatio_le_one S.val L W v ω)

/-- Passing from a finite-family maximum to the animal event involves no
choice of an optimizing random animal inside the probability estimate. -/
theorem animalMaxDensity_gt_subset (family : Finset (Finset (LatticePoint d)))
    (hf : ∀ S ∈ family, AnchoredSupport S ∧ ((starGraph d).induce (S : Set _)).Connected)
    (L : Set (LatticePoint d)) (W : LatticePoint d → Ω → ℝ) (v : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    {ω | b < (animalMaxDensity family L W v ω).toReal} ⊆
      animalDensityEvent (fun x => {ω | v < W x ω}) L b := by
  intro ω hω
  have hfin := (animalMaxDensity_le_one family L W v ω).trans_lt ENNReal.one_lt_top
  have h := (ENNReal.ofReal_lt_iff_lt_toReal hb hfin.ne).mpr hω
  change ENNReal.ofReal b < ⨆ S : ↥family, densityRatio S.val L W v ω at h
  obtain ⟨S,hS⟩ := lt_iSup_iff.mp h
  rw [densityRatio_eq_card, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb] at hS
  have hs : S.val.card ≠ 0 := by
    intro he
    simp [he, not_lt_of_ge hb] at hS
  refine ⟨S.val, (hf _ S.property).1, (hf _ S.property).2, ?_⟩
  exact (lt_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hs : (0:ℝ) < S.val.card)).mp hS

private theorem thresholdMark_joint [MeasurableSpace Ω] (L : Set (LatticePoint d))
    (W : LatticePoint d → Ω → ℝ) (hm : ∀ x, Measurable (W x)) (x : LatticePoint d) :
    Measurable (fun z : Ω × ℝ => thresholdMark L W x z.1 z.2) := by
  by_cases hx : x ∈ L
  · simpa only [thresholdMark,hx,true_and] using
      (Measurable.ite (measurableSet_lt measurable_snd ((hm x).comp measurable_fst))
        (measurable_const : Measurable (fun _ : Ω × ℝ => (1 : ℝ≥0∞)))
        (measurable_const : Measurable (fun _ : Ω × ℝ => (0 : ℝ≥0∞))))
  · simp [thresholdMark,hx,measurable_const]

theorem densityRatio_joint [MeasurableSpace Ω] (S : Finset (LatticePoint d))
    (L : Set (LatticePoint d)) (W : LatticePoint d → Ω → ℝ) (hm : ∀ x, Measurable (W x)) :
    Measurable (fun z : Ω × ℝ => densityRatio S L W z.2 z.1) :=
  measurable_const.mul (Finset.measurable_fun_sum _ (fun x _ => thresholdMark_joint L W hm x))

theorem animalMaxDensity_joint [MeasurableSpace Ω] (family : Finset (Finset (LatticePoint d)))
    (L : Set (LatticePoint d)) (W : LatticePoint d → Ω → ℝ) (hm : ∀ x, Measurable (W x)) :
    Measurable (fun z : Ω × ℝ => animalMaxDensity family L W z.2 z.1) :=
  Measurable.iSup (fun S => densityRatio_joint S.val L W hm)

theorem animalMaxDensity_toReal_integrable [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (family : Finset (Finset (LatticePoint d))) (L : Set (LatticePoint d))
    (W : LatticePoint d → Ω → ℝ) (hm : ∀ x, Measurable (W x)) (v : ℝ) :
    Integrable (fun ω => (animalMaxDensity family L W v ω).toReal) μ := by
  have hpair : Measurable (fun ω : Ω => (ω, v)) :=
    measurable_id.prodMk (measurable_const (a := v))
  have hmeas := (animalMaxDensity_joint family L W hm).comp hpair
  change Measurable (fun ω => animalMaxDensity family L W v ω) at hmeas
  apply (integrable_const (1 : ℝ)).mono' hmeas.ennreal_toReal.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (animalMaxDensity_le_one family L W v ω)

/-- Converts an estimate for the real expectation into the nonnegative
integral that appears in the threshold-by-threshold Tonelli bound. -/
theorem animalMaxDensity_lintegral_eq [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (family : Finset (Finset (LatticePoint d))) (L : Set (LatticePoint d))
    (W : LatticePoint d → Ω → ℝ) (hm : ∀ x, Measurable (W x)) (v : ℝ) :
    (∫⁻ ω, animalMaxDensity family L W v ω ∂μ) =
      ENNReal.ofReal (∫ ω, (animalMaxDensity family L W v ω).toReal ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (animalMaxDensity_toReal_integrable μ family L W hm v)
    (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))]
  exact lintegral_congr (fun ω => (ENNReal.ofReal_toReal
    ((animalMaxDensity_le_one family L W v ω).trans_lt ENNReal.one_lt_top).ne).symm)

private theorem thresholdMark_integral (L : Set (LatticePoint d)) (W : LatticePoint d → Ω → ℝ)
    (x : LatticePoint d) (ω : Ω) :
    (∫⁻ v in Ioi (0:ℝ), thresholdMark L W x ω v) =
      if x ∈ L then ENNReal.ofReal (W x ω) else 0 := by
  by_cases hx : x ∈ L
  · rw [if_pos hx]
    simp only [thresholdMark, hx, true_and]
    change (∫⁻ v in Ioi (0:ℝ), (Iio (W x ω)).indicator 1 v) = _
    rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
      inter_comm, Ioi_inter_Iio, Real.volume_Ioo, sub_zero]
  · simp [thresholdMark,hx]

private theorem class_density_integral [MeasurableSpace Ω] (S : Finset (LatticePoint d))
    (L : Set (LatticePoint d)) (W : LatticePoint d → Ω → ℝ) (hm : ∀ x, Measurable (W x)) (ω : Ω) :
    (∫⁻ v in Ioi (0:ℝ), densityRatio S L W v ω) =
      (S.card : ℝ≥0∞)⁻¹ * ∑ x ∈ S, if x ∈ L then ENNReal.ofReal (W x ω) else 0 := by
  have h (x : LatticePoint d) : Measurable (fun v => thresholdMark L W x ω v) :=
    (thresholdMark_joint L W hm x).comp (measurable_const.prodMk measurable_id)
  unfold densityRatio
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun x _ => h x)),
    lintegral_finset_sum _ (fun x _ => h x)]
  simp_rw [thresholdMark_integral]

/-- The integral for each class counts exactly the positive site weights in
that class. This equality includes the empty support. For nonnegative W the
positive parts are W itself. -/
theorem animalWeightAverage_layer_eq [MeasurableSpace Ω] [Fintype C] (cls : LatticePoint d → C)
    (S : Finset (LatticePoint d)) (W : LatticePoint d → Ω → ℝ) (hm : ∀ x, Measurable (W x))
    (ω : Ω) :
    animalWeightAverage S W ω =
      ∑ c : C, ∫⁻ v in Ioi (0:ℝ), densityRatio S {x | cls x = c} W v ω := by
  simp_rw [class_density_integral S _ W hm ω]
  rw [← Finset.mul_sum, Finset.sum_comm]
  unfold animalWeightAverage
  simp

theorem animalMaxAverage_layer_le [MeasurableSpace Ω] [Fintype C] (cls : LatticePoint d → C)
    (family : Finset (Finset (LatticePoint d))) (W : LatticePoint d → Ω → ℝ)
    (hm : ∀ x, Measurable (W x)) (ω : Ω) :
    animalMaxAverage family W ω ≤
      ∑ c : C, ∫⁻ v in Ioi (0:ℝ), animalMaxDensity family {x | cls x = c} W v ω := by
  apply iSup_le
  intro S
  rw [animalWeightAverage_layer_eq cls S.val W hm ω]
  apply Finset.sum_le_sum
  intro c _
  exact lintegral_mono (fun _ => le_iSup (fun U : ↥family => densityRatio U.val _ W _ ω) S)

/-- Tonelli interchanges the disorder expectation and positive threshold
integral for each residue class in the finite-family density bound. -/
theorem animalMaxAverage_expectation_layer_le [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    [Fintype C] (cls : LatticePoint d → C) (family : Finset (Finset (LatticePoint d)))
    (W : LatticePoint d → Ω → ℝ) (hm : ∀ x, Measurable (W x)) :
    (∫⁻ ω, animalMaxAverage family W ω ∂μ) ≤
      ∑ c : C, ∫⁻ v in Ioi (0:ℝ), ∫⁻ ω, animalMaxDensity family {x | cls x = c} W v ω ∂μ := by
  let F (c : C) (ω : Ω) (v : ℝ) := animalMaxDensity family {x | cls x = c} W v ω
  have hj (c : C) : Measurable (Function.uncurry (F c)) := animalMaxDensity_joint family _ W hm
  calc
    _ ≤ ∫⁻ ω, ∑ c : C, ∫⁻ v in Ioi (0:ℝ), F c ω v ∂volume ∂μ :=
      lintegral_mono (animalMaxAverage_layer_le cls family W hm)
    _ = _ := by
      rw [lintegral_finset_sum _ (fun c _ => (hj c).lintegral_prod_right)]
      exact Finset.sum_congr rfl fun c _ => lintegral_lintegral_swap (hj c).aemeasurable

end
end RFHeisenberg.Chaining
