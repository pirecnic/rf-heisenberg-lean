import RFHeisenberg.AnimalLayerCake
import RFHeisenberg.AnimalAverages
import RFHeisenberg.ResidueMarks

/-! Mean marked density of the actual anchored supports in one residue class. -/

namespace RFHeisenberg.Chaining
open MeasureTheory Set RFHeisenberg.Block
open scoped ENNReal Classical
noncomputable section

def markedTailCoeff (d : ℕ) : ℝ := 2*(2:ℝ)^d * Real.exp (3*(d:ℝ)+d)

def markedMeanCoeff (d : ℕ) : ℝ := d/((d:ℝ)-1) * (markedTailCoeff d)^(1/(d:ℝ))

set_option maxHeartbeats 800000 in
theorem mean_marked_density {d R : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (family : Finset (Finset (LatticePoint d)))
    (hf : ∀ S ∈ family, AnchoredSupport S ∧ ((starGraph d).induce (S : Set _)).Connected)
    (W : LatticePoint d → Ω → ℝ) (hm : ∀ z, Measurable (W z)) (hi : RangeIndependent μ W R)
    (c : ResidueLabel d R) (v : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (hsite : ∀ z, μ {ω | v < W z ω} ≤ ENNReal.ofReal p) :
    (∫⁻ ω, animalMaxDensity family (residueClass c) W v ω ∂μ) ≤
      ENNReal.ofReal (markedMeanCoeff d * p^(1/(d:ℝ))) := by
  let D := animalMaxDensity family (residueClass c) W v
  have hDjoint := animalMaxDensity_joint family (residueClass c) W hm
  have hpair : Measurable (fun ω : Ω => (ω,v)) := measurable_id.prodMk measurable_const
  have hmD := hDjoint.comp hpair
  change Measurable D at hmD
  have hD (ω) : D ω ≤ 1 := animalMaxDensity_le_one family _ W v ω
  have hfin (ω) : D ω ≠ ⊤ := (lt_of_le_of_lt (hD ω) ENNReal.one_lt_top).ne
  have hDr (ω) : (D ω).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hD ω)
  have hint : Integrable (fun ω => (D ω).toReal) μ := by
    apply (integrable_const (1:ℝ)).mono' hmD.ennreal_toReal.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg] using hDr ω)
  have hcoeff : 0 < markedTailCoeff d := by unfold markedTailCoeff; positivity
  have hdr : (1:ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have htail (b : ℝ) (hb : 0 < b) :
      μ.real {ω | b < (D ω).toReal} ≤ (markedTailCoeff d*p)*b^(-(d:ℝ)) := by
    by_cases hb1 : b ≤ 1
    · have hs := animalMaxDensity_gt_subset family hf (residueClass c) W v hb.le
      have h := (measure_mono hs).trans ((residue_animal_tail (by omega : 0 < d) μ W hm hi c v hsite hb hb1).trans
        (min_le_right ..))
      have hscalar : 2 * (((2/b)^d)*Real.exp (3*(d:ℝ)+d)*p) =
          (markedTailCoeff d*p)*b^(-(d:ℝ)) := by
        rw [Real.rpow_neg hb.le, Real.rpow_natCast, div_pow]
        unfold markedTailCoeff; ring
      have hpos : 0 ≤ (2/b)^d * Real.exp (3*(d:ℝ)+d) := by positivity
      rw [← hscalar]
      unfold Measure.real
      apply ENNReal.toReal_le_of_le_ofReal (by positivity)
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_mul hpos]
      simpa using h
    · have hempty : {ω | b < (D ω).toReal} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          (fun ω hω => (not_lt_of_ge ((hDr ω).trans (le_of_not_ge hb1))) hω)
      rw [hempty,measureReal_empty]
      positivity
  have hh := animal_density_expectation μ hint (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    hdr (mul_nonneg hcoeff.le hp) htail
  have heq : (ENNReal.ofReal (∫ ω, (D ω).toReal ∂μ)) = ∫⁻ ω, D ω ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    exact lintegral_congr (fun ω => ENNReal.ofReal_toReal (hfin ω))
  change (∫⁻ ω, D ω ∂μ) ≤ _
  rw [← heq]
  apply ENNReal.ofReal_le_ofReal
  simpa only [markedMeanCoeff, Real.mul_rpow hcoeff.le hp, mul_assoc] using hh

end
end RFHeisenberg.Chaining
