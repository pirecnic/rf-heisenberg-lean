import RFHeisenberg.MeanMarkedDensity
import RFHeisenberg.AnimalMomentTail

/-! # Uniform mean error over all anchored star-connected animals (G.1)

The radius enters only through the number of residue classes. The expectation
is taken after the supremum. Positive parts in `animalWeightAverage` allow the
same result for the positive part of a signed site observable.
-/

namespace RFHeisenberg.Chaining
open RFHeisenberg.Block MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

def IsAnchoredAnimal {d : ℕ} (S : Finset (LatticePoint d)) : Prop :=
  AnchoredSupport S ∧ ((starGraph d).induce (S : Set _)).Connected

def animalBoundCoeff (d : ℕ) (p : ℝ) : ℝ := markedMeanCoeff d * (p/(p-d))

private theorem finite_animal_bound {d R : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (family : Finset (Finset (LatticePoint d)))
    (hfamily : ∀ S ∈ family, IsAnchoredAnimal S)
    (W : LatticePoint d → Ω → ℝ) (hm : ∀ z, Measurable (W z)) (hi : RangeIndependent μ W R)
    {p ε : ℝ} (hp : (d:ℝ) < p) (hε : 0 < ε)
    (hsite : ∀ z, eLpNorm (W z) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ε) :
    (∫⁻ ω, animalMaxAverage family W ω ∂μ) ≤
      ENNReal.ofReal (((R+1:ℕ):ℝ)^d * animalBoundCoeff d p * ε) := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hcoef : 0 ≤ markedMeanCoeff d := by
    have hden : 0 < (d:ℝ)-1 := sub_pos.mpr hd'
    unfold markedMeanCoeff markedTailCoeff
    positivity
  apply (animalMaxAverage_expectation_layer_le μ (residueLabel R) family W hm).trans
  have hclass (c : ResidueLabel d R) :
      (∫⁻ v in Ioi (0:ℝ), ∫⁻ ω, animalMaxDensity family (residueClass c) W v ω ∂μ) ≤
        ENNReal.ofReal (animalBoundCoeff d p * ε) := by
    let f (v : ℝ) := ENNReal.ofReal ((momentEnvelope ε p v)^(1/(d:ℝ)))
    calc
      _ ≤ ∫⁻ v in Ioi (0:ℝ), ENNReal.ofReal (markedMeanCoeff d) * f v := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        dsimp only [f]
        rw [← ENNReal.ofReal_mul hcoef]
        apply mean_marked_density hd μ family hfamily W hm hi c v
        · exact le_min zero_le_one (Real.rpow_nonneg (div_nonneg hε.le hv.le) _)
        · intro z
          exact site_moment_tail μ _ (hm z) (zero_lt_one.trans (hd'.trans hp)) hε hv (hsite z)
      _ = _ := lintegral_const_mul' _ f ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (markedMeanCoeff d) * ENNReal.ofReal (p/(p-d)*ε) :=
        mul_le_mul_left' (lintegral_moment_envelope hε (zero_lt_one.trans hd') hp) _
      _ = _ := by rw [← ENNReal.ofReal_mul hcoef]; congr 1; unfold animalBoundCoeff; ring
  calc
    _ ≤ ∑ _c : ResidueLabel d R, ENNReal.ofReal (animalBoundCoeff d p * ε) :=
      Finset.sum_le_sum (fun c _ => hclass c)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, card_residue_labels, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      ring

/-- (G.1), with all finite sets in the infinite lattice allowed as witnesses. -/
theorem anchored_animal_mean {d R : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : LatticePoint d → Ω → ℝ)
    (hm : ∀ z, Measurable (W z)) (hi : RangeIndependent μ W R)
    {p ε : ℝ} (hp : (d:ℝ) < p) (hε : 0 < ε)
    (hsite : ∀ z, eLpNorm (W z) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ε) :
    (∫⁻ ω, ⨆ S : {S : Finset (LatticePoint d) // IsAnchoredAnimal S}, animalWeightAverage S.val W ω ∂μ) ≤
      ENNReal.ofReal (((R+1:ℕ):ℝ)^d * animalBoundCoeff d p * ε) := by
  let A := {S : Finset (LatticePoint d) // IsAnchoredAnimal S}
  let X (a : Finset A) (ω : Ω) := ⨆ i : ↥a, animalWeightAverage i.val.val W ω
  have hmono {a b : Finset A} (hab : a ⊆ b) : X a ≤ X b := by
    intro ω
    exact iSup_le (fun i => le_iSup (fun j : ↥b => animalWeightAverage j.val.val W ω)
      ⟨i.val,hab i.property⟩)
  have hdir : Directed (· ≤ ·) X := fun a b => ⟨a ∪ b, hmono Finset.subset_union_left,
    hmono Finset.subset_union_right⟩
  have hmeas (a : Finset A) : Measurable (X a) := by
    refine Measurable.iSup (fun i => ?_)
    exact measurable_const.mul (Finset.measurable_fun_sum _ (fun z _ => (hm z).ennreal_ofReal))
  have heq (ω : Ω) : (⨆ S : A, animalWeightAverage S.val W ω) = ⨆ a, X a ω := by
    apply le_antisymm
    · exact iSup_le (fun S => le_iSup_of_le ({S} : Finset A) (le_iSup
        (fun i : ↥({S} : Finset A) => animalWeightAverage i.val.val W ω) ⟨S,by simp⟩))
    · exact iSup_le (fun _ => iSup_le (fun i => le_iSup (fun s : A => animalWeightAverage s.val W ω) i.val))
  change (∫⁻ ω, ⨆ S : A, animalWeightAverage S.val W ω ∂μ) ≤ _
  rw [lintegral_congr heq]
  rw [lintegral_iSup_directed_of_measurable hmeas hdir]
  apply iSup_le
  intro a
  let F := a.image (fun i : A => i.val)
  have hf : ∀ s ∈ F, IsAnchoredAnimal s := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    exact i.property
  apply le_trans (lintegral_mono (g := animalMaxAverage F W) ?_)
    (finite_animal_bound hd μ F hf W hm hi hp hε hsite)
  intro ω
  exact iSup_le (fun i => le_iSup (fun s : ↥F => animalWeightAverage s.val W ω)
    ⟨i.val.val, Finset.mem_image_of_mem _ i.property⟩)

end
end RFHeisenberg.Chaining
