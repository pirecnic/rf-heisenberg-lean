import RFHeisenberg.ComponentColorContour
import RFHeisenberg.AnimalBound
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Uniform tails for the excess marks on a physical comparison tube around any observed block. -/
namespace RFHeisenberg.Collar
open Seed Chaining Block SimpleGraph MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
variable {d R : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem rangeIndependent_translate (μ : Measure Ω) (Z : Cell d → Ω → ℝ) (x : Cell d)
    (hi : RangeIndependent μ Z R) : RangeIndependent μ (fun z => Z (z+x)) R := by
  intro L hL
  let T := (fun z : Cell d => z+x) '' L
  have hT : ∀ z∈T, ∀ y∈T, z≠y → ∃ i, R<(z i-y i).natAbs := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨y,hy,rfl⟩ hne
    have he : z≠y := fun hh => hne (congrArg (·+x) hh)
    obtain ⟨i,hi⟩ := hL z hz y hy he
    exact ⟨i,by simpa only [Pi.add_apply,add_sub_add_right_eq_sub] using hi⟩
  let f (z : L) : T := ⟨z.val+x,z.val,z.property,rfl⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (add_right_cancel (congrArg Subtype.val he))
  exact iIndepFun.precomp hf (hi T hT)

/-- The event admits any nearest-neighbor connected set enclosing the observer. -/
def excessMarks (Z : Cell d → Ω → ℝ) (x : Cell d) (b : ℝ) : Set Ω :=
  {ω | ∃ U : Finset (Cell d), enclosesSite U x ∧ ((latticeGraph d).induce (U:Set _)).Connected ∧
    b*U.card<∑ v∈U, Z v ω}

theorem excessMarks_probability (hd : 2≤d) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Cell d → Ω → ℝ) (x : Cell d) (hm : ∀ v, Measurable (Z v))
    (hz : ∀ v ω, 0≤Z v ω) (hi : RangeIndependent μ Z R)
    {p ε b : ℝ} (hp : (d:ℝ)<p) (hε : 0<ε) (hb : 0<b)
    (hsite : ∀ v, eLpNorm (Z v) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ε) :
    μ (excessMarks Z x b) ≤
      ENNReal.ofReal (((R+1:ℕ):ℝ)^d*animalBoundCoeff d p*ε)/ENNReal.ofReal b := by
  classical
  let Z' (v : Cell d) := Z (v+x)
  let F := fun ω => ⨆ S : {S : Finset (Cell d) // IsAnchoredAnimal S}, animalWeightAverage S.val Z' ω
  have hF : Measurable F := by
    apply Measurable.iSup
    intro S
    exact measurable_const.mul (Finset.measurable_fun_sum _ (fun v _ => (hm (v+x)).ennreal_ofReal))
  have hsub : excessMarks Z x b ⊆ {ω | ENNReal.ofReal b≤F ω} := by
    rintro ω ⟨U,hen,hconn,hex⟩
    let T := centeredSupport x U
    have hT := centeredSupport_connected x U hconn
    have hstar : ((starGraph d).induce (T:Set (Cell d))).Connected := by
      let φ : (latticeGraph d).induce (T:Set (Cell d)) →g (starGraph d).induce (T:Set (Cell d)) :=
        { toFun := id, map_rel' := fun hh => (nearestToStar d).map_adj hh }
      exact hT.map φ Function.surjective_id
    let A : {S : Finset (Cell d) // IsAnchoredAnimal S} :=
      ⟨T,centeredSupport_anchored x U hen,hstar⟩
    apply le_trans _ (le_iSup (fun S : {S : Finset (Cell d) // IsAnchoredAnimal S} => animalWeightAverage S.val Z' ω) A)
    have hc : 0<U.card := Finset.card_pos.mpr (by obtain ⟨v⟩ := hconn.nonempty; exact ⟨v.val,v.property⟩)
    have hW : (∑ v∈T, Z' v ω)=∑ v∈U, Z v ω := by
      unfold T centeredSupport
      rw [Finset.sum_image (fun _ _ _ _ he => sub_left_inj.mp he)]
      simp [Z']
    have hraw : b ≤ (∑ v∈T, Z' v ω)/U.card := by
      rw [hW]
      exact (le_div_iff₀ (by exact_mod_cast hc)).2 hex.le
    have he := ENNReal.ofReal_le_ofReal hraw
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hc),ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun v _ => hz (v+x) ω)] at he
    change ENNReal.ofReal b≤(T.card:ℝ≥0∞)⁻¹*_
    simpa only [T,card_centeredSupport,div_eq_mul_inv,mul_comm] using he
  have hmark := meas_ge_le_lintegral_div (μ:=μ) hF.aemeasurable (ENNReal.ofReal_ne_zero_iff.mpr hb) ENNReal.ofReal_ne_top
  apply (measure_mono hsub).trans (hmark.trans ?_)
  simp only [div_eq_mul_inv]
  apply mul_le_mul_right'
  exact anchored_animal_mean hd μ Z' (fun z => hm (z+x)) (rangeIndependent_translate μ Z x hi)
    hp hε (fun z => hsite (z+x))

end
end RFHeisenberg.Collar
