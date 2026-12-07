import RFHeisenberg.ObservedSurgeryExclusion
import RFHeisenberg.ObservedMarkPower

/-! A single exceptional event covering all samplewise corrected ground states at an observed block. -/
namespace RFHeisenberg.Collar
open Seed Chaining MeasureTheory
open scoped ENNReal
noncomputable section
variable {d N w : ℕ}

/-- A sample's corrected ground state can have a wrong observed block through a
large local seed cost or a nonzero selected axis. The existential quantifier
over all ground states is inside the event. -/
def observedBad (hw : 0<w) (hN : w≤N) (o : Wall.Cell d N w) (τ J μ ε δ : ℝ) (r : ℕ) :
    Set (Field d N) := {g | ∃ a : Config d N, IsGroundState J g (correctedConfig μ ε δ r g a) ∧
      (blockIndex o∈seedSet (rectIndex d N w) (rectCost a hw hN) τ ∨ physicalAxes a hw hN o≠0)}

/-- The local samplewise normal-form estimates needed at the selected comparison tubes. -/
def observedNearBounds (hw : 0<w) (hN : w≤N) (o : Wall.Cell d N w) (J μ ε δ : ℝ) (r : ℕ)
    (c C W : ℝ) (Z : Cell d → Field d N → ℝ) (g : Field d N) : Prop :=
  ∀ a : Config d N, IsGroundState J g (correctedConfig μ ε δ r g a) →
  ∀ (P : Finset (Cell d)) (j : ℕ), P⊆rectIndex d N w → ((latticeGraph d).induce (P:Set _)).Connected →
    enclosesSite P (blockIndex o) → j+30≤shellLayers w →
    let A := tube (rectIndex d N w) P (j+8)
    let η := collarWeight (ownedSites (rectOwner hw hN) A) w
    ∀ (p : Real.Angle) (axis : (CoarseComplement A).ConnectedComponent → Real.Angle) (b : Config d N),
      p∈fourWells → (∀ u, axis u∈fourWells) →
      (∀ u : (CoarseComplement A).ConnectedComponent, u.supp.Infinite → axis u=p) →
      (∀ z, η z=0 → extendLabel b z=p) →
      (∀ z, η z=1 → extendLabel b z=extendLabel a z+componentRotation N w A p axis z) →
      trialNearBounds hw hN a b J μ ε δ r g (rotatedField (componentRotation N w A p axis) g)
        c C W (fun v => Z v g) (tube (rectIndex d N w) P (j+20))

/-- The mark and contour tail bounds apply simultaneously to every ground
state of the realization. The finite-volume probability is uniform in the
physical box and in the location of the observed block. -/
theorem eventual_observed_bad_probability_power (hd : 3≤d) (c C : ℝ) (hc : 0<c) (hC : 0≤C)
    {q : ℕ} (hq : 0<q) :
    ∀ᶠ w : ℕ in Filter.atTop, ∀ {N : ℕ} (hw : 2≤w) (hN : w≤N) (o : Wall.Cell d N w)
      (τ J μ ε δ t W : ℝ) (hτ : 0<τ) (hτ' : τ≤axisThreshold d*(w:ℝ)^(d-2))
      (hJ : 0<J) (ht : 0<t) (hW : 0<W) (r : ℕ) (hr : r≤w)
      (Z : Cell d → Field d N → ℝ) (R : ℕ) (p η : ℝ),
    let hw' : 0<w := by omega
    let ν := squareFieldLaw (Site d N) t
    let F := seedTubeFactor d (shellLayers w)
    let u := J*(c*((7:ℝ)⁻¹^d*τ)/4)
    let b := c*((7:ℝ)⁻¹^d*τ)/(32*W*F)
    allSizesThreshold d*(F:ℝ)*(t*Real.sqrt ((2*w)^d:ℕ))≤u →
    (d:ℝ)<p → 0<η → (∀ z, Measurable (Z z)) → (∀ z g, 0≤Z z g) → RangeIndependent ν Z R →
    (∀ z, eLpNorm (fun g => Z z g^q) (ENNReal.ofReal p) ν≤ENNReal.ofReal η) →
    (∀ᵐ g ∂ν, observedNearBounds hw' hN o J μ ε δ r c C W Z g) →
    ν (observedBad hw' hN o τ J μ ε δ r) ≤
      ENNReal.ofReal (((R+1:ℕ):ℝ)^d*animalBoundCoeff d p*η)/ENNReal.ofReal (b^q) +
      ENNReal.ofReal (allSizesPrefactor d*Real.exp
        (-(allSizesRate d/2)*(u/((F:ℝ)*(t*Real.sqrt ((2*w)^d:ℕ))))^2)) := by
  filter_upwards [eventual_observed_surgery_exclusion (d:=d) (by omega) c C hc hC] with w H
  intro N hw hN o τ J μ ε δ t W hτ hτ' hJ ht hW r hr Z R p η hw' ν F u b hthreshold hp hη hm hz hi hsite hNF
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ ht
  have hF : 0<F := by dsimp [F,seedTubeFactor]; positivity
  have hFR := (Nat.cast_pos (α:=ℝ)).2 hF
  have hb : 0<b := by dsimp [b]; positivity
  let E := physicalAllSizesEvent Set.univ J (Wall.translatedCell hw' hN o) F u
  have hsub : observedBad hw' hN o τ J μ ε δ r ≤ᵐ[ν]
      (excessMarks Z (blockIndex o) b ∪ E : Set (Field d N)) := by
    filter_upwards [hNF] with g hnf
    rintro ⟨a,hground,hobs⟩
    obtain ⟨s,_,P,i,_,_,_,_,_,_,_,_,_,hU,hUc,hsize,hmark|hE⟩ :=
      H hw hN a o τ hτ hτ' J μ ε δ hJ r hr g W (fun z => Z z g) hobs hground (hnf a hground)
    · left
      let j := 3+30*i
      let U := tube (rectIndex d N w) P (j+20)
      let S := seedCluster (shellLayers w) (seedSet (rectIndex d N w) (rectCost a hw' hN) τ) s
      change U.card≤F*S.card at hsize
      have hsize' : (U.card:ℝ)≤(F:ℝ)*S.card := by exact_mod_cast hsize
      have hbm : b*(U.card:ℝ)≤c*((7:ℝ)⁻¹^d*(τ*S.card))/(32*W) := by
        apply (mul_le_mul_of_nonneg_left hsize' hb.le).trans
        apply le_of_eq
        dsimp [b]
        field_simp
      refine ⟨U,hU,hUc,hbm.trans_lt ?_⟩
      apply (div_lt_iff₀ (by positivity : 0<32*W)).2
      change c*((7:ℝ)⁻¹^d*(τ*S.card))/32<W*(∑ v∈U, Z v g) at hmark
      linarith only [hmark]
    · exact Or.inr hE
  apply (measure_mono_ae hsub).trans
  apply (measure_union_le _ _).trans
  exact add_le_add (excessMarks_probability_power (by omega) ν Z (blockIndex o) hm hz hi hq hp hη hb hsite)
    (Wall.wall_contour_all_sizes hd hw' hN o J ht F hF u hthreshold)

/-- First-moment version of the bound on all ground states at the observed block. -/
theorem eventual_observed_bad_probability (hd : 3≤d) (c C : ℝ) (hc : 0<c) (hC : 0≤C) :
    ∀ᶠ w : ℕ in Filter.atTop, ∀ {N : ℕ} (hw : 2≤w) (hN : w≤N) (o : Wall.Cell d N w)
      (τ J μ ε δ t W : ℝ) (hτ : 0<τ) (hτ' : τ≤axisThreshold d*(w:ℝ)^(d-2))
      (hJ : 0<J) (ht : 0<t) (hW : 0<W) (r : ℕ) (hr : r≤w)
      (Z : Cell d → Field d N → ℝ) (R : ℕ) (p η : ℝ),
    let hw' : 0<w := by omega
    let ν := squareFieldLaw (Site d N) t
    let F := seedTubeFactor d (shellLayers w)
    let u := J*(c*((7:ℝ)⁻¹^d*τ)/4)
    let b := c*((7:ℝ)⁻¹^d*τ)/(32*W*F)
    allSizesThreshold d*(F:ℝ)*(t*Real.sqrt ((2*w)^d:ℕ))≤u →
    (d:ℝ)<p → 0<η → (∀ z, Measurable (Z z)) → (∀ z g, 0≤Z z g) → RangeIndependent ν Z R →
    (∀ z, eLpNorm (Z z) (ENNReal.ofReal p) ν≤ENNReal.ofReal η) →
    (∀ᵐ g ∂ν, observedNearBounds hw' hN o J μ ε δ r c C W Z g) →
    ν (observedBad hw' hN o τ J μ ε δ r) ≤
      ENNReal.ofReal (((R+1:ℕ):ℝ)^d*animalBoundCoeff d p*η)/ENNReal.ofReal b +
      ENNReal.ofReal (allSizesPrefactor d*Real.exp
        (-(allSizesRate d/2)*(u/((F:ℝ)*(t*Real.sqrt ((2*w)^d:ℕ))))^2)) := by
  simpa only [pow_one] using eventual_observed_bad_probability_power hd c C hc hC
    (q := 1) (by decide)

end
end RFHeisenberg.Collar
