import RFHeisenberg.ObservedBadProbability
import RFHeisenberg.ContinuousMeanComparison

/-! From the observed seed event to the good-block angular estimate,
simultaneously for all physical ground states of the sample. -/

namespace RFHeisenberg.Collar
open Seed MeasureTheory
noncomputable section
variable {d N w : ℕ}

/-- A single threshold suffices for classification and for the pinned angular mean. -/
def goodBlockThreshold (d : ℕ) : ℝ :=
  min (axisThreshold d) ((Real.pi/8)^2/(32*(d:ℝ)+2))

theorem goodBlockThreshold_pos (d : ℕ) : 0<goodBlockThreshold d :=
  lt_min (axisThreshold_pos _) (by positivity)

theorem goodBlockThreshold_le_axis (d : ℕ) : goodBlockThreshold d≤axisThreshold d := min_le_left ..

theorem goodBlockThreshold_le_mean (d : ℕ) :
    goodBlockThreshold d≤(Real.pi/8)^2/(32*(d:ℝ)+2) := min_le_right ..

/-- Off the observed event every corrected ground state's label pays its error
to the zero axis using the actual seed cost, also in an enlarged final block. -/
theorem good_observed_label_at_scale (hd : 2≤d) (hw : 0<w) (hN : w≤N) (o : Wall.Cell d N w)
    (τ J μ ε δ : ℝ) (r : ℕ) (g : Field d N) {κ : ℝ} (hκ : 0≤κ)
    (hτ : τ≤κ*(w:ℝ)^(d-2))
    (hg : g∉observedBad hw hN o τ J μ ε δ r) (a : Config d N)
    (hground : IsGroundState J g (correctedConfig μ ε δ r g a)) :
    (∑ z : Wall.Shape o, dist (a (Wall.embed o z)) 0^2) < Wall.blockVolume o*((32*(d:ℝ)+2)*κ) := by
  have hn : blockIndex o∉seedSet (rectIndex d N w) (rectCost a hw hN) τ :=
    fun hs => hg ⟨a,hground,Or.inl hs⟩
  have hzero : physicalAxes a hw hN o=0 := by
    by_contra h
    exact hg ⟨a,hground,Or.inr h⟩
  have ho : blockIndex o∈rectIndex d N w := Finset.mem_image.mpr ⟨o,Finset.mem_univ _,rfl⟩
  have hsmall : seedCost (rectIndex d N w) (rectCost a hw hN) (blockIndex o)<τ :=
    lt_of_not_ge (fun H => hn (Finset.mem_filter.mpr ⟨ho,H⟩))
  have hD := (cost_self_le (rectIndex d N w) (rectCost a hw hN)
    (fun _ _ => labelCost_nonneg ..) ho).trans_lt hsmall
  have ha := (physicalAxes_spec a hw hN o).2
  rw [hzero] at ha
  let E := ∑ z : Wall.Shape o, dist (a (Wall.embed o z)) 0^2
  let L := 32*(d:ℝ)+2
  have hL : 0<L := by dsimp [L]; positivity
  have hwR := (Nat.cast_pos (α:=ℝ)).mpr hw
  have hscaled : (w:ℝ)⁻¹^2*E < (L*κ)*(w:ℝ)^(d-2) := calc
    _ ≤ L*rectCost a hw hN (blockIndex o) := ha
    _ < L*τ := mul_lt_mul_of_pos_left hD hL
    _ ≤ L*(κ*(w:ℝ)^(d-2)) := mul_le_mul_of_nonneg_left hτ hL.le
    _ = _ := (mul_assoc ..).symm
  have he := mul_lt_mul_of_pos_left hscaled (sq_pos_of_pos hwR)
  have h₁ : (w:ℝ)^2*((w:ℝ)⁻¹^2*E)=E := by field_simp
  have h₂ : (w:ℝ)^2*((L*κ)*(w:ℝ)^(d-2))=(w:ℝ)^d*(L*κ) := by
    rw [mul_left_comm,← pow_add,show 2+(d-2)=d by omega,mul_comm]
  rw [h₁,h₂] at he
  exact he.trans_le (mul_le_mul_of_nonneg_right (Touching.shape_volume hw o) (mul_nonneg hL.le hκ))

theorem good_observed_label (hd : 2≤d) (hw : 0<w) (hN : w≤N) (o : Wall.Cell d N w)
    (τ J μ ε δ : ℝ) (r : ℕ) (g : Field d N)
    (hτ : τ≤goodBlockThreshold d*(w:ℝ)^(d-2))
    (hg : g∉observedBad hw hN o τ J μ ε δ r) (a : Config d N)
    (hground : IsGroundState J g (correctedConfig μ ε δ r g a)) :
    (∑ z : Wall.Shape o, dist (a (Wall.embed o z)) 0^2) < Wall.blockVolume o*(Real.pi/8)^2 := by
  have h := good_observed_label_at_scale hd hw hN o τ J μ ε δ r g (goodBlockThreshold_pos d).le hτ hg a hground
  have hcoef := (le_div_iff₀ (by positivity : 0<32*(d:ℝ)+2)).1 (goodBlockThreshold_le_mean d)
  rw [mul_comm] at hcoef
  exact h.trans_le (mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg _))

/-- A measurable exceptional set for the physical field law with exactly the
outer measure of the event quantified over all corrected ground states. -/
def measurableObservedBad (t : ℝ) (hw : 0<w) (hN : w≤N) (o : Wall.Cell d N w)
    (τ J μ ε δ : ℝ) (r : ℕ) : Set (Field d N) :=
  toMeasurable (squareFieldLaw (Site d N) t) (observedBad hw hN o τ J μ ε δ r)

theorem measurableObservedBad_spec (t : ℝ) (hw : 0<w) (hN : w≤N)
    (o : Wall.Cell d N w) (τ J μ ε δ : ℝ) (r : ℕ) :
    let ν := squareFieldLaw (Site d N) t
    let E := observedBad hw hN o τ J μ ε δ r
    let B := measurableObservedBad t hw hN o τ J μ ε δ r
    E⊆B ∧ MeasurableSet B ∧ ν B=ν E := by
  exact ⟨subset_toMeasurable _ _,measurableSet_toMeasurable _ _,measure_toMeasurable _⟩

/-- Applying the physical mean comparison directly with the observed events.
The corrected label is supplied by bijectivity. The remaining analytic inputs
are the observed probabilities, displacement bounds and the zero-trial energy
inequality for this same corrected label and field normalization. -/
theorem expected_ground_angle_of_observed_blocks (hd : 2≤d) {J t : ℝ} (hJ : 0<J) (ht : 0<t)
    (hs : t/J≤1) (hN : wallWidth (t/J)≤N) (τ μ ε δ : ℝ) (hδ : δ<1) (r : ℕ)
    (M b : Site d N → Field d N → ℝ) (R : Field d N → ℝ) {CM CR CP CB : ℝ} :
    let w := wallWidth (t/J)
    let hw := (Wall.wallWidth_bounds (div_pos ht hJ) hs).1
    let ν := squareFieldLaw (Site d N) t
    τ≤goodBlockThreshold d*(w:ℝ)^(d-2) →
    (∀ o : Wall.Cell d N w, ν.real (observedBad hw hN o τ J μ ε δ r)≤CP*(t/J)^2) →
    (∀ x, Integrable (fun g => M x g^2) ν) → (∀ x, Integrable (fun g => b x g^2) ν) →
    Integrable R ν →
    (∀ x, (∫ g, M x g^2 ∂ν)≤CM) → (∀ x, (∫ g, b x g^2 ∂ν)≤CB*(t/J)^2) →
    (∫ g, R g ∂ν)≤CR*(t/J)^6 →
    (∀ᵐ g ∂ν, ∀ a : Config d N, IsGroundState J g (correctedConfig μ ε δ r g a) →
      (∀ x, dist (correctedConfig μ ε δ r g a x) (a x)≤b x g) ∧
      Wall.correctedEnergyDensity a (t/J)≤(t/J)^5*Wall.siteMean (fun x => M x g*dist (a x) 0)+R g) →
    let K := 128*(d:ℝ)+2
    (∫ g, groundMax J g ∂ν) ≤ (2*K^2*CM+4*K*CR+4*Real.pi^2*CP+2*CB)*(t/J)^2 := by
  intro w hw ν hτ hprob hM hb hR hM2 hb2 hRmean hphysical
  let bad (o : Wall.Cell d N w) := measurableObservedBad t hw hN o τ J μ ε δ r
  apply Wall.expected_ground_angle_of_local_bounds hJ ht hs hN M b R bad
    (fun o => (measurableObservedBad_spec t hw hN o τ J μ ε δ r).2.1) hM hb hR hM2 hb2 hRmean
  · intro o
    have he := (measurableObservedBad_spec t hw hN o τ J μ ε δ r).2.2
    exact (congrArg ENNReal.toReal he).le.trans (hprob o)
  · filter_upwards [hphysical] with g hg
    intro U hU
    obtain ⟨a,rfl⟩ := (correctedConfig_bijective (d:=d) (by omega) μ ε hδ r g).surjective U
    obtain ⟨hdisp,henergy⟩ := hg a hU
    refine ⟨a,hdisp,?_,henergy⟩
    intro o hgood
    exact good_observed_label hd hw hN o τ J μ ε δ r g hτ
      (fun he => hgood ((measurableObservedBad_spec t hw hN o τ J μ ε δ r).1 he)) a hU

end
end RFHeisenberg.Collar
