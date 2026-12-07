import RFHeisenberg.WallPartition
import RFHeisenberg.SelectedWell
import RFHeisenberg.Statement
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The last block sum in the proof of (T.2). A single exceptional event
per block is allowed for all configurations; the estimate uses the
exceptional *volume fraction*, including the weights of the final blocks. -/

namespace RFHeisenberg.Wall
open MeasureTheory Set Metric
noncomputable section

variable {d N w : ℕ}

def blockVolume (j : Cell d N w) : ℝ := Fintype.card (Shape j)

theorem sum_blockVolume (hw : 0 < w) (hN : w ≤ N) :
    ∑ j : Cell d N w, blockVolume j = (N:ℝ)^d := by
  simpa [blockVolume, Site] using (sum_blocks (d := d) hw hN (fun _ => (1:ℝ)))

def exceptionalFraction (bad : Cell d N w → Prop) [DecidablePred bad] : ℝ :=
  (∑ j, if bad j then blockVolume j else 0) / (N:ℝ)^d

def correctedEnergyDensity (a : Config d N) (lam : ℝ) : ℝ :=
  ((∑ i, ∑ x, bondCost a i x) + lam^4 * ∑ x, infDist (a x) fourWells ^ 2) / (N:ℝ)^d

private theorem block_bound (hw : 0 < w) (a : Config d N) (j : Cell d N w)
    (bad : Prop) [Decidable bad]
    (hgood : ¬bad → (∑ k : Shape j, dist (a (embed j k)) 0 ^ 2) <
      blockVolume j * (Real.pi/8)^2) :
    (∑ k : Shape j, dist (a (embed j k)) 0 ^ 2) ≤
      32*(d:ℝ)*w^2*(∑ i, ∑ k : Shape j, Block.edgeSq (fun z => a (embed j z)) i k) +
      2*(∑ k : Shape j, infDist (a (embed j k)) fourWells ^ 2) +
      Real.pi^2*(if bad then blockVolume j else 0) := by
  classical
  let u (k : Shape j) := a (embed j k)
  by_cases h : bad
  · have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k (_ : k ∈ Finset.univ) =>
        pow_le_pow_left₀ dist_nonneg (dist_angle_zero_le_pi (u k)) 2)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    rw [if_pos h]
    apply hsum.trans
    change blockVolume j * Real.pi^2 ≤ _
    rw [mul_comm (blockVolume j)]
    apply le_add_of_nonneg_left
    unfold Block.edgeSq
    positivity
  · letI : Nonempty (Shape j) := ⟨fun i => ⟨0, hw.trans_le (width_bounds hw (j i)).1⟩⟩
    letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
    letI : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2*Real.pi)))
    have hc : Continuous (fun q : Real.Angle => ∑ k, dist (u k) q ^ 2) := by fun_prop
    obtain ⟨q,_,hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
    have he := selected_well_block_bound u q (fun z => isMinOn_iff.mp hm z (mem_univ _))
      (hgood h) (2*w) (fun i => (width_bounds hw (j i)).2.le)
    rw [if_neg h, mul_zero, add_zero]
    push_cast at he
    convert he using 1
    ring

/-- Samplewise estimate. The same set of exceptional blocks can be used
before taking a supremum over the ground states of that sample. -/
theorem mean_angle_from_blocks (hw : 0 < w) (hN : w ≤ N) (a : Config d N)
    (bad : Cell d N w → Prop) [DecidablePred bad]
    (hgood : ∀ j, ¬bad j → (∑ k : Shape j, dist (a (embed j k)) 0 ^ 2) <
      blockVolume j * (Real.pi/8)^2) :
    meanSquaredAngle a ≤
      (32*(d:ℝ)*w^2*(∑ i, ∑ x, bondCost a i x) + 2*∑ x, infDist (a x) fourWells ^ 2) /
        (N:ℝ)^d + Real.pi^2 * exceptionalFraction bad := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => block_bound hw a j (bad j) (hgood j))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  rw [sum_blocks hw hN (fun x => dist (a x) 0 ^ 2),
    sum_blocks hw hN (fun x => infDist (a x) fourWells ^ 2)] at hh
  have hE := mul_le_mul_of_nonneg_left (sum_internal_edges_le hw hN a)
    (show 0 ≤ 32*(d:ℝ)*w^2 by positivity)
  unfold meanSquaredAngle exceptionalFraction
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [hh,hE]

theorem wallWidth_bounds {lam : ℝ} (hp : 0 < lam) (hs : lam ≤ 1) :
    0 < wallWidth lam ∧ lam^4*(wallWidth lam : ℝ)^2 ≤ 4 := by
  have hi : 1 ≤ lam⁻¹ := (one_le_inv₀ hp).mpr hs
  have hlo := Nat.le_ceil (lam⁻¹^2)
  have hup := Nat.ceil_lt_add_one (sq_nonneg lam⁻¹)
  have hb : (1:ℝ) ≤ lam⁻¹^2 := one_le_pow₀ hi
  refine ⟨?_,?_⟩
  · exact_mod_cast (show (0:ℝ) < (wallWidth lam:ℝ) by unfold wallWidth; linarith)
  · change lam^4*(⌈lam⁻¹^2⌉₊:ℝ)^2 ≤ 4
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg ⌈lam⁻¹^2⌉₊)
      (show (⌈lam⁻¹^2⌉₊:ℝ) ≤ 2*lam⁻¹^2 by linarith) 2
    calc
      _ ≤ lam^4*(2*lam⁻¹^2)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 4 := by field_simp; ring

theorem scaled_mean_angle_from_blocks {lam : ℝ} (hp : 0 < lam) (hs : lam ≤ 1)
    (hN : wallWidth lam ≤ N) (a : Config d N)
    (bad : Cell d N (wallWidth lam) → Prop) [DecidablePred bad]
    (hgood : ∀ j, ¬bad j → (∑ k : Shape j, dist (a (embed j k)) 0 ^ 2) <
      blockVolume j * (Real.pi/8)^2) :
    lam^4*meanSquaredAngle a ≤ (128*(d:ℝ)+2)*correctedEnergyDensity a lam +
      lam^4*Real.pi^2*exceptionalFraction bad := by
  obtain ⟨hw,hwidth⟩ := wallWidth_bounds hp hs
  have hh := mul_le_mul_of_nonneg_left (mean_angle_from_blocks hw hN a bad hgood)
    (pow_nonneg hp.le 4)
  rw [mul_add, ← mul_assoc, ← mul_div_assoc] at hh
  apply hh.trans
  apply add_le_add_right
  unfold correctedEnergyDensity
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let E := ∑ i, ∑ x, bondCost a i x
  let V := ∑ x, infDist (a x) fourWells ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun x _ =>
    add_nonneg (sq_nonneg _) (ite_nonneg (sq_nonneg _) le_rfl)))
  have hV : 0 ≤ V := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  change lam^4*(32*d*(wallWidth lam:ℝ)^2*E+2*V) ≤ (128*d+2)*(E+lam^4*V)
  have hwidth' := mul_le_mul_of_nonneg_right hwidth
    (show 0 ≤ 32*(d:ℝ)*E by positivity)
  nlinarith only [hwidth',hE, mul_nonneg (show 0 ≤ (128:ℝ)*d*lam^4 by positivity) hV]

/-- Averaging exceptional volume uses only one probability for each predetermined
block. In particular the calculation does not call for independence between blocks. -/
theorem integral_exceptionalFraction_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hw : 0 < w) (hN : w ≤ N)
    (bad : Cell d N w → Set Ω) (hm : ∀ j, MeasurableSet (bad j)) {p : ℝ}
    (hp : ∀ j, μ.real (bad j) ≤ p) :
    letI := Classical.propDecidable
    (∫ g, exceptionalFraction (fun j => g ∈ bad j) ∂μ) ≤ p := by
  classical
  let f (j : Cell d N w) := (bad j).indicator (fun _ : Ω => blockVolume j)
  have hi (j : Cell d N w) : Integrable (f j) μ := (integrable_const _).indicator (hm j)
  have hvol : 0 < (N:ℝ)^d := pow_pos (Nat.cast_pos.mpr (hw.trans_le hN)) _
  change (∫ g, (∑ j, f j g) / (N:ℝ)^d ∂μ) ≤ p
  rw [integral_div, integral_finset_sum _ (fun j _ => hi j), div_le_iff₀ hvol]
  calc
    _ ≤ ∑ j : Cell d N w, p*blockVolume j := by
      apply Finset.sum_le_sum
      intro j _
      rw [show (∫ g, f j g ∂μ) = μ.real (bad j)*blockVolume j from integral_indicator_const _ (hm j)]
      exact mul_le_mul_of_nonneg_right (hp j) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, sum_blockVolume hw hN]

end
end RFHeisenberg.Wall
