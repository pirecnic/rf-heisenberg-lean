import RFHeisenberg.ObservedMarkTail
import Mathlib.Analysis.MeanInequalitiesPow

/-! Higher-moment Markov bounds on averages of marks over the comparison tubes. -/

namespace RFHeisenberg.Collar
open Seed Chaining Block MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {d R : ℕ} {Ω : Type*}

/-- Applying a positive integral power to the marks converts an excessive average
into an excessive average on exactly the same connected set. -/
theorem excessMarks_subset_power (Z : Cell d → Ω → ℝ) (x : Cell d)
    {b : ℝ} (hb : 0 ≤ b) {q : ℕ} (hq : 0 < q) (hz : ∀ v ω, 0 ≤ Z v ω) :
    excessMarks Z x b ⊆ excessMarks (fun v ω => Z v ω ^ q) x (b ^ q) := by
  rintro ω ⟨U, hen, hconn, hex⟩
  refine ⟨U, hen, hconn, ?_⟩
  have hc : 0 < U.card := Finset.card_pos.mpr (by
    obtain ⟨v⟩ := hconn.nonempty
    exact ⟨v.val, v.property⟩)
  have hn : 0 < (U.card : ℝ) := Nat.cast_pos.mpr hc
  have hweights : ∑ _v ∈ U, (U.card : ℝ)⁻¹ = 1 := by simp [hn.ne']
  have hj := Real.pow_arith_mean_le_arith_mean_pow U (fun _ => (U.card : ℝ)⁻¹)
    (fun v => Z v ω) (fun _ _ => inv_nonneg.mpr hn.le) hweights (fun v _ => hz v ω) q
  simp only [← Finset.mul_sum] at hj
  have hstrict : b < (U.card : ℝ)⁻¹ * ∑ v ∈ U, Z v ω := by
    simpa only [div_eq_inv_mul] using (lt_div_iff₀ hn).mpr hex
  have hpow := (pow_lt_pow_left₀ hstrict hb hq.ne').trans_le hj
  apply (lt_div_iff₀ hn).mp
  simpa only [div_eq_inv_mul] using hpow

/-- In the right-hand side, the threshold is raised to the moment order
without altering the finite-range dependence radius of the random field. -/
theorem excessMarks_probability_power [MeasurableSpace Ω] (hd : 2 ≤ d)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Cell d → Ω → ℝ) (x : Cell d) (hm : ∀ v, Measurable (Z v))
    (hz : ∀ v ω, 0 ≤ Z v ω) (hi : RangeIndependent μ Z R)
    {q : ℕ} (hq : 0 < q) {p ε b : ℝ} (hp : (d : ℝ) < p) (hε : 0 < ε) (hb : 0 < b)
    (hsite : ∀ v, eLpNorm (fun ω => Z v ω ^ q) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ε) :
    μ (excessMarks Z x b) ≤
      ENNReal.ofReal (((R+1 : ℕ) : ℝ)^d * animalBoundCoeff d p * ε) / ENNReal.ofReal (b ^ q) := by
  have hip : RangeIndependent μ (fun v ω => Z v ω ^ q) R := by
    intro L hL
    exact (hi L hL).comp (fun _ (s : ℝ) => s ^ q) (fun _ => measurable_id.pow_const _)
  exact (measure_mono (excessMarks_subset_power Z x hb.le hq hz)).trans
    (excessMarks_probability hd μ _ x (fun v => (hm v).pow_const _)
      (fun v ω => pow_nonneg (hz v ω) _) hip hp hε (pow_pos hb _) hsite)

end RFHeisenberg.Collar
