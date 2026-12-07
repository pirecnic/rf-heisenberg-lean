import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! The two threshold integrations for the anchored-animal estimate (G.1). -/

namespace RFHeisenberg.Chaining
open MeasureTheory Set Filter
noncomputable section

private theorem power_envelope_integral {f : ℝ → ℝ} {s v : ℝ} (hs : 1 < s) (hv : 0 < v)
    (hn : ∀ x, 0 < x → 0 ≤ f x) (h₁ : ∀ x, 0 < x → f x ≤ 1)
    (ht : ∀ x, v < x → f x ≤ v^s*x^(-s)) :
    (∫ x in Ioi (0:ℝ), f x) ≤ s/(s-1)*v := by
  let g (x : ℝ) := if x ≤ v then 1 else v^s*x^(-s)
  have hleft : Set.EqOn g (fun _ => 1) (Ioc 0 v) := fun x hx => if_pos hx.2
  have hright : Set.EqOn g (fun x => v^s*x^(-s)) (Ioi v) := fun x hx => if_neg (not_le.mpr hx)
  have hg₁ : IntegrableOn g (Ioc 0 v) := by
    apply (integrableOn_congr_fun hleft measurableSet_Ioc).mpr
    exact integrableOn_const (measure_Ioc_lt_top.ne)
  have hg₂ : IntegrableOn g (Ioi v) := by
    apply (integrableOn_congr_fun hright measurableSet_Ioi).mpr
    exact ((integrableOn_Ioi_rpow_iff hv).mpr (by linarith : -s < -1)).const_mul _
  have hun := Ioc_union_Ioi_eq_Ioi hv.le
  have hdis : Disjoint (Ioc 0 v) (Ioi v) := Set.disjoint_left.mpr (fun _ h h' => not_lt_of_ge h.2 h')
  calc
    _ ≤ ∫ x in Ioi (0:ℝ), g x := by
      refine integral_mono_of_nonneg ?_ (hun ▸ hg₁.union hg₂) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hn x hx
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        by_cases hx' : x ≤ v
        · simpa [g,hx'] using h₁ x hx
        · simpa [g,hx'] using ht x (lt_of_not_ge hx')
    _ = (∫ _x in Ioc 0 v, (1:ℝ)) + ∫ x in Ioi v, v^s*x^(-s) := by
      rw [← hun, setIntegral_union hdis measurableSet_Ioi hg₁ hg₂,
        setIntegral_congr_fun measurableSet_Ioc hleft, setIntegral_congr_fun measurableSet_Ioi hright]
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hv.le, sub_zero, smul_eq_mul, mul_one,
        integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hv]
      have hprod : v^s * v^(-s+1) = v := by rw [← Real.rpow_add hv]; ring_nf; simp
      have hne : s-1 ≠ 0 := by linarith
      rw [show -s+1 = -(s-1) by ring] at hprod ⊢
      field_simp [hne]
      nlinarith

/-- Integration of a polynomial probability tail, including zero prefactor. -/
theorem animal_density_expectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (hF : Integrable F μ) (hFn : 0 ≤ᵐ[μ] F)
    {s α : ℝ} (hs : 1 < s) (hα : 0 ≤ α)
    (ht : ∀ b : ℝ, 0 < b → μ.real {ω | b < F ω} ≤ α*b^(-s)) :
    (∫ ω, F ω ∂μ) ≤ s/(s-1)*α^(1/s) := by
  rw [hF.integral_eq_integral_meas_lt hFn]
  by_cases hz : α = 0
  · subst α
    have hs' : (1/s:ℝ) ≠ 0 := by positivity
    rw [Real.zero_rpow hs', mul_zero]
    apply le_trans (b := ∫ _b in Ioi (0:ℝ), (0:ℝ))
    · apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
        (integrable_zero _ _ _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
      simpa using ht b hb
    · simp
  · have ha := lt_of_le_of_ne hα (Ne.symm hz)
    apply power_envelope_integral hs (Real.rpow_pos_of_pos ha _)
      (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => measureReal_le_one)
    intro b hb
    have he : (α^(1/s))^s = α := by
      rw [← Real.rpow_mul hα, one_div_mul_cancel (by linarith : s ≠ 0), Real.rpow_one]
    rw [he]
    exact ht b ((Real.rpow_pos_of_pos ha _).trans hb)

/-- Integral of the one-site tail to the power `1/d`. The argument applies
to every nonnegative pointwise minorant of the moment bound. -/
theorem animal_threshold_integral {p d ε : ℝ} (hd : 0 < d) (hp : d < p) (hε : 0 < ε)
    {vTail : ℝ → ℝ} (hn : ∀ x, 0 < x → 0 ≤ vTail x)
    (hbd : ∀ x, 0 < x → vTail x ≤ min 1 ((ε/x)^p)) :
    (∫ x in Ioi (0:ℝ), (vTail x)^(1/d)) ≤ p/(p-d)*ε := by
  have hs : 1 < p/d := (one_lt_div hd).mpr hp
  convert power_envelope_integral (f := fun x => (vTail x)^(1/d)) hs hε
    (fun x hx => Real.rpow_nonneg (hn x hx) _) ?_ ?_ using 1
  · field_simp
  · intro x hx
    exact Real.rpow_le_one (hn x hx) ((hbd x hx).trans (min_le_left ..)) (by positivity)
  · intro x hx
    have hx' : 0 < x := hε.trans hx
    calc
      _ ≤ ((ε/x)^p)^(1/d) :=
        Real.rpow_le_rpow (hn x hx') ((hbd x hx').trans (min_le_right ..)) (by positivity)
      _ = _ := by
        rw [← Real.rpow_mul (by positivity : 0 ≤ ε/x), ← div_eq_mul_one_div,
          Real.div_rpow hε.le hx'.le, Real.rpow_neg hx'.le, div_eq_mul_inv]

end
end RFHeisenberg.Chaining
