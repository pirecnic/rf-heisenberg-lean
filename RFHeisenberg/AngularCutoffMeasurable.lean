import RFHeisenberg.PhysicalBlockBaseline
import RFHeisenberg.HarmonicMomentTransfer

/-! The samplewise angular cutoff is measurable even at samples where the
two suprema attain the threshold. All tests use the original weak inequality. -/
namespace RFHeisenberg
open Real Function MeasureTheory Set Filter
noncomputable section
variable {d N : ℕ}

private theorem passes_iff_rational (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (δ : ℝ) :
    angularCutoffPasses f δ ↔ ∀ s z : ℚ, |f s|+|deriv f z|≤δ := by
  constructor
  · rintro ⟨a,b,ha,hb,H⟩ s z
    exact (add_le_add (ha _) (hb _)).trans H
  · intro hr
    have all (s z : ℝ) : |f s|+|deriv f z|≤δ := by
      have h₁ (v : ℚ) : |f s|+|deriv f v|≤δ := by
        have hc := isClosed_le ((hf.continuous.abs).add (continuous_const (y:=|deriv f (v:ℝ)|))) (continuous_const (y:=δ))
        apply hc.closure_subset_iff.mpr _ (Rat.denseRange_cast s)
        rintro _ ⟨q,rfl⟩
        exact hr q v
      have hc := isClosed_le ((continuous_const (y:=|f s|)).add ((hf.continuous_deriv (by norm_num)).abs)) (continuous_const (y:=δ))
      apply hc.closure_subset_iff.mpr _ (Rat.denseRange_cast z)
      rintro _ ⟨v,rfl⟩
      exact h₁ v
    let a := ⨆ s : ℝ, |f s|
    have hb : BddAbove (Set.range (fun s : ℝ => |f s|)) :=
      ⟨δ-|deriv f 0|,Set.forall_mem_range.mpr fun s => (le_sub_iff_add_le).mpr (all s 0)⟩
    refine ⟨a,δ-a,fun s => le_ciSup hb s,?_,by ring_nf;exact le_rfl⟩
    intro z
    have hz : a≤δ-|deriv f z| := ciSup_le fun s => (le_sub_iff_add_le).mpr (all s z)
    linarith only [hz]

private theorem local_at_measurable (hd : 0<d) (μ t : ℝ) (r : ℕ) (x : Site d N) (s : ℝ) :
    Measurable (fun g => localAngleCorrection μ t r x g s) :=
  (readBall_mean_continuous x r _ (rawAngleCorrection_field_continuous hd μ t s x)).measurable

private theorem deriv_at_measurable (hd : 0<d) (μ t : ℝ) (r : ℕ) (x : Site d N) (s : ℝ) :
    Measurable (fun g => deriv (localAngleCorrection μ t r x g) s) := by
  obtain ⟨e,_,_,he⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  let f := fun g => localAngleCorrection μ t r x g
  let Q (n : ℕ) (g : Field d N) := (e n)⁻¹*(f g (s+e n)-f g s)
  have hQ n : Measurable (Q n) := measurable_const.mul
    ((local_at_measurable hd μ t r x (s+e n)).sub (local_at_measurable hd μ t r x s))
  apply measurable_of_tendsto_metrizable hQ
  apply tendsto_pi_nhds.mpr
  intro g
  have hd' := (((localAngleCorrection_C1 hd μ t r x g).differentiable (by norm_num) s).hasDerivAt).tendsto_slope_zero_right
  exact hd'.comp he

theorem angularCutoffPasses_measurableSet (hd : 0<d) (μ t δ : ℝ) (r : ℕ) (x : Site d N) :
    MeasurableSet {g | angularCutoffPasses (localAngleCorrection μ t r x g) δ} := by
  have H : {g | angularCutoffPasses (localAngleCorrection μ t r x g) δ} =
      ⋂ s : ℚ, ⋂ z : ℚ, {g | |localAngleCorrection μ t r x g s|+|deriv (localAngleCorrection μ t r x g) z|≤δ} := by
    ext g
    simpa using passes_iff_rational _ (localAngleCorrection_C1 hd μ t r x g) δ
  rw [H]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun z =>
    measurableSet_le (((local_at_measurable hd μ t r x s).abs).add (deriv_at_measurable hd μ t r x z).abs) measurable_const

private theorem joint_section {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ → ℝ)
    (hc : ∀ g, Continuous (f g)) (hm : ∀ s, Measurable (fun g => f g s)) :
    Measurable (fun p : Ω × ℝ => f p.1 p.2) := by
  let u : ℝ → Ω → ℝ := fun s g => f g s
  have H : Measurable (Function.uncurry u) := measurable_uncurry_of_continuous_of_measurable hc hm
  exact H.comp (measurable_swap : Measurable (Prod.swap : Ω × ℝ → ℝ × Ω))

/-- Joint measurability of the actual accepted angular map and its angular
derivative, with a single measurable cutoff event in field space. -/
theorem acceptedLocalCorrection_measurable (hd : 0<d) (μ t δ : ℝ) (r : ℕ) (x : Site d N) :
    Measurable (fun p : Field d N × ℝ => acceptedLocalCorrection μ t δ r x p.1 p.2) ∧
    Measurable (fun p : Field d N × ℝ => deriv (acceptedLocalCorrection μ t δ r x p.1) p.2) := by
  classical
  have hs := angularCutoffPasses_measurableSet hd μ t δ r x
  have hv (s : ℝ) : Measurable (fun g => acceptedLocalCorrection μ t δ r x g s) := by
    have he g : acceptedLocalCorrection μ t δ r x g s =
        if angularCutoffPasses (localAngleCorrection μ t r x g) δ then localAngleCorrection μ t r x g s else 0 := by
      unfold acceptedLocalCorrection;split_ifs <;> rfl
    simp only [he]
    exact Measurable.ite hs (local_at_measurable hd μ t r x s) measurable_const
  have hD (s : ℝ) : Measurable (fun g => deriv (acceptedLocalCorrection μ t δ r x g) s) := by
    have he g : deriv (acceptedLocalCorrection μ t δ r x g) s =
        if angularCutoffPasses (localAngleCorrection μ t r x g) δ then deriv (localAngleCorrection μ t r x g) s else 0 := by
      unfold acceptedLocalCorrection;split_ifs <;> simp
    simp only [he]
    exact Measurable.ite hs (deriv_at_measurable hd μ t r x s) measurable_const
  constructor
  · exact joint_section (fun g => acceptedLocalCorrection μ t δ r x g)
      (fun g => (acceptedLocalCorrection_C1 hd μ t δ r x g).continuous) hv
  · exact joint_section (fun g => deriv (acceptedLocalCorrection μ t δ r x g))
      (fun g => (acceptedLocalCorrection_C1 hd μ t δ r x g).continuous_deriv (by norm_num)) hD

end
end RFHeisenberg
