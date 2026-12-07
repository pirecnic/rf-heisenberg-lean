import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic
import RFHeisenberg.FieldLaw

/-! # Bounded differences on a finite product

Reveal one independent coordinate, apply Hoeffding's lemma to its conditional
oscillation, and integrate it out. The remaining function inherits the other
coordinate oscillation bounds. The estimates use the oscillation itself as
the sub-Gaussian scale, which suffices for (F.6).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace RFHeisenberg

variable {α : Type*} [MeasurableSpace α] [Nonempty α]
    {μ : Measure α} [IsProbabilityMeasure μ]

/-- Uncentered one-variable Hoeffding bound when only oscillation is supplied. -/
private theorem exp_integral_of_oscillation (f : α → ℝ) (hf : Measurable f) (c : ℝ≥0)
    (hOsc : ∀ a b, |f a - f b| ≤ c) (s : ℝ) :
    (∫ x, Real.exp (s * f x) ∂μ) ≤ Real.exp ((c : ℝ)^2 * s^2 / 2 + s * ∫ x, f x ∂μ) := by
  let a := f (Classical.choice ‹Nonempty α›)
  have hI : ∀ᵐ x ∂μ, f x ∈ Set.Icc (a - c) (a + c) := Filter.Eventually.of_forall fun x => by
    have h := abs_le.mp (hOsc x (Classical.choice ‹Nonempty α›))
    change a - c ≤ f x ∧ f x ≤ a + c
    dsimp [a] at *
    constructor <;> linarith [h.1, h.2]
  have h := (hasSubgaussianMGF_of_mem_Icc hf.aemeasurable hI).mgf_le s
  have hn : ‖(a + c) - (a - c)‖₊ / 2 = c := by
    apply NNReal.eq
    simp [Real.norm_eq_abs, show a + c - (a - c) = c + c by ring,
      abs_of_nonneg (add_nonneg c.coe_nonneg c.coe_nonneg)]
  rw [hn] at h
  calc
    _ = mgf (fun x => (f x - ∫ y, f y ∂μ) + ∫ y, f y ∂μ) μ s := by simp [mgf]
    _ = _ := mgf_add_const _
    _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

omit [Nonempty α] in
/-- Independent head and tail coordinates, integrated in that order. -/
private theorem integral_fin_cons {n : ℕ} (f : (Fin (n+1) → α) → ℝ)
    (hf : Integrable f (Measure.pi fun _ => μ)) :
    (∫ x, f x ∂Measure.pi (fun _ => μ)) =
      ∫ z : Fin n → α, ∫ a, f (Fin.cons a z) ∂μ ∂Measure.pi (fun _ => μ) := by
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  rw [← he.integral_comp']
  change (∫ x, (f ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α) 0).symm) x
    ∂μ.prod (Measure.pi (fun _ => μ))) = _
  rw [integral_prod_symm _ ((he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf)]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

/-- The exponential moment for a bounded measurable function of `n` independent
coordinates. `osc i` bounds changes between two inputs differing only at `i`. -/
theorem exp_integral_boundedDifferences (n : ℕ) (f : (Fin n → α) → ℝ)
    (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B)
    (osc : Fin n → ℝ≥0)
    (hOsc : ∀ i (x y : Fin n → α), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ osc i)
    (s : ℝ) :
    (∫ x, Real.exp (s * f x) ∂Measure.pi (fun _ => μ)) ≤
      Real.exp ((∑ i, (osc i : ℝ)^2) * s^2 / 2 + s * ∫ x, f x ∂Measure.pi (fun _ => μ)) := by
  induction n generalizing B with
  | zero =>
    let z : Fin 0 → α := Fin.elim0
    have hfz : ∀ x, f x = f z := fun x => congrArg f (Subsingleton.elim x z)
    simp only [hfz, Finset.univ_eq_empty, Finset.sum_empty, zero_mul, zero_div, zero_add,
      integral_const, measureReal_univ_eq_one, one_smul, le_refl]
  | succ n ih =>
    let g (z : Fin n → α) := ∫ a, f (Fin.cons a z) ∂μ
    have hcons : Measurable (fun p : α × (Fin n → α) => (Fin.cons p.1 p.2 : Fin (n+1) → α)) := by
      apply measurable_pi_lambda
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact measurable_fst
      · exact (measurable_pi_apply j).comp measurable_snd
    have hslice (z : Fin n → α) : Measurable (fun a => f (Fin.cons a z)) :=
      (hf.comp hcons).comp (measurable_id.prodMk measurable_const)
    have hsliceI (z : Fin n → α) : Integrable (fun a => f (Fin.cons a z)) μ :=
      .of_bound (hslice z).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun a => (hB _ : |f (Fin.cons a z)| ≤ B))
    have hg : Measurable g := (hf.comp hcons).stronglyMeasurable.integral_prod_left'.measurable
    have hgB (z) : |g z| ≤ B := by
      simpa [g, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
        (μ := μ) (f := fun a => f (Fin.cons a z)) (Filter.Eventually.of_forall fun a => hB _)
    have hgos (i : Fin n) (x y : Fin n → α) (hxy : ∀ j, j ≠ i → x j = y j) :
        |g x - g y| ≤ osc i.succ := by
      dsimp [g]
      rw [← integral_sub (hsliceI x) (hsliceI y)]
      have h (a : α) := hOsc i.succ (Fin.cons a x) (Fin.cons a y) (fun j =>
        Fin.cases (fun _ => rfl) (fun k hki => by
          exact hxy k (fun e => hki (congrArg Fin.succ e))) j)
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
        (μ := μ) (f := fun a => f (Fin.cons a x) - f (Fin.cons a y))
        (Filter.Eventually.of_forall h)
    have hhead (z : Fin n → α) (a b : α) : |f (Fin.cons a z) - f (Fin.cons b z)| ≤ osc 0 :=
      hOsc 0 _ _ (fun i => Fin.cases (fun h => (h rfl).elim) (fun j _ => rfl) i)
    have hiF : Integrable f (Measure.pi (fun _ => μ)) := .of_bound hf.aestronglyMeasurable B
      (Filter.Eventually.of_forall hB)
    have hfExp : Integrable (fun x => Real.exp (s * f x)) (Measure.pi (fun _ => μ)) :=
      integrable_exp_mul_of_mem_Icc hf.aemeasurable
        (Filter.Eventually.of_forall fun x => abs_le.mp (hB x))
    have hgExp : Integrable (fun x => Real.exp (s * g x)) (Measure.pi (fun _ => μ)) :=
      integrable_exp_mul_of_mem_Icc hg.aemeasurable
        (Filter.Eventually.of_forall fun x => abs_le.mp (hgB x))
    let D : ℝ := (osc 0 : ℝ)^2 * s^2 / 2
    have hmain := ih g hg B hgB (fun i => osc i.succ) hgos
    calc
      (∫ x, Real.exp (s * f x) ∂Measure.pi (fun _ => μ)) =
          ∫ z : Fin n → α, ∫ a, Real.exp (s * f (Fin.cons a z)) ∂μ
            ∂Measure.pi (fun _ => μ) :=
        integral_fin_cons (μ := μ) (fun x => Real.exp (s * f x)) hfExp
      _ ≤ ∫ z : Fin n → α, Real.exp D * Real.exp (s * g z) ∂Measure.pi (fun _ => μ) := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => (Real.exp_pos _).le
        · exact hgExp.const_mul _
        · apply Filter.Eventually.of_forall
          intro z
          simpa only [Real.exp_add] using exp_integral_of_oscillation (μ := μ)
            (fun a => f (Fin.cons a z)) (hslice z) (osc 0) (hhead z) s
      _ = _ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hmain (Real.exp_pos D).le
      _ = Real.exp ((∑ i, (osc i : ℝ)^2) * s^2 / 2 +
          s * ∫ x, f x ∂Measure.pi (fun _ => μ)) := by
        rw [← Real.exp_add, Fin.sum_univ_succ, integral_fin_cons f hiF]
        dsimp [D, g]
        ring_nf

/-- Finite-site version, independent of the site's particular enumeration. -/
theorem exp_integral_boundedDifferences_fintype {ι : Type*} [Fintype ι]
    (f : (ι → α) → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B)
    (osc : ι → ℝ≥0)
    (hOsc : ∀ i (x y : ι → α), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ osc i)
    (s : ℝ) :
    (∫ x, Real.exp (s * f x) ∂Measure.pi (fun _ => μ)) ≤
      Real.exp ((∑ i, (osc i : ℝ)^2) * s^2 / 2 + s * ∫ x, f x ∂Measure.pi (fun _ => μ)) := by
  let e := (Fintype.equivFin ι).symm
  let M := MeasurableEquiv.piCongrLeft (fun _ : ι => α) e
  have hmap := measurePreserving_piCongrLeft (fun _ : ι => μ) e
  have hm (i : Fin (Fintype.card ι)) (x y : Fin (Fintype.card ι) → α)
      (hxy : ∀ j, j ≠ i → x j = y j) :
      |f (M x) - f (M y)| ≤ osc (e i) := by
    apply hOsc
    intro j hj
    obtain ⟨k, rfl⟩ := e.surjective j
    change MeasurableEquiv.piCongrLeft (fun _ : ι => α) e x (e k) =
      MeasurableEquiv.piCongrLeft (fun _ : ι => α) e y (e k)
    rw [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    exact hxy k (fun h => hj (congrArg e h))
  have h := exp_integral_boundedDifferences (μ := μ) (Fintype.card ι)
    (fun x => f (M x)) (hf.comp M.measurable) B (fun x => hB _) (fun i => osc (e i)) hm s
  rw [← hmap.integral_comp' (fun x => Real.exp (s * f x)),
      ← hmap.integral_comp' f, ← e.sum_comp (fun i => (osc i : ℝ)^2)]
  exact h

/-- Fixed-exterior form of (F.6), for any continuous energy observable with
known site oscillations on the physical square. The extension is obtained
by clipping both coordinates; this leaves a sampled field unchanged a.s. -/
theorem exp_integral_squareField_of_siteOsc {ι : Type*} [Fintype ι]
    {t : ℝ} (ht : 0 < t) (f : (ι → Fin 2 → ℝ) → ℝ) (hf : Continuous f)
    (osc : ι → ℝ≥0)
    (hOsc : ∀ i (x y : ι → Fin 2 → ℝ),
      (∀ j a, x j a ∈ Set.Icc (-t) t) → (∀ j a, y j a ∈ Set.Icc (-t) t) →
      (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ osc i)
    (s : ℝ) :
    (∫ x, Real.exp (s * f x) ∂squareFieldLaw ι t) ≤
      Real.exp ((∑ i, (osc i : ℝ)^2) * s^2 / 2 + s * ∫ x, f x ∂squareFieldLaw ι t) := by
  letI := isProbabilityMeasure_fieldSiteLaw ht
  let R (x : ι → Fin 2 → ℝ) (i : ι) (k : Fin 2) := max (-t) (min t (x i k))
  have hR : Continuous R := by dsimp [R]; fun_prop
  have hsup (x) (i : ι) (k : Fin 2) : R x i k ∈ Set.Icc (-t) t :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let K := Set.Icc (fun (_ : ι) (_ : Fin 2) => -t) (fun _ _ => t)
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨B, hB⟩ := (hK.image hf.norm).bddAbove
  have hrB (x) : |f (R x)| ≤ B :=
    hB (Set.mem_image_of_mem _ (show R x ∈ K from
      ⟨fun i k => (hsup x i k).1, fun i k => (hsup x i k).2⟩))
  have hrOsc (i : ι) (x y : ι → Fin 2 → ℝ) (hxy : ∀ j, j ≠ i → x j = y j) :
      |f (R x) - f (R y)| ≤ osc i := by
    apply hOsc i _ _ (hsup x) (hsup y)
    intro j hj
    ext k
    simp only [R, hxy j hj]
  have h := exp_integral_boundedDifferences_fintype (μ := fieldSiteLaw t)
    (fun x => f (R x)) (hf.comp hR).measurable B hrB osc hrOsc s
  have ha : ∀ᵐ x ∂squareFieldLaw ι t, R x = x := by
    filter_upwards [ae_field_in_square ι ht] with x hx
    funext i k
    exact show max (-t) (min t (x i k)) = x i k by
      rw [min_eq_right (hx i k).2, max_eq_right (hx i k).1]
  have h₁ := integral_congr_ae (ha.mono fun x hx => congrArg (fun z => Real.exp (s * f z)) hx)
  have h₂ := integral_congr_ae (ha.mono fun x hx => congrArg f hx)
  exact h₁ ▸ h₂ ▸ h

end RFHeisenberg
