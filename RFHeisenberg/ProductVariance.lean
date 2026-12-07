import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic
import RFHeisenberg.FieldLaw

/-! # Tensorization of coordinate variances

The coordinates are independent samples from a probability measure. In each
coordinate the other inputs are held fixed. The estimate uses their actual
mean-square oscillations, including the factor one half for resampling.
-/

namespace RFHeisenberg.ProductVariance
open MeasureTheory ProbabilityTheory Function
noncomputable section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

def centeredMoment (μ : Measure α) (f : α → ℝ) : ℝ :=
  (∫ a, (f a)^2 ∂μ) - (∫ a, f a ∂μ)^2

private theorem boundedLp (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f)
    (B : ℝ) (hb : ∀ x, |f x| ≤ B) : MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hb)

theorem centeredMoment_eq_variance (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ)
    (hf : Measurable f) (B : ℝ) (hb : ∀ x, |f x| ≤ B) :
    centeredMoment μ f = variance f μ := (variance_eq_sub (boundedLp μ f hf B hb)).symm

/-- Twice the variance is the squared oscillation of two independent draws. -/
theorem twice_centeredMoment_resample (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ)
    (hf : Measurable f) (B : ℝ) (hb : ∀ x, |f x| ≤ B) :
    2*centeredMoment μ f = ∫ a, ∫ b, (f a-f b)^2 ∂μ ∂μ := by
  let m := ∫ a, f a ∂μ
  let q := ∫ a, (f a)^2 ∂μ
  have h := boundedLp μ f hf B hb
  have hi := h.integrable (by norm_num)
  have hs (a) : (∫ b, (f a-f b)^2 ∂μ) = q - (2*m)*f a + (f a)^2 := by
    have he (b) : (f a-f b)^2 = (f b)^2 - (2*f a)*f b + (f a)^2 := by ring
    simp_rw [he]
    have his : Integrable (fun b => (f b)^2 - (2*f a)*f b) μ := h.integrable_sq.sub (hi.const_mul _)
    rw [integral_add his (integrable_const _), integral_sub h.integrable_sq (hi.const_mul (2*f a)),
      integral_const_mul]
    simp only [integral_const,measureReal_univ_eq_one,one_smul,q,m]
    ring
  simp_rw [hs]
  have his : Integrable (fun a => q-(2*m)*f a) μ := (integrable_const q).sub (hi.const_mul _)
  rw [integral_add his h.integrable_sq, integral_sub (integrable_const q) (hi.const_mul (2*m)),integral_const_mul]
  simp only [integral_const,measureReal_univ_eq_one,one_smul,q,m,centeredMoment]
  ring

private theorem variance_is_minimum (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ x, |f x| ≤ B) (c : ℝ) :
    centeredMoment μ f ≤ ∫ a, (f a-c)^2 ∂μ := by
  have h := boundedLp μ f hf B hb
  have hi := h.integrable (by norm_num)
  have he (a : α) : (f a-c)^2 = (f a)^2 - (2*c)*f a + c^2 := by ring
  simp_rw [he]
  have his : Integrable (fun a => f a^2 - (2*c)*f a) μ := h.integrable_sq.sub (hi.const_mul _)
  rw [integral_add his (integrable_const (c^2)),
    integral_sub h.integrable_sq (hi.const_mul (2*c)),integral_const_mul]
  simp only [integral_const,measureReal_univ_eq_one,one_smul,centeredMoment]
  nlinarith only [sq_nonneg ((∫ a, f a ∂μ)-c)]

private theorem integrate_bound (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ)
    (B : ℝ) (hb : ∀ x, |f x| ≤ B) : |∫ x, f x ∂μ| ≤ B := by
  simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := f) (Filter.Eventually.of_forall hb)

/-- Averaging independent parameters cannot increase a coordinate variance.
This is Jensen applied pointwise to the centered residual, followed by Fubini. -/
theorem variance_average_le (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (F : α × β → ℝ) (hF : Measurable F) (B : ℝ) (hB : ∀ z, |F z| ≤ B) :
    centeredMoment μ (fun a => ∫ t, F (a,t) ∂ν) ≤
      ∫ t, centeredMoment μ (fun a => F (a,t)) ∂ν := by
  let g (a : α) := ∫ t, F (a,t) ∂ν
  let m (t : β) := ∫ a, F (a,t) ∂μ
  let R (z : α × β) := F z - m z.2
  have hg : Measurable g := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable m := hF.stronglyMeasurable.integral_prod_left'.measurable
  have hr : Measurable R := hF.sub (hm.comp measurable_snd)
  have hgb (a) : |g a| ≤ B := integrate_bound ν _ B (fun _ => hB _)
  have hmb (t) : |m t| ≤ B := integrate_bound μ _ B (fun _ => hB _)
  have hrb (z) : |R z| ≤ B+B := (abs_sub _ _).trans (add_le_add (hB _) (hmb _))
  have mf (a : α) : Measurable (fun t => F (a,t)) := hF.comp (measurable_const.prodMk measurable_id)
  have ms (t : β) : Measurable (fun a => F (a,t)) := hF.comp (measurable_id.prodMk measurable_const)
  have mI : Integrable m ν := (boundedLp ν m hm B hmb).integrable (by norm_num)
  have hRI := (boundedLp (μ.prod ν) R hr _ hrb).integrable_sq
  have hpoint (a : α) : (g a - ∫ t, m t ∂ν)^2 ≤ ∫ t, (R (a,t))^2 ∂ν := by
    have hr' : Measurable (fun t => R (a,t)) := hr.comp (measurable_const.prodMk measurable_id)
    have ht := variance_nonneg (fun t => R (a,t)) ν
    rw [variance_eq_sub (boundedLp ν _ hr' _ (fun t => hrb _))] at ht
    have he : (∫ t, R (a,t) ∂ν) = g a - ∫ t, m t ∂ν := integral_sub
      ((boundedLp ν _ (mf a) B (fun _ => hB _)).integrable (by norm_num)) mI
    rw [he] at ht
    exact sub_nonneg.mp ht
  calc
    _ ≤ ∫ a, (g a - ∫ t, m t ∂ν)^2 ∂μ := variance_is_minimum μ g hg B hgb _
    _ ≤ ∫ a, ∫ t, (R (a,t))^2 ∂ν ∂μ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        hRI.integral_prod_left (Filter.Eventually.of_forall hpoint)
    _ = ∫ t, ∫ a, (R (a,t))^2 ∂μ ∂ν := integral_integral_swap hRI
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      have h := variance_eq_integral (μ := μ) (ms t).aemeasurable
      rw [variance_eq_sub (boundedLp μ _ (ms t) B (fun _ => hB _))] at h
      exact h.symm

def productLaw (μ : Measure α) (n : ℕ) : Measure (Fin n → α) := Measure.pi (fun _ => μ)

instance (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (productLaw μ n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ)))

theorem cons_integral (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ}
    (f : (Fin (n+1) → α) → ℝ) (hf : Integrable f (productLaw μ (n+1))) :
    (∫ x, f x ∂productLaw μ (n+1)) =
      ∫ z : Fin n → α, ∫ a, f (Fin.cons a z) ∂μ ∂productLaw μ n := by
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  unfold productLaw at hf ⊢
  rw [← he.integral_comp']
  change (∫ x, (f ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α) 0).symm) x
    ∂μ.prod (Measure.pi (fun _ => μ))) = _
  rw [integral_prod_symm _ ((he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf)]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private theorem measurable_cons {n : ℕ} :
    Measurable (fun p : α × (Fin n → α) => (Fin.cons p.1 p.2 : Fin (n+1) → α)) := by
  apply measurable_pi_lambda
  intro i
  exact Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i

private theorem cons_marginal_integrable (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ}
    (f : (Fin (n+1) → α) → ℝ) (hf : Integrable f (productLaw μ (n+1))) :
    Integrable (fun z => ∫ a, f (Fin.cons a z) ∂μ) (productLaw μ n) := by
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have h := (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf
  simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, productLaw,Function.comp_def] using
    h.integral_prod_right

def coordinateMoment {ι : Type*} [DecidableEq ι] (μ : Measure α) (f : (ι → α) → ℝ)
    (i : ι) (x : ι → α) : ℝ := centeredMoment μ (fun a => f (Function.update x i a))

private theorem coordinate_integrable {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : (ι → α) → ℝ) (hf : Measurable f) (B : ℝ)
    (hb : ∀ x, |f x| ≤ B) (i : ι) (ν : Measure (ι → α)) [IsFiniteMeasure ν] :
    Integrable (coordinateMoment μ f i) ν := by
  let F (z : (ι → α) × α) := f (Function.update z.1 i z.2)
  have hF : Measurable F := by
    apply hf.comp
    apply measurable_pi_lambda
    intro j
    by_cases hj : j=i
    · subst j; simpa using (measurable_snd : Measurable (Prod.snd : (ι → α) × α → α))
    · simpa [Function.update_of_ne hj] using (measurable_pi_apply j).comp (measurable_fst (β := α))
  have hmean : Measurable (fun x => ∫ a, F (x,a) ∂μ) := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hsq : Measurable (fun x => ∫ a, (F (x,a))^2 ∂μ) := (hF.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  apply Integrable.of_bound (hsq.sub (hmean.pow_const 2)).aestronglyMeasurable (B^2+B^2)
  apply Filter.Eventually.of_forall
  intro x
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply integrate_bound
    intro a
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb _) 2
  · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (integrate_bound μ _ B (fun a => hb _)) 2

/-- Efron–Stein inequality in the equivalent one-coordinate variance form. -/
theorem tensorize_fin (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) (f : (Fin n → α) → ℝ)
    (hf : Measurable f) (B : ℝ) (hb : ∀ x, |f x| ≤ B) :
    centeredMoment (productLaw μ n) f ≤
      ∑ i : Fin n, ∫ x, coordinateMoment μ f i x ∂productLaw μ n := by
  induction n with
  | zero =>
    let z : Fin 0 → α := Fin.elim0
    have h (x : Fin 0 → α) : f x = f z := congrArg f (Subsingleton.elim x z)
    simp only [centeredMoment,h,integral_const,measureReal_univ_eq_one,one_smul,
      sub_self,Finset.univ_eq_empty,Finset.sum_empty,le_refl]
  | succ n ih =>
    let ν := productLaw μ n
    let F (a : α) (z : Fin n → α) := f (Fin.cons a z)
    let g (z : Fin n → α) := ∫ a, F a z ∂μ
    have hF : Measurable (uncurry F) := hf.comp measurable_cons
    have hg : Measurable g := hF.stronglyMeasurable.integral_prod_left'.measurable
    have hgb z : |g z| ≤ B := integrate_bound μ _ B (fun _ => hb _)
    have I := boundedLp (productLaw μ (n+1)) f hf B hb
    have Ig := boundedLp ν g hg B hgb
    have h2 : Integrable (fun z => ∫ a, (F a z)^2 ∂μ) ν :=
      ((boundedLp (μ.prod ν) _ hF B (fun _ => hb _)).integrable_sq).integral_prod_right
    have hhead : (∫ x, coordinateMoment μ f 0 x ∂productLaw μ (n+1)) =
        ∫ z, centeredMoment μ (fun a => F a z) ∂ν := by
      rw [cons_integral μ _ (coordinate_integrable μ f hf B hb 0 _)]
      simp [coordinateMoment,Fin.update_cons_zero,F,ν]
    have hsplit : centeredMoment (productLaw μ (n+1)) f =
        (∫ x, coordinateMoment μ f 0 x ∂productLaw μ (n+1)) + centeredMoment ν g := by
      rw [hhead]
      unfold centeredMoment
      rw [cons_integral μ _ I.integrable_sq, cons_integral μ f (I.integrable (by norm_num)),
        integral_sub h2 Ig.integrable_sq]
      dsimp [F,g,ν]
      ring
    have htail (i : Fin n) : (∫ z, coordinateMoment μ g i z ∂ν) ≤
        ∫ x, coordinateMoment μ f i.succ x ∂productLaw μ (n+1) := by
      rw [cons_integral μ _ (coordinate_integrable μ f hf B hb i.succ _)]
      apply integral_mono (coordinate_integrable μ g hg B hgb i ν)
        (cons_marginal_integrable μ _ (coordinate_integrable μ f hf B hb i.succ _))
      intro z
      let G (p : α × α) := f (Fin.cons p.2 (Function.update z i p.1))
      have hm : Measurable G := by
        apply hf.comp
        apply measurable_pi_lambda
        intro j
        refine Fin.cases measurable_snd (fun k => ?_) j
        by_cases hk : k=i
        · subst k; simpa using (measurable_fst : Measurable (Prod.fst : α × α → α))
        · simp [Function.update_of_ne hk,measurable_const]
      simpa only [coordinateMoment,g,F,G,Fin.cons_update] using variance_average_le μ μ G hm B (fun _ => hb _)
    rw [hsplit,Fin.sum_univ_succ]
    apply add_le_add_left
    exact (ih g hg hgb).trans (Finset.sum_le_sum (fun i _ => htail i))

/-- Enumerating a finite set of sites or scalar coordinates leaves the
tensorization constant unchanged. -/
theorem tensorize_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : (ι → α) → ℝ)
    (hf : Measurable f) (B : ℝ) (hb : ∀ x, |f x| ≤ B) :
    centeredMoment (Measure.pi (fun _ : ι => μ)) f ≤
      ∑ i, ∫ x, coordinateMoment μ f i x ∂Measure.pi (fun _ : ι => μ) := by
  let e := (Fintype.equivFin ι).symm
  let M := MeasurableEquiv.piCongrLeft (fun _ : ι => α) e
  have hmap := measurePreserving_piCongrLeft (fun _ : ι => μ) e
  have he (i : Fin (Fintype.card ι)) (x) (a : α) :
      M (Function.update x i a) = Function.update (M x) (e i) a := by
    funext j
    obtain ⟨k,rfl⟩ := e.surjective j
    change (MeasurableEquiv.piCongrLeft (fun _ : ι => α) e) _ (e k) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    by_cases hk : k=i
    · subst k; simp
    · have he' : e k ≠ e i := fun h => hk (e.injective h)
      rw [Function.update_of_ne hk,Function.update_of_ne he']
      change x k = MeasurableEquiv.piCongrLeft (fun _ : ι => α) e x (e k)
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
  have h := tensorize_fin μ _ (fun x => f (M x)) (hf.comp M.measurable) B (fun x => hb _)
  unfold centeredMoment at h ⊢
  rw [← hmap.integral_comp' (fun x => (f x)^2), ← hmap.integral_comp' f,
    ← Equiv.sum_comp e (fun i => ∫ x, coordinateMoment μ f i x ∂Measure.pi (fun _ : ι => μ))]
  apply h.trans
  apply Finset.sum_le_sum
  intro i _
  rw [← hmap.integral_comp' (coordinateMoment μ f (e i))]
  apply le_of_eq
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by simp only [coordinateMoment,he]; rfl)

/-- A fixed interior tuple is an arbitrary parameter. Only the independent
coordinates in the exterior index type occur in the sum. For a geometric
ball take β to be the tuple of sites inside the ball and ι its complement. -/
theorem tensorize_exterior {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : β × (ι → α) → ℝ) (hf : Measurable f) (B : ℝ)
    (hb : ∀ z, |f z| ≤ B) (inside : β) :
    centeredMoment (Measure.pi (fun _ : ι => μ)) (fun out => f (inside,out)) ≤
      ∑ i, ∫ out, coordinateMoment μ (fun y => f (inside,y)) i out ∂Measure.pi (fun _ : ι => μ) :=
  tensorize_fintype μ _ (hf.comp (measurable_const.prodMk measurable_id)) B (fun _ => hb _)

theorem efronStein_resampling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : (ι → α) → ℝ)
    (hf : Measurable f) (B : ℝ) (hb : ∀ x, |f x| ≤ B) :
    2*centeredMoment (Measure.pi (fun _ : ι => μ)) f ≤ ∑ i, ∫ x,
      ∫ a, ∫ b, (f (Function.update x i a)-f (Function.update x i b))^2 ∂μ ∂μ
      ∂Measure.pi (fun _ : ι => μ) := by
  have h := mul_le_mul_of_nonneg_left (tensorize_fintype μ f hf B hb) (by norm_num : (0:ℝ)≤2)
  rw [Finset.mul_sum] at h
  apply h.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  apply twice_centeredMoment_resample μ _ _ B (fun _ => hb _)
  apply hf.comp
  apply measurable_pi_lambda
  intro j
  by_cases hj : j = i
  · subst j; simpa using (measurable_id : Measurable (id : α → α))
  · simp [Function.update_of_ne hj,measurable_const]

private theorem centeredMoment_congr (μ : Measure α) {f g : α → ℝ} (he : f =ᵐ[μ] g) :
    centeredMoment μ f = centeredMoment μ g := by
  unfold centeredMoment
  rw [integral_congr_ae he, integral_congr_ae (he.mono (fun x hx => congrArg (·^2) hx))]

/-- The genuine product of the physical uniform scalar laws. Continuity on
the compact support suffices, even for observables unbounded on all of ℝⁱ. -/
theorem tensorize_square_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℝ} (ht : 0 < t) (f : (ι → ℝ) → ℝ) (hf : Continuous f) :
    centeredMoment (Measure.pi (fun _ : ι => fieldCoordinateLaw t)) f ≤
      ∑ i, ∫ x, coordinateMoment (fieldCoordinateLaw t) f i x
        ∂Measure.pi (fun _ : ι => fieldCoordinateLaw t) := by
  let μ := fieldCoordinateLaw t
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_fieldCoordinateLaw ht
  let ν := Measure.pi (fun _ : ι => μ)
  let clip (a : ℝ) := max (-t) (min t a)
  let R (x : ι → ℝ) := fun i => clip (x i)
  have hR : Continuous R := by dsimp [R,clip]; fun_prop
  let K := Set.Icc (fun _ : ι => -t) (fun _ => t)
  have hclip (a : ℝ) : clip a ∈ Set.Icc (-t) t :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨B,hB⟩ := (hK.image hf.norm).bddAbove
  have hrB (x : ι → ℝ) : |f (R x)| ≤ B :=
    hB (Set.mem_image_of_mem _ (show R x ∈ K from ⟨fun i => (hclip _).1, fun i => (hclip _).2⟩))
  have hcoord : ∀ᵐ a ∂μ, a ∈ Set.Icc (-t) t :=
    ae_cond_mem (μ := (volume : Measure ℝ)) (s := Set.Icc (-t) t) measurableSet_Icc
  have hprod : ∀ᵐ x ∂ν, ∀ i : ι, x i ∈ Set.Icc (-t) t := ae_all_iff.mpr
    (fun i => (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae hcoord)
  have hfix (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-t) t) : R x = x := by
    funext i
    simp [R,clip,min_eq_right (hx i).2,max_eq_right (hx i).1]
  have H := tensorize_fintype μ (fun x => f (R x)) (hf.comp hR).measurable B hrB
  have hm := centeredMoment_congr ν (hprod.mono (fun x hx => congrArg f (hfix x hx)))
  rw [hm] at H
  apply H.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [hprod] with x hx
  apply centeredMoment_congr
  filter_upwards [hcoord] with a ha
  apply congrArg f
  apply hfix
  intro j
  by_cases hj : j=i
  · subst j; simpa using ha
  · simpa [Function.update_of_ne hj] using hx j

omit [MeasurableSpace β] in
/-- Conditional squared error around the genuine exterior product average,
for every fixed interior value. The type ι can be the complement of any
specified ball. A continuous polynomial observable may grow outside the cube. -/
theorem exterior_square_error {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℝ}
    (ht : 0<t) (f : β → (ι → ℝ) → ℝ) (hf : ∀ inside, Continuous (f inside)) (inside : β) :
    let μ := fieldCoordinateLaw t
    let ν := Measure.pi (fun _ : ι => μ)
    (∫ x, (f inside x - ∫ y, f inside y ∂ν)^2 ∂ν) ≤
      ∑ i, ∫ x, coordinateMoment μ (f inside) i x ∂ν := by
  let μ := fieldCoordinateLaw t
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_fieldCoordinateLaw ht
  let ν := Measure.pi (fun _ : ι => μ)
  let K := Set.Icc (fun _ : ι => -t) (fun _ => t)
  obtain ⟨B,hB⟩ := ((show IsCompact K from isCompact_Icc).image (hf inside).norm).bddAbove
  have hcoord : ∀ᵐ a ∂μ, a ∈ Set.Icc (-t) t :=
    ae_cond_mem (μ := (volume : Measure ℝ)) (s := Set.Icc (-t) t) measurableSet_Icc
  have hprod : ∀ᵐ x ∂ν, ∀ i : ι, x i ∈ Set.Icc (-t) t := ae_all_iff.mpr
    (fun i => (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae hcoord)
  have hi : MemLp (f inside) 2 ν := MemLp.of_bound (hf inside).aestronglyMeasurable B
    (hprod.mono (fun x hx => hB (Set.mem_image_of_mem _ (show x ∈ K from
      ⟨fun i => (hx i).1,fun i => (hx i).2⟩))))
  have he := variance_eq_integral (μ := ν) (hf inside).aemeasurable
  rw [variance_eq_sub hi] at he
  exact he.symm.le.trans (tensorize_square_coordinates ht _ (hf inside))

end
end RFHeisenberg.ProductVariance
