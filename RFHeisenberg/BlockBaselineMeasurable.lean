import RFHeisenberg.AngularCutoffMeasurable

/-! Borel measurability of the genuine four-axis-centered block constant,
including the discontinuous angular cutoff and all endpoint primitives. -/
namespace RFHeisenberg
open Real Set MeasureTheory KilledWalk
noncomputable section
variable {d N : ℕ}

private theorem interval_parameter {Ω : Type*} [MeasurableSpace Ω] (f : Ω × ℝ → ℝ) (hf : Measurable f)
    (a b : Ω → ℝ) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun g => ∫ s in a g..b g, f (g,s)) := by
  have H (u v : Ω → ℝ) (hu : Measurable u) (hv : Measurable v) :
      Measurable (fun g => ∫ s in Ioc (u g) (v g), f (g,s)) := by
    let S := {p : Ω × ℝ | u p.1<p.2 ∧ p.2≤v p.1}
    have hS : MeasurableSet S := (measurableSet_lt (hu.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hv.comp measurable_fst))
    have hm := (hf.indicator hS).stronglyMeasurable.integral_prod_right' (ν:=volume)
    have H (g : Ω) : (∫ s, S.indicator f (g,s)) = ∫ s in Ioc (u g) (v g), f (g,s) := by
      rw [←integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun s => by by_cases h : u g<s ∧ s≤v g <;> simp [S,Set.indicator,h,Set.mem_Ioc])
    rw [←funext H]
    exact hm.measurable
  exact (H a b ha hb).sub (H b a hb ha)

private theorem mean_parameter {Ω : Type*} [MeasurableSpace Ω] (f : Ω × ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun g => endpointMean (fun s => f (g,s))) :=
  (interval_parameter f hf _ _ measurable_const measurable_const).div_const _

private theorem left_parameter {Ω : Type*} [MeasurableSpace Ω] (T S D : Ω → ℝ → ℝ)
    (ht : Measurable (fun p : Ω × ℝ => T p.1 p.2)) (hs : Measurable (fun p : Ω × ℝ => S p.1 p.2))
    (hd : Measurable (fun p : Ω × ℝ => D p.1 p.2)) :
    Measurable (fun p : Ω × ℝ => leftEndpointPrimitive (T p.1) (S p.1) (D p.1) p.2) := by
  let f (p : Ω × ℝ) := endpointSlope (T p.1) (S p.1) (D p.1) p.2
  have hf : Measurable f := hd.mul (continuous_sin.measurable.comp (ht.sub hs))
  let F (p : Ω × ℝ) := f p-endpointMean (fun s => f (p.1,s))
  have hF : Measurable F := hf.sub ((mean_parameter f hf).comp measurable_fst)
  let I (p : Ω × ℝ) := ∫ z in 0..p.2, F (p.1,z)
  have hI : Measurable I := interval_parameter (fun p : (Ω×ℝ)×ℝ => F (p.1.1,p.2))
    (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) _ _ measurable_const measurable_snd
  exact hI.sub ((mean_parameter I hI).comp measurable_fst)

/-- Borel measurability for any selected sites and bonds. This is the actual
block baseline occurring in the surgery comparison, without changing it on
a null set depending on the labels. -/
theorem physicalBlockBaseline_measurable (hd : 0<d) (P : Finset (Site d N)) (E : Finset (PinnedEdgeSlot d N))
    (μ t δ : ℝ) (r : ℕ) :
    Measurable (fun g : Field d N => physicalBlockBaseline P E g t
      (fun x => acceptedLocalCorrection μ t δ r x g)) := by
  let v (g : Field d N) (x : Site d N) := acceptedLocalCorrection μ t δ r x g
  have hL x : Measurable (fun p : Field d N × ℝ => siteLift (v p.1) x p.2) :=
    measurable_snd.add (acceptedLocalCorrection_measurable hd μ t δ r x).1
  have hR (e : PinnedEdgeSlot d N) : Measurable (fun p : Field d N × ℝ => otherLift (v p.1) e p.2) := by
    cases h : edgeNext e with
    | none => simpa [otherLift,h] using (measurable_snd : Measurable (fun p : Field d N × ℝ => p.2))
    | some y => simpa [otherLift,h,v] using measurable_snd.add (acceptedLocalCorrection_measurable hd μ t δ r y).1
  have hb e : Measurable (fun p : Field d N × ℝ => transformedBond (siteLift (v p.1) e.1) (otherLift (v p.1) e) p.2 p.2) :=
    measurable_const.sub (continuous_cos.measurable.comp ((hL _).sub (hR e)))
  have hmean (e : PinnedEdgeSlot d N) : Measurable (fun g => endpointBondMean (siteLift (v g) e.1) (otherLift (v g) e)) :=
    mean_parameter _ (hb e)
  have hend (e : PinnedEdgeSlot d N) (x : Site d N) : Measurable (fun p : Field d N × ℝ => endpointOnSite (v p.1) e x p.2) := by
    let T g := siteLift (v g) e.1
    let S g := otherLift (v g) e
    let D (g : Field d N) (s : ℝ) := 1+deriv (v g e.1) s
    have hl := left_parameter T S D (hL _) (hR e) (measurable_const.add (acceptedLocalCorrection_measurable hd μ t δ r e.1).2)
    have hr : Measurable (fun p : Field d N × ℝ => rightEndpointPrimitive (T p.1) (S p.1) (D p.1) p.2) :=
      ((hb e).sub ((hmean e).comp measurable_fst)).sub hl
    change Measurable (fun p : Field d N × ℝ =>
      (if e.1=x ∧ ActivePinnedSlot e then leftEndpointPrimitive (T p.1) (S p.1) (D p.1) p.2 else 0)+
      (if edgeNext e=some x then rightEndpointPrimitive (T p.1) (S p.1) (D p.1) p.2 else 0))
    by_cases h₁ : e.1=x ∧ ActivePinnedSlot e <;> by_cases h₂ : edgeNext e=some x <;>
      simp only [h₁,h₂,if_true,if_false,zero_add,add_zero] <;> first | exact hl.add hr | exact hl | exact hr | exact measurable_const
  have hraw (x : Site d N) : Measurable (fun p : Field d N × ℝ => sitePotentialRaw p.1 t (v p.1) x p.2) := by
    have hcoord i : Measurable (fun p : Field d N × ℝ => p.1 x i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply x).comp measurable_fst)
    exact (measurable_const.mul (((hcoord 0).mul (continuous_cos.measurable.comp (hL x))).add
      ((hcoord 1).mul (continuous_sin.measurable.comp (hL x))))).add
      (Finset.measurable_sum _ (fun e _ => hend e x))
  have hsite (x : Site d N) : Measurable (fun g : Field d N => siteAxisBaseline g t (v g) x) :=
    (Finset.measurable_sum Finset.univ (fun i _ => (hraw x).comp (measurable_id.prodMk
      (measurable_const (a:=((i:Fin 4).val:ℝ)*(π/2)))))).div_const _
  exact (Finset.measurable_sum P (fun x _ => hsite x)).add (Finset.measurable_sum E (fun e _ => hmean e))

end
end RFHeisenberg
