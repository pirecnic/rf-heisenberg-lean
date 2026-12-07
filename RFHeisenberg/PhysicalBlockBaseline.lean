import RFHeisenberg.LocalPotentialControl
import RFHeisenberg.FiniteIncidenceGreen

/-! The angular mean of the block energy before the fluctuation estimate CB.2.
Only live bonds contribute, including each pin separately. -/
namespace RFHeisenberg
noncomputable section
open Real MeasureTheory Function KilledWalk
variable {d N : ℕ}

private theorem circle_mean_sum {ι : Type*} (P : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    endpointMean (fun s => ∑ i ∈ P, f i s) = ∑ i ∈ P, endpointMean (f i) := by
  unfold endpointMean
  rw [intervalIntegral.integral_finset_sum (fun i _ => (hf i).intervalIntegrable _ _),Finset.sum_div]

private theorem circle_mean_add (f h : ℝ → ℝ) (hf : Continuous f) (hh : Continuous h) :
    endpointMean (fun s => f s+h s) = endpointMean f+endpointMean h := by
  simp only [endpointMean,intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hh.intervalIntegrable _ _),add_div]

private theorem circle_mean_sub_const (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ) :
    endpointMean (fun s => f s-c) = endpointMean f-c := by
  have hp : 0<endpointPeriod := by unfold endpointPeriod;positivity
  simp only [endpointMean,intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,sub_div]
  field_simp

private theorem endpoint_angular_mean (v : Site d N → ℝ → ℝ)
    (hc : ∀ x, ContDiff ℝ 1 (v x)) (hp : ∀ x, Periodic (v x) endpointPeriod)
    (e : PinnedEdgeSlot d N) (x : Site d N) :
    Continuous (endpointOnSite v e x) ∧ endpointMean (endpointOnSite v e x)=0 := by
  let T := siteLift v e.1
  let S := otherLift v e
  let D := fun s => 1+deriv (v e.1) s
  let E := fun s => 1+(edgeNext e).elim 0 (fun y => deriv (v y) s)
  have ht s : HasDerivAt T (D s) s := (hasDerivAt_id s).add (((hc _).differentiable (by norm_num) _).hasDerivAt)
  have hs s : HasDerivAt S (E s) s := by
    change HasDerivAt (fun s => s+(edgeNext e).elim 0 (fun y => v y s)) _ s
    cases h : edgeNext e with
    | none => simpa [E,h] using hasDerivAt_id s
    | some y => simpa [E,h] using (hasDerivAt_id s).add (((hc y).differentiable (by norm_num) s).hasDerivAt)
  have H := endpoint_primitives_spec T S D E ht hs (continuous_const.add ((hc _).continuous_deriv (by norm_num)))
    (fun s => by dsimp [T,siteLift];rw [hp _ s];ring)
    (fun s => by cases h : edgeNext e <;> simp [S,otherLift,h,fun y => hp y s] <;> ring)
  have hl : Continuous (leftEndpointPrimitive T S D) :=
    continuous_iff_continuousAt.mpr (fun s => (H.2.2.2.2.1 s).continuousAt)
  have hr : Continuous (rightEndpointPrimitive T S D) :=
    continuous_iff_continuousAt.mpr (fun s => (H.2.2.2.2.2.1 s).continuousAt)
  have hret : endpointOnSite v e x = fun s =>
      (if e.1=x ∧ ActivePinnedSlot e then leftEndpointPrimitive T S D s else 0)+
      (if edgeNext e=some x then rightEndpointPrimitive T S D s else 0) := rfl
  rw [hret]
  by_cases h₁ : e.1=x ∧ ActivePinnedSlot e <;> by_cases h₂ : edgeNext e=some x
  all_goals simp only [h₁,h₂,if_true,if_false,zero_add,add_zero]
  · exact ⟨hl.add hr,(circle_mean_add _ _ hl hr).trans (by rw [H.2.2.1,H.2.2.2.1,add_zero])⟩
  · exact ⟨hl,H.2.2.1⟩
  · exact ⟨hr,H.2.2.2.1⟩
  · exact ⟨continuous_const,by simp [endpointMean]⟩

def siteAxisBaseline (g : Field d N) (t : ℝ) (v : Site d N → ℝ → ℝ) (x : Site d N) :=
  (∑ i : Fin 4, sitePotentialRaw g t v x (i.val*(π/2)))/4

/-- Constant assigned to a prescribed set of inner sites and its assigned
physical bonds. The diagonal at a pinned bond uses the identity lift. -/
def physicalBlockBaseline (P : Finset (Site d N)) (edges : Finset (PinnedEdgeSlot d N))
    (g : Field d N) (t : ℝ) (v : Site d N → ℝ → ℝ) :=
  (∑ x ∈ P, siteAxisBaseline g t v x)+∑ e ∈ edges, endpointBondMean (siteLift v e.1) (otherLift v e)

/-- Exact removal of the endpoint primitives in the angularly averaged
baseline. This applies to every prescribed assignment of live bonds. -/
theorem physicalBlockBaseline_eq (P : Finset (Site d N)) (edges : Finset (PinnedEdgeSlot d N))
    (g : Field d N) (t : ℝ) (v : Site d N → ℝ → ℝ)
    (hc : ∀ x, ContDiff ℝ 1 (v x)) (hp : ∀ x, Periodic (v x) endpointPeriod) :
    physicalBlockBaseline P edges g t v =
      endpointMean (fun s =>
        (∑ e ∈ edges, transformedBond (siteLift v e.1) (otherLift v e) s s)+
        ∑ x ∈ P, -t*longitudinal g (siteLift v x s) x) -
      ∑ x ∈ P, endpointMean (sitePotential g t v x) := by
  classical
  let f (x : Site d N) (s : ℝ) := -t*longitudinal g (siteLift v x s) x
  let b (e : PinnedEdgeSlot d N) (s : ℝ) := transformedBond (siteLift v e.1) (otherLift v e) s s
  have hl (x) : Continuous (siteLift v x) := continuous_id.add (hc x).continuous
  have ho (e : PinnedEdgeSlot d N) : Continuous (otherLift v e) := by
    change Continuous (fun s : ℝ => s+(edgeNext e).elim 0 (fun y => v y s))
    cases he : edgeNext e with
    | none => simpa using (continuous_id : Continuous (fun s : ℝ => s))
    | some y => exact continuous_id.add (hc y).continuous
  have hfc x : Continuous (f x) := continuous_const.mul ((continuous_const.mul (continuous_cos.comp (hl x))).add
    (continuous_const.mul (continuous_sin.comp (hl x))))
  have hbc e : Continuous (b e) := continuous_const.sub (continuous_cos.comp ((hl _).sub (ho e)))
  have he (x : Site d N) : endpointMean (sitePotential g t v x)=endpointMean (f x)-siteAxisBaseline g t v x := by
    let e (j : PinnedEdgeSlot d N) := endpointOnSite v j x
    have hEc j : Continuous (e j) := (endpoint_angular_mean v hc hp j x).1
    have hE j : endpointMean (e j)=0 := (endpoint_angular_mean v hc hp j x).2
    have hs := continuous_finset_sum Finset.univ fun j _ => hEc j
    change endpointMean (fun s => (f x s+∑ j, e j s)-siteAxisBaseline g t v x)=_
    rw [circle_mean_sub_const _ ((hfc x).add hs),circle_mean_add _ _ (hfc x) hs,
        circle_mean_sum _ e hEc]
    simp [hE]
  change _ = endpointMean (fun s => (∑ e ∈ edges, b e s)+∑ x ∈ P, f x s)-_
  rw [circle_mean_add _ _ (continuous_finset_sum edges fun e _ => hbc e) (continuous_finset_sum P fun x _ => hfc x),
    circle_mean_sum edges b hbc,circle_mean_sum P f hfc]
  simp only [physicalBlockBaseline,he,Finset.sum_sub_distrib,endpointBondMean,b]
  ring

end
end RFHeisenberg
