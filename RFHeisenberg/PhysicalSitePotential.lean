import RFHeisenberg.EndpointPrimitives
import RFHeisenberg.TorqueStability

/-! The actual site potential consists of the field term and one endpoint
primitive for each incident live bond. An exterior endpoint has identity
lift and angle zero in the physical trial. Dummy lower slots contribute zero. -/
namespace RFHeisenberg
open Real MeasureTheory Function
noncomputable section
variable {d N : ℕ}

private def edgeLive (e : PinnedEdgeSlot d N) : Prop := e.2.2=true ∨ (e.1 e.2.1).val=0
private instance (e : PinnedEdgeSlot d N) : Decidable (edgeLive e) := by unfold edgeLive;infer_instance

def edgeNext (e : PinnedEdgeSlot d N) := if e.2.2 then nextSite e.1 e.2.1 else none

def siteLift (v : Site d N → ℝ → ℝ) (x : Site d N) (s : ℝ) := s+v x s
def otherLift (v : Site d N → ℝ → ℝ) (e : PinnedEdgeSlot d N) (s : ℝ) := s+(edgeNext e).elim 0 (fun x => v x s)

def endpointOnSite (v : Site d N → ℝ → ℝ) (e : PinnedEdgeSlot d N) (x : Site d N) (s : ℝ) :=
  let T := siteLift v e.1
  let S := otherLift v e
  let T' := fun a => 1+deriv (v e.1) a
  (if e.1=x ∧ edgeLive e then leftEndpointPrimitive T S T' s else 0) +
  (if edgeNext e=some x then rightEndpointPrimitive T S T' s else 0)

def siteBondFlux (v : Site d N → ℝ → ℝ) (e : PinnedEdgeSlot d N) :=
  endpointMean (fun s => (1+deriv (v e.1) s)*sin (pinnedGradient (fun x => v x s) e))

def sitePotentialRaw (g : Field d N) (t : ℝ) (v : Site d N → ℝ → ℝ) (x : Site d N) (s : ℝ) :=
  -t*longitudinal g (siteLift v x s) x + ∑ e, endpointOnSite v e x s

def sitePotential (g : Field d N) (t : ℝ) (v : Site d N → ℝ → ℝ) (x : Site d N) (s : ℝ) :=
  sitePotentialRaw g t v x s - (∑ i : Fin 4, sitePotentialRaw g t v x (i.val*(π/2)))/4

def siteForce (g : Field d N) (t : ℝ) (v : Site d N → ℝ → ℝ) (x : Site d N) (s : ℝ) :=
  (1+deriv (v x) s)*masslessAngularStationarity g t s (fun y => v y s) x

private theorem difference_lifts (v : Site d N → ℝ → ℝ) (e : PinnedEdgeSlot d N) (he : edgeLive e) (s : ℝ) :
    siteLift v e.1 s-otherLift v e s=pinnedGradient (fun x => v x s) e := by
  rcases e with ⟨y,i,b⟩
  cases b <;> simp_all [siteLift,otherLift,pinnedGradient,edgeNext,edgeLive]

private theorem derivative_endpoint (v : Site d N → ℝ → ℝ)
    (hc : ∀ x, ContDiff ℝ 1 (v x)) (hp : ∀ x, Periodic (v x) endpointPeriod)
    (e : PinnedEdgeSlot d N) (x : Site d N) (s : ℝ) :
    Periodic (endpointOnSite v e x) endpointPeriod ∧ HasDerivAt (endpointOnSite v e x)
      (pinnedIncidence d N e x*((1+deriv (v x) s)*sin (pinnedGradient (fun y => v y s) e)-siteBondFlux v e)) s := by
  let z := e.1
  let T := siteLift v z
  let S := otherLift v e
  let T' := fun a => 1+deriv (v z) a
  let S' := fun a => 1+(edgeNext e).elim 0 (fun y => deriv (v y) a)
  have ht a : HasDerivAt T (T' a) a := (hasDerivAt_id a).add (((hc z).differentiable (by norm_num) a).hasDerivAt)
  have hs a : HasDerivAt S (S' a) a := by
    change HasDerivAt (fun z => z+(edgeNext e).elim 0 (fun y => v y z)) _ a
    cases h : edgeNext e with
    | none => simpa [S,S',otherLift,h] using hasDerivAt_id a
    | some y => simpa [S,S',otherLift,h] using (hasDerivAt_id a).add (((hc y).differentiable (by norm_num) a).hasDerivAt)
  have hlt a : T (a+endpointPeriod)=T a+endpointPeriod := by simp only [T,siteLift,hp z a];ring
  have hls a : S (a+endpointPeriod)=S a+endpointPeriod := by
    cases h : edgeNext e <;> simp [S,otherLift,h,fun y => hp y a] <;> ring
  obtain ⟨hl,hr,_,_,hdl,hdr,_⟩ := endpoint_primitives_spec T S T' S' ht hs
    (continuous_const.add ((hc z).continuous_deriv (by norm_num))) hlt hls
  have hi : pinnedIncidence d N e x =
      (if e.1=x ∧ edgeLive e then (1:ℝ) else 0)-(if edgeNext e=some x then 1 else 0) := by
    rcases e with ⟨y,i,b⟩
    cases b <;> by_cases hxy : y=x <;> by_cases hy : (y i).val=0 <;>
      simp_all [pinnedIncidence_lower,pinnedIncidence_forward,edgeNext,edgeLive]
  rw [hi]
  by_cases hLive : edgeLive e
  · have hF : endpointFlux T S T'=siteBondFlux v e := by
      apply congrArg endpointMean
      funext a
      change _*sin (siteLift v e.1 a-otherLift v e a)=_
      rw [difference_lifts v e hLive]
    have hl' := hdl s
    have hr' := hdr s
    have hdiff : T s-S s=pinnedGradient (fun y => v y s) e := difference_lifts v e hLive s
    simp only [endpointSlope,hdiff,hF] at hl' hr'
    let D := (1+deriv (v x) s)*sin (pinnedGradient (fun y => v y s) e)-siteBondFlux v e
    let p (a : ℝ) := if e.1=x ∧ edgeLive e then leftEndpointPrimitive T S T' a else 0
    let q (a : ℝ) := if edgeNext e=some x then rightEndpointPrimitive T S T' a else 0
    have hLP : Periodic p endpointPeriod ∧ HasDerivAt p ((if e.1=x ∧ edgeLive e then (1:ℝ) else 0)*D) s := by
      by_cases hx : e.1=x
      · simp only [p,hx,hLive,true_and,if_true,one_mul]
        exact ⟨hl,by simpa only [D,T',z,hx] using hl'⟩
      · simp only [p,hx,false_and,if_false,zero_mul]
        exact ⟨fun _ => rfl,hasDerivAt_const s 0⟩
    have hRP : Periodic q endpointPeriod ∧ HasDerivAt q (-((if edgeNext e=some x then (1:ℝ) else 0)*D)) s := by
      by_cases hy : edgeNext e=some x
      · simp only [q,hy,if_true,one_mul]
        refine ⟨hr,?_⟩
        convert hr' using 1 <;> simp only [S',hy,Option.elim_some,D] <;> ring
      · simp only [q,hy,if_false,zero_mul,neg_zero]
        exact ⟨fun _ => rfl,hasDerivAt_const s 0⟩
    constructor
    · intro a
      change p (a+endpointPeriod)+q (a+endpointPeriod)=p a+q a
      rw [hLP.1 a,hRP.1 a]
    · change HasDerivAt (p+q) (((if e.1=x ∧ edgeLive e then (1:ℝ) else 0)-
          (if edgeNext e=some x then 1 else 0))*D) s
      rw [sub_mul,sub_eq_add_neg]
      exact hLP.2.add hRP.2
  · have hn : edgeNext e=none := by
      rcases e with ⟨y,i,b⟩
      cases b <;> simp_all [edgeNext,edgeLive]
    have heq : endpointOnSite v e x = fun _ => 0 := by funext a;simp [endpointOnSite,hLive,hn]
    rw [heq]
    simp [hLive,hn,hasDerivAt_const,Periodic]

theorem physical_sitePotential_derivative (g : Field d N) (t : ℝ) (v : Site d N → ℝ → ℝ)
    (hc : ∀ x, ContDiff ℝ 1 (v x)) (hp : ∀ x, Periodic (v x) endpointPeriod)
    (x : Site d N) :
    Periodic (sitePotential g t v x) endpointPeriod ∧
    ∀ s, HasDerivAt (sitePotential g t v x)
      (siteForce g t v x s-∑ e, pinnedIncidence d N e x*siteBondFlux v e) s := by
  have hperiod (s) : siteLift v x (s+endpointPeriod)=siteLift v x s+endpointPeriod := by
    simp only [siteLift,hp x s];ring
  constructor
  · intro s
    have HP (e : PinnedEdgeSlot d N) := (derivative_endpoint v hc hp e x s).1 s
    simp only [sitePotential,sitePotentialRaw,hperiod,longitudinal,HP]
    simp only [endpointPeriod,cos_add_two_pi,sin_add_two_pi]
  · intro s
    let T := siteLift v x
    let m := 1+deriv (v x) s
    have hT : HasDerivAt T m s := (hasDerivAt_id s).add (((hc x).differentiable (by norm_num) s).hasDerivAt)
    have hf : HasDerivAt (fun b => -t*longitudinal g (T b) x) (-t*transverse g (T s) x*m) s := by
      convert (((((hasDerivAt_cos _).comp s hT).const_mul (g x 0)).add
        (((hasDerivAt_sin _).comp s hT).const_mul (g x 1))).const_mul (-t)) using 1
      simp only [transverse];ring
    have H := (hf.add (HasDerivAt.fun_sum (u:=Finset.univ) (fun e _ =>
      (derivative_endpoint v hc hp e x s).2))).sub_const ((∑ i : Fin 4, sitePotentialRaw g t v x (i.val*(π/2)))/4)
    convert H using 1
    simp only [siteForce,masslessAngularStationarity,mul_sub,Finset.sum_sub_distrib,
      Finset.mul_sum,m,T,siteLift,mul_left_comm]
    ring

theorem physical_sitePotential_centered (g : Field d N) (t : ℝ) (v : Site d N → ℝ → ℝ)
    (hc : ∀ x, ContDiff ℝ 1 (v x)) (hp : ∀ x, Periodic (v x) endpointPeriod)
    (x : Site d N) (s : ℝ) :
    HasDerivAt (sitePotential g t v x) (endpointCentered (siteForce g t v x) s) s := by
  let f := siteForce g t v x
  let b := ∑ e, pinnedIncidence d N e x*siteBondFlux v e
  obtain ⟨hP,hD⟩ := physical_sitePotential_derivative g t v hc hp x
  have hv (y) := (hc y).continuous
  have hG (e : PinnedEdgeSlot d N) : Continuous (fun s => pinnedGradient (fun y => v y s) e) := by
    simp only [←pinnedIncidence_mulVec,Matrix.mulVec,dotProduct]
    exact continuous_finset_sum _ (fun y _ => continuous_const.mul (hv y))
  have hf : Continuous f := by
    unfold f siteForce masslessAngularStationarity transverse
    fun_prop (disch := first | exact (hc x).continuous_deriv (by norm_num) | exact hG _ | exact hv _)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=endpointPeriod)
    (f:=sitePotential g t v x) (f':=fun s => f s-b) (fun s _ => hD s)
    ((hf.sub continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
  have hp₀ : sitePotential g t v x endpointPeriod=sitePotential g t v x 0 := by simpa using hP 0
  rw [hp₀,sub_self] at H
  have hMean : endpointMean f=b := by
    unfold endpointMean
    apply (div_eq_iff (by unfold endpointPeriod;positivity)).mpr
    linarith only [H]
  change HasDerivAt _ (f s-endpointMean f) s
  rw [hMean];exact hD s

end
end RFHeisenberg
