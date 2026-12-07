import RFHeisenberg.EndpointRotation
import RFHeisenberg.PhysicalEnergyLedger

/-! Local quarter-turn covariance of the terms assigned to an interior bond.
The two endpoint charts are sampled from the actual (possibly distinct)
fields and only their real read balls have to be related by the rotation. -/
namespace RFHeisenberg
open Real Function KilledWalk
noncomputable section
variable {d N : ℕ}

private theorem chart_period (μ t δ : ℝ) (r : ℕ) (x : Site d N) (g : Field d N) :
    Periodic (acceptedLocalCorrection μ t δ r x g) endpointPeriod := by
  classical
  unfold acceptedLocalCorrection
  split_ifs
  · exact localAngleCorrection_periodic μ t r x g
  · exact fun _ => rfl

private theorem slot_gradient_next {e : PinnedEdgeSlot d N} {y : Site d N} (hy : edgeNext e=some y)
    (f : Site d N → ℝ) : pinnedGradient f e = f e.1-f y := by
  rcases e with ⟨x,i,b⟩
  cases b <;> simp_all [edgeNext,pinnedGradient]

/-- Inside a common-rotation patch, the physical constant, flux and
allocated site endpoints agree in the actual two fields, including the
periodic normalization of both endpoint functions. -/
theorem physical_bond_quarter_reads (hd : 0<d) (μ t δ : ℝ) (r k : ℕ) (g h : Field d N)
    (e : PinnedEdgeSlot d N) (y : Site d N) (hy : edgeNext e=some y)
    (hrx : ∀ z, responseRadius e.1 z≤r → h z=(quarterSpinField^[k]) g z)
    (hry : ∀ z, responseRadius y z≤r → h z=(quarterSpinField^[k]) g z) :
    let v := fun x => acceptedLocalCorrection μ t δ r x g
    let v' := fun x => acceptedLocalCorrection μ t δ r x h
    let q := (k:ℝ)*(π/2)
    physicalBondConstant v' e=physicalBondConstant v e ∧ siteBondFlux v' e=siteBondFlux v e ∧
      (∀ x s, endpointOnSite v' e x (s+q)=endpointOnSite v e x s) ∧
      ∀ s u, bondRemainder (siteLift v' e.1) (otherLift v' e) (fun z => 1+deriv (v' e.1) z) (s+q) (u+q) =
        bondRemainder (siteLift v e.1) (otherLift v e) (fun z => 1+deriv (v e.1) z) s u := by
  intro v v' q
  let a (b : Field d N) (x : Site d N) := acceptedLocalCorrection μ t δ r x b
  let D (b : Field d N) (x : Site d N) (s : ℝ) := 1+deriv (a b x) s
  have hc b x : ContDiff ℝ 1 (a b x) := acceptedLocalCorrection_C1 hd μ t δ r x b
  have hl b x s : HasDerivAt (siteLift (a b) x) (D b x s) s :=
    (hasDerivAt_id s).add (((hc b x).differentiable (by norm_num) s).hasDerivAt)
  have hdc b x : Continuous (D b x) := continuous_const.add ((hc b x).continuous_deriv (by norm_num))
  have hper b x s : siteLift (a b) x (s+endpointPeriod)=siteLift (a b) x s+endpointPeriod := by
    have hh := chart_period μ t δ r x b s
    change _+a b x (s+endpointPeriod)=_+_+_
    rw [show a b x (s+endpointPeriod)=a b x s from hh];ring
  have hx s : a h e.1 (s+q)=a g e.1 s := acceptedLocalCorrection_iterate_reads hd μ t δ r e.1 g h k hrx s
  have hY s : a h y (s+q)=a g y s := acceptedLocalCorrection_iterate_reads hd μ t δ r y g h k hry s
  have htx s : siteLift (a h) e.1 (s+q)=siteLift (a g) e.1 s+q := by simp only [siteLift,hx];ring
  have hty s : siteLift (a h) y (s+q)=siteLift (a g) y s+q := by simp only [siteLift,hY];ring
  have hD s : D h e.1 (s+q)=D g e.1 s := by
    have hh : HasDerivAt (fun z => siteLift (a h) e.1 (z+q)) (D h e.1 (s+q)) s := by
      simpa only [Function.comp_def,mul_one] using (hl h e.1 (s+q)).comp s ((hasDerivAt_id s).add_const q)
    rw [funext htx] at hh
    exact hh.unique ((hl g e.1 s).add_const q)
  have H := endpoint_primitives_translate _ _ _ _ _ _ _ _ q (hl g e.1) (hl g y) (hdc g e.1)
    (hl h e.1) (hl h y) (hdc h e.1) (hper g e.1) (hper g y) (hper h e.1) (hper h y) htx hty hD
  have hother b : otherLift (a b) e=siteLift (a b) y := by funext s;simp [otherLift,siteLift,hy]
  have heflux b : siteBondFlux (a b) e=endpointFlux (siteLift (a b) e.1) (siteLift (a b) y) (D b e.1) := by
    apply congrArg endpointMean
    funext s
    simp [endpointSlope,D,siteLift,slot_gradient_next hy]
  change physicalBondConstant (a h) e=physicalBondConstant (a g) e ∧ _
  refine ⟨?_,(heflux h).trans (H.2.1.trans (heflux g).symm),?_,?_⟩
  · unfold physicalBondConstant
    rw [hother h,hother g,H.1]
  · intro x s
    change endpointOnSite (a h) e x (s+q)=endpointOnSite (a g) e x s
    unfold endpointOnSite
    simp only [hother h,hother g]
    change (if _ then leftEndpointPrimitive _ _ (D h e.1) (s+q) else 0) +
      (if _ then rightEndpointPrimitive _ _ (D h e.1) (s+q) else 0) = _
    rw [H.2.2.1 s,H.2.2.2 s]
  · intro s u
    change bondRemainder _ (otherLift (a h) e) (D h e.1) _ _=bondRemainder _ (otherLift (a g) e) (D g e.1) _ _
    rw [hother h,hother g]
    exact bondRemainder_translate htx hty hD s u

private theorem label_next (a : Config d N) {e : PinnedEdgeSlot d N} {y : Site d N} (hy : edgeNext e=some y) :
    Seed.labelBond a e=principalBond (a e.1) (a y) := by
  rcases e with ⟨x,i,b⟩
  cases b <;> simp_all [edgeNext,Seed.labelBond,pinnedValue]

/-- Exact equality at the actual principal angle representatives, including a
possible wrap at either endpoint of the real chart. -/
theorem physicalBondRemainder_quarter_reads (hd : 0<d) (μ t δ : ℝ) (r k : ℕ) (g h : Field d N)
    (a b : Config d N) (e : PinnedEdgeSlot d N) (y : Site d N) (hy : edgeNext e=some y)
    (hrx : ∀ z, responseRadius e.1 z≤r → h z=(quarterSpinField^[k]) g z)
    (hry : ∀ z, responseRadius y z≤r → h z=(quarterSpinField^[k]) g z)
    (hx : b e.1=a e.1+(((k:ℝ)*(π/2):ℝ):Angle)) (hy' : b y=a y+(((k:ℝ)*(π/2):ℝ):Angle)) :
    physicalBondRemainder (fun x => acceptedLocalCorrection μ t δ r x h) b e =
      physicalBondRemainder (fun x => acceptedLocalCorrection μ t δ r x g) a e := by
  let v (j : Field d N) (x : Site d N) := acceptedLocalCorrection μ t δ r x j
  let u := (a y).toReal
  let β := Seed.labelBond a e
  let q := (k:ℝ)*(π/2)
  let F (s : ℝ) := bondRemainder (siteLift (v h) e.1) (otherLift (v h) e) (fun z => 1+deriv (v h e.1) z) (s+β) s
  have hβ : Seed.labelBond b e=β := by
    simp only [β,label_next _ hy,hx,hy',principalBond,add_sub_add_right_eq_sub]
  have hp x : Periodic (v h x) endpointPeriod := chart_period μ t δ r x h
  have hpd : Periodic (deriv (v h e.1)) endpointPeriod := by
    intro s
    have hd' := (acceptedLocalCorrection_C1 hd μ t δ r e.1 h).differentiable (by norm_num)
    have hh : HasDerivAt (fun z => v h e.1 (z+endpointPeriod)) (deriv (v h e.1) (s+endpointPeriod)) s := by
      simpa only [Function.comp_def,mul_one] using (hd' (s+endpointPeriod)).hasDerivAt.comp s ((hasDerivAt_id s).add_const endpointPeriod)
    rw [funext (hp e.1)] at hh
    exact hh.deriv.symm
  have hL s : siteLift (v h) e.1 (s+endpointPeriod)=siteLift (v h) e.1 s+endpointPeriod := by
    simp only [siteLift,hp e.1 s];ring
  have hR s : otherLift (v h) e (s+endpointPeriod)=otherLift (v h) e s+endpointPeriod := by
    simp only [otherLift,hy,Option.elim_some,hp y s];ring
  have hF : Periodic F endpointPeriod := by
    intro s
    dsimp only [F]
    rw [show s+endpointPeriod+β=s+β+endpointPeriod by ring]
    exact bondRemainder_translate hL hR (fun z => congrArg (1+·) (hpd z)) (s+β) s
  have rep : (((b y).toReal:ℝ):Angle)=((u+q:ℝ):Angle) := by simp [u,q,hy',Angle.coe_add]
  obtain ⟨m,hm⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.mp rep
  have heq : (b y).toReal=(u+q)+(m:ℝ)*endpointPeriod := by unfold endpointPeriod;linarith only [hm]
  have hc : F (b y).toReal=F (u+q) := by rw [heq,hF.int_mul m]
  have z := (physical_bond_quarter_reads hd μ t δ r k g h e y hy hrx hry).2.2.2 (u+β) u
  have ha : ActivePinnedSlot e := by
    rcases e with ⟨x,i,side⟩
    cases side <;> simp_all [ActivePinnedSlot,edgeNext]
  simp only [physicalBondRemainder,if_pos ha]
  change bondRemainder _ _ _ ((pinnedValue b (edgeNext e)).toReal+Seed.labelBond b e) (pinnedValue b (edgeNext e)).toReal =
    bondRemainder _ _ _ ((pinnedValue a (edgeNext e)).toReal+Seed.labelBond a e) (pinnedValue a (edgeNext e)).toReal
  rw [hy]
  simp only [pinnedValue,hβ]
  change F (b y).toReal=_
  rw [hc]
  dsimp only [F]
  rw [show u+q+β=u+β+q by ring]
  exact z

end
end RFHeisenberg
