import RFHeisenberg.PhysicalSitePotential
import RFHeisenberg.TransformedBondDifference
import RFHeisenberg.PhysicalFaceWinding
import RFHeisenberg.AngularQuarterTurn

/-! The physical cosine energy on the full pinned box evaluated against the
same sample's zero-label comparison. Every live bond uses a shortest oriented
lift. The two endpoint potentials are summed at their actual sites. -/
namespace RFHeisenberg
open Real Function KilledWalk
noncomputable section
variable {d N : ℕ}

private abbrev angularImage (v : Site d N → ℝ → ℝ) (a : Config d N) : Config d N :=
  fun x => angularChange (v x) (a x)

private def slotRight (a : Config d N) (e : PinnedEdgeSlot d N) :=
  (pinnedValue a (edgeNext e)).toReal

/-- Quadratic remainder of each physical cosine bond at its shortest lift.
Unused backward slots have value zero. -/
def physicalBondRemainder (v : Site d N → ℝ → ℝ) (a : Config d N) (e : PinnedEdgeSlot d N) :=
  if ActivePinnedSlot e then
    bondRemainder (siteLift v e.1) (otherLift v e) (fun s => 1+deriv (v e.1) s)
      (slotRight a e + Seed.labelBond a e) (slotRight a e) else 0

private def slotEnergy (U : Config d N) (e : PinnedEdgeSlot d N) :=
  if ActivePinnedSlot e then chordSquared (U e.1) (pinnedValue U (edgeNext e))/2 else 0

private theorem clean_slot_sum (U : Config d N) :
    cleanEnergy 1 U = ∑ e, slotEnergy U e := by
  unfold cleanEnergy
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (x i).val = 0 <;>
    simp [slotEnergy, ActivePinnedSlot, edgeNext, h, pinnedValue] <;> ring

private theorem left_rep (a : Config d N) {e : PinnedEdgeSlot d N} (he : ActivePinnedSlot e) :
    ((slotRight a e + Seed.labelBond a e : ℝ) : Angle) = a e.1 := by
  rcases e with ⟨x,i,b⟩
  cases b <;> cases h : nextSite x i <;>
    simp_all [ActivePinnedSlot, slotRight, Seed.labelBond, principalBond, edgeNext, pinnedValue]

private theorem same_rep {p : ℝ → ℝ} (hp : Periodic p endpointPeriod) {u v : ℝ}
    (h : (u : Angle) = (v : Angle)) : p u = p v := by
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  have hu : u=v+(k:ℝ)*endpointPeriod := by unfold endpointPeriod; linarith only [hk]
  rw [hu,hp.int_mul k v]

private theorem chord_half_eq (a b : ℝ) :
    chordSquared (a : Angle) (b : Angle)/2 = 1-cos (a-b) := by
  simp only [chordSquared, Angle.cos_coe, Angle.sin_coe, cos_sub]
  nlinarith only [sin_sq_add_cos_sq a,sin_sq_add_cos_sq b]

private theorem live_slotEnergy (v : Site d N → ℝ → ℝ) (hp : ∀ x, Periodic (v x) endpointPeriod)
    (a : Config d N) (e : PinnedEdgeSlot d N) (he : ActivePinnedSlot e) :
    slotEnergy (angularImage v a) e =
      transformedBond (siteLift v e.1) (otherLift v e) (slotRight a e + Seed.labelBond a e)
        (slotRight a e) := by
  let s := slotRight a e + Seed.labelBond a e
  let u := slotRight a e
  have hleft : angularImage v a e.1 = ((siteLift v e.1 s : ℝ) : Angle) := by
    change angularChange (v e.1) (a e.1) = _
    rw [←left_rep a he,angularChange_coe (v e.1) (hp e.1)]
    rfl
  have hright : pinnedValue (angularImage v a) (edgeNext e) =
      ((otherLift v e u : ℝ) : Angle) := by
    cases hy : edgeNext e with
    | none => simp [u,slotRight,otherLift,hy,pinnedValue]
    | some y =>
      simp only [u,slotRight,otherLift,hy,Option.elim_some,pinnedValue]
      change angularChange (v y) (a y)=_
      simpa using angularChange_coe (v y) (hp y) (a y).toReal
  simp only [slotEnergy,if_pos he,hleft,hright]
  exact chord_half_eq _ _

private theorem zero_slot (e : PinnedEdgeSlot d N) :
    slotRight (fun _ => (0:Angle)) e = 0 ∧ Seed.labelBond (fun _ => (0:Angle)) e = 0 := by
  rcases e with ⟨x,i,b⟩
  cases b <;> cases h : nextSite x i <;>
    simp [slotRight,Seed.labelBond,principalBond,edgeNext,pinnedValue,h]

private theorem slot_endpoints (v : Site d N → ℝ → ℝ) (a : Config d N) (e : PinnedEdgeSlot d N) :
    let T := siteLift v e.1
    let S := otherLift v e
    let D := fun s => 1+deriv (v e.1) s
    (∑ x, (endpointOnSite v e x (a x).toReal-endpointOnSite v e x 0)) =
      (if ActivePinnedSlot e then leftEndpointPrimitive T S D (a e.1).toReal-leftEndpointPrimitive T S D 0 else 0) +
      (rightEndpointPrimitive T S D (slotRight a e)-rightEndpointPrimitive T S D 0) := by
  classical
  intro T S D
  let L := leftEndpointPrimitive T S D
  let R := rightEndpointPrimitive T S D
  have he (x : Site d N) (s : ℝ) : endpointOnSite v e x s =
      (if e.1=x ∧ ActivePinnedSlot e then L s else 0) +
      (if edgeNext e=some x then R s else 0) := rfl
  simp only [he]
  simp_rw [show ∀ x : Site d N,
    ((if e.1=x ∧ ActivePinnedSlot e then L (a x).toReal else 0) +
      (if edgeNext e=some x then R (a x).toReal else 0))-
    ((if e.1=x ∧ ActivePinnedSlot e then L 0 else 0) + (if edgeNext e=some x then R 0 else 0)) =
    (if e.1=x ∧ ActivePinnedSlot e then L (a x).toReal-L 0 else 0) +
    (if edgeNext e=some x then R (a x).toReal-R 0 else 0) from
    fun x => by split_ifs <;> ring]
  rw [Finset.sum_add_distrib]
  cases ht : edgeNext e <;> by_cases ha : ActivePinnedSlot e <;>
    simp [slotRight,ht,ha,pinnedValue,L,R]

private theorem ledger_row (v : Site d N → ℝ → ℝ) (hc : ∀ x, ContDiff ℝ 1 (v x))
    (hp : ∀ x, Periodic (v x) endpointPeriod) (a : Config d N) (e : PinnedEdgeSlot d N) :
    slotEnergy (angularImage v a) e-slotEnergy (angularImage v (fun _ => 0)) e =
      (∑ x, (endpointOnSite v e x (a x).toReal-endpointOnSite v e x 0)) +
      siteBondFlux v e * Seed.labelBond a e + physicalBondRemainder v a e := by
  let T := siteLift v e.1
  let S := otherLift v e
  let D := fun s => 1+deriv (v e.1) s
  let E := fun s => 1+(edgeNext e).elim 0 (fun y => deriv (v y) s)
  have ht s : HasDerivAt T (D s) s := (hasDerivAt_id s).add (((hc e.1).differentiable (by norm_num) s).hasDerivAt)
  have hs s : HasDerivAt S (E s) s := by
    change HasDerivAt (fun z => z+(edgeNext e).elim 0 (fun y => v y z)) _ s
    cases hy : edgeNext e with
    | none => simpa [S,E,otherLift,hy] using hasDerivAt_id s
    | some y => simpa [S,E,otherLift,hy] using (hasDerivAt_id s).add (((hc y).differentiable (by norm_num) s).hasDerivAt)
  have hD : Continuous D := continuous_const.add ((hc e.1).continuous_deriv (by norm_num))
  have hlt s : T (s+endpointPeriod)=T s+endpointPeriod := by simp only [T,siteLift,hp e.1 s]; ring
  have hls s : S (s+endpointPeriod)=S s+endpointPeriod := by
    cases hy : edgeNext e <;> simp [S,otherLift,hy,fun y => hp y s] <;> ring
  have hL := (endpoint_primitives_spec T S D E ht hs hD hlt hls).1
  rw [slot_endpoints]
  by_cases ha : ActivePinnedSlot e
  · let u := slotRight a e
    let s := u + Seed.labelBond a e
    have hlrep : leftEndpointPrimitive T S D s = leftEndpointPrimitive T S D (a e.1).toReal :=
      same_rep hL ((left_rep a ha).trans (Angle.coe_toReal _).symm)
    have hdif (z : ℝ) : T z-S z = pinnedGradient (fun y => v y z) e := by
      rcases e with ⟨x,i,b⟩
      cases b <;> simp_all [T,S,siteLift,otherLift,pinnedGradient,edgeNext,ActivePinnedSlot]
    have hflux : endpointFlux T S D = siteBondFlux v e := by
      apply congrArg endpointMean
      funext z
      simp only [endpointSlope,hdif,D]
    have H := transformed_bond_difference T S D
      (continuous_iff_continuousAt.mpr (fun z => (ht z).continuousAt))
      (continuous_iff_continuousAt.mpr (fun z => (hs z).continuousAt)) hD s u
    rw [live_slotEnergy v hp a e ha,live_slotEnergy v hp _ e ha,(zero_slot e).1,(zero_slot e).2,zero_add]
    change transformedBond T S s u - transformedBond T S 0 0 = _
    rw [H,hlrep,hflux]
    simp only [physicalBondRemainder,if_pos ha,s,add_sub_cancel_left,bondRemainder,bondPrimitive,
      intervalIntegral.integral_same,sub_self,sub_zero]
    dsimp only [T,S,D,u]
  · have hx : edgeNext e=none ∧ Seed.labelBond a e=0 := by
      rcases e with ⟨x,i,b⟩
      cases b <;> simp_all [ActivePinnedSlot,edgeNext,Seed.labelBond]
    simp [slotEnergy,physicalBondRemainder,ha,slotRight,hx.1,hx.2,pinnedValue]

/-- Exact physical energy difference from the zero-label trial at the same field.
The signed bond in the flux pairing is the principal angle difference, including pins. -/
theorem pinned_energy_difference (v : Site d N → ℝ → ℝ) (hc : ∀ x, ContDiff ℝ 1 (v x))
    (hp : ∀ x, Periodic (v x) endpointPeriod) (g : Field d N) (t : ℝ) (a : Config d N) :
    hamiltonian 1 (fun x i => t*g x i) (fun x => angularChange (v x) (a x)) -
      hamiltonian 1 (fun x i => t*g x i) (fun x => angularChange (v x) 0) =
      (∑ x, (sitePotential g t v x (a x).toReal-sitePotential g t v x 0)) +
      (∑ e, siteBondFlux v e * Seed.labelBond a e) + ∑ e, physicalBondRemainder v a e := by
  have hE := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun e _ => ledger_row v hc hp a e)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hE
  have hfield (b : Config d N) : fieldPairing (fun x i => t*g x i) (angularImage v b) =
      ∑ x, t*longitudinal g (siteLift v x (b x).toReal) x := by
    apply Finset.sum_congr rfl
    intro x _
    have hU : angularImage v b x = ((siteLift v x (b x).toReal : ℝ) : Angle) := by
      simpa [angularImage, siteLift] using angularChange_coe (v x) (hp x) (b x).toReal
    simp only [hU,Angle.cos_coe,Angle.sin_coe,longitudinal];ring
  change hamiltonian 1 _ (angularImage v a)-hamiltonian 1 _ (angularImage v (fun _ => 0))=_
  simp only [hamiltonian,clean_slot_sum,hfield,sitePotential,sub_sub_sub_cancel_right,
    sitePotentialRaw,Finset.sum_sub_distrib,Finset.sum_add_distrib,Angle.toReal_zero]
  simp only [neg_mul,Finset.sum_neg_distrib]
  have h₁ := Finset.sum_comm (s:=Finset.univ (α:=Site d N)) (t:=Finset.univ (α:=PinnedEdgeSlot d N))
    (f:=fun x e => endpointOnSite v e x (a x).toReal)
  have h₀ := Finset.sum_comm (s:=Finset.univ (α:=Site d N)) (t:=Finset.univ (α:=PinnedEdgeSlot d N))
    (f:=fun x e => endpointOnSite v e x 0)
  linarith only [hE,h₁,h₀]

/-- The remainder in the physical identity is uniformly comparable to the
squared shortest gradient at every live or unused slot. -/
theorem physicalBondRemainder_bounds (v : Site d N → ℝ → ℝ)
    (hc : ∀ x, ContDiff ℝ 1 (v x)) {δ : ℝ} (hδ₀ : 0≤δ) (hδ : δ≤1)
    (hsmall : 5*δ≤1/π^2)
    (hb : ∀ x s, |v x s|≤δ ∧ |deriv (v x) s|≤δ)
    (a : Config d N) (e : PinnedEdgeSlot d N) :
    (Seed.labelBond a e)^2/π^2 ≤ physicalBondRemainder v a e ∧
      physicalBondRemainder v a e ≤ (1/2+5*δ)*(Seed.labelBond a e)^2 := by
  by_cases he : ActivePinnedSlot e
  · let T := siteLift v e.1
    let S := otherLift v e
    let D := fun s => 1+deriv (v e.1) s
    let E := fun s => 1+(edgeNext e).elim 0 (fun y => deriv (v y) s)
    have ht s : HasDerivAt T (D s) s := (hasDerivAt_id s).add (((hc e.1).differentiable (by norm_num) s).hasDerivAt)
    have hs s : HasDerivAt S (E s) s := by
      change HasDerivAt (fun z => z+(edgeNext e).elim 0 (fun y => v y z)) _ s
      cases hy : edgeNext e with
      | none => simpa [E,hy] using hasDerivAt_id s
      | some y => simpa [E,hy] using (hasDerivAt_id s).add (((hc y).differentiable (by norm_num) s).hasDerivAt)
    have hD : Continuous D := continuous_const.add ((hc e.1).continuous_deriv (by norm_num))
    have hval s : |S s-s|≤δ ∧ |E s-1|≤δ := by
      cases hy : edgeNext e with
      | none => simpa [S,otherLift,E,hy] using hδ₀
      | some y => simpa [S,otherLift,E,hy] using hb y s
    let u := slotRight a e
    let β := Seed.labelBond a e
    have H := transformed_bond_coercive T S D E hδ hsmall ht hs hD
      (fun s => by simpa [T,siteLift] using (hb e.1 s).1) (fun s => (hval s).1)
      (fun s => by simpa [D] using (hb e.1 s).2) (fun s => (hval s).2)
      (u+β) u (by simpa using Wall.labelBond_le_pi a e)
    simpa only [physicalBondRemainder,he,if_true,add_sub_cancel_left,u,β,T,S,D] using H
  · have hbz : Seed.labelBond a e=0 := by
      rcases e with ⟨x,i,b⟩
      cases b <;> simp_all [ActivePinnedSlot,Seed.labelBond]
    simp [physicalBondRemainder,he,hbz]

/-- Same-field comparison for the actual accepted chart, with every parameter
available for both the full-box and localized charts. -/
theorem corrected_energy_difference (hd : 0<d) (μ t δ : ℝ) (r : ℕ) (g : Field d N) (a : Config d N) :
    let v := fun x => acceptedLocalCorrection μ t δ r x g
    hamiltonian 1 (fun x i => t*g x i) (correctedConfig μ t δ r g a) -
      hamiltonian 1 (fun x i => t*g x i) (correctedConfig μ t δ r g (fun _ => 0)) =
      (∑ x, (sitePotential g t v x (a x).toReal-sitePotential g t v x 0)) +
      (∑ e, siteBondFlux v e * Seed.labelBond a e) + ∑ e, physicalBondRemainder v a e := by
  intro v
  apply pinned_energy_difference v (fun x => acceptedLocalCorrection_C1 hd μ t δ r x g)
  intro x
  classical
  dsimp only [v]; unfold acceptedLocalCorrection
  split_ifs
  · exact localAngleCorrection_periodic μ t r x g
  · exact fun _ => rfl

/-- Contribution of the exterior endpoint primitives to the absolute energy. -/
def exteriorPrimitive (v : Site d N → ℝ → ℝ) (e : PinnedEdgeSlot d N) :=
  if ActivePinnedSlot e ∧ edgeNext e=none then
    rightEndpointPrimitive (siteLift v e.1) (otherLift v e) (fun s => 1+deriv (v e.1) s) 0 else 0

def physicalBondConstant (v : Site d N → ℝ → ℝ) (e : PinnedEdgeSlot d N) :=
  if ActivePinnedSlot e then endpointBondMean (siteLift v e.1) (otherLift v e) else 0

private theorem zero_slot_absolute (v : Site d N → ℝ → ℝ) (hp : ∀ x, Periodic (v x) endpointPeriod)
    (e : PinnedEdgeSlot d N) :
    slotEnergy (angularImage v (fun _ => 0)) e = physicalBondConstant v e+
      (∑ x, endpointOnSite v e x 0)+exteriorPrimitive v e := by
  classical
  let T := siteLift v e.1
  let S := otherLift v e
  let D := fun s => 1+deriv (v e.1) s
  let L := leftEndpointPrimitive T S D 0
  let R := rightEndpointPrimitive T S D 0
  have hend (x : Site d N) : endpointOnSite v e x 0 =
      (if e.1=x ∧ ActivePinnedSlot e then L else 0)+(if edgeNext e=some x then R else 0) := rfl
  have diag : transformedBond T S 0 0=endpointBondMean T S+L+R := by
    dsimp [L,R,rightEndpointPrimitive];ring
  by_cases ha : ActivePinnedSlot e
  · rw [live_slotEnergy v hp _ e ha,(zero_slot e).1,(zero_slot e).2,zero_add]
    change transformedBond T S 0 0=_
    rw [diag]
    cases H : edgeNext e <;>
      simp [hend,physicalBondConstant,exteriorPrimitive,ha,H,Finset.sum_add_distrib,T,S,R,D,add_assoc]
  · have hn : edgeNext e=none := by
      rcases e with ⟨x,i,b⟩;cases b <;> simp_all [ActivePinnedSlot,edgeNext]
    simp [slotEnergy,physicalBondConstant,exteriorPrimitive,hend,ha,hn]

/-- Absolute identity behind (Z.2), with all constants exhibited. A field
rotation in a finite hole must account for the exterior primitive on both
sides. The identity holds also at the lower pins and in one-site columns. -/
theorem pinned_absolute_energy (v : Site d N → ℝ → ℝ) (hc : ∀ x, ContDiff ℝ 1 (v x))
    (hp : ∀ x, Periodic (v x) endpointPeriod) (g : Field d N) (t : ℝ) (a : Config d N) :
    hamiltonian 1 (fun x i => t*g x i) (fun x => angularChange (v x) (a x)) =
      (∑ e, exteriorPrimitive v e) + (∑ e, physicalBondConstant v e) +
      (∑ x, (∑ i : Fin 4, sitePotentialRaw g t v x (i.val*(π/2)))/4) +
      (∑ x, sitePotential g t v x (a x).toReal) +
      (∑ e, siteBondFlux v e*Seed.labelBond a e) + ∑ e, physicalBondRemainder v a e := by
  have h := pinned_energy_difference v hc hp g t a
  have hz := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun e _ => zero_slot_absolute v hp e)
  have hbase : fieldPairing (fun x i => t*g x i) (angularImage v (fun _ => 0)) =
      ∑ x, t*longitudinal g (siteLift v x 0) x := by
    apply Finset.sum_congr rfl
    intro x _
    have hx : angularImage v (fun _ => 0) x=((siteLift v x 0 : ℝ):Angle) := by
      simpa [angularImage,siteLift] using angularChange_coe (v x) (hp x) (0:ℝ)
    simp only [hx,Angle.cos_coe,Angle.sin_coe,longitudinal];ring
  have H : hamiltonian 1 (fun x i => t*g x i) (angularImage v (fun _ => 0)) =
      (∑ e, exteriorPrimitive v e)+(∑ e, physicalBondConstant v e)+∑ x, sitePotentialRaw g t v x 0 := by
    simp only [hamiltonian,clean_slot_sum,hbase,hz,Finset.sum_add_distrib,sitePotentialRaw,
      neg_mul,Finset.sum_neg_distrib]
    rw [Finset.sum_comm (s:=Finset.univ (α:=PinnedEdgeSlot d N)) (t:=Finset.univ (α:=Site d N))
      (f:=fun e x => endpointOnSite v e x 0)]
    ring
  change _-hamiltonian 1 _ (angularImage v (fun _ => 0))=_ at h
  rw [H,Finset.sum_sub_distrib] at h
  have hpot : (∑ x, sitePotential g t v x 0)= (∑ x, sitePotentialRaw g t v x 0)-
      ∑ x, (∑ i : Fin 4, sitePotentialRaw g t v x (i.val*(π/2)))/4 := Finset.sum_sub_distrib ..
  linarith only [h,hpot]

end
end RFHeisenberg
