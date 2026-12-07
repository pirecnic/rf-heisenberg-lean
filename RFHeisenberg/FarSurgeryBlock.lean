import RFHeisenberg.FarRotationRead
import RFHeisenberg.PhysicalSurgeryLedger

/-! Exact cancellation of the redistributed normal form on each far block.
This is distinct from cancellation of the microscopic positive-bond owner
because a face share depends on all four sides of its face. -/
namespace RFHeisenberg.Collar
open Real Function KilledWalk Seed Wall
noncomputable section
variable {d N w : ℕ}

set_option maxHeartbeats 1000000

private theorem row_invariant (hd : 0<d) (μ t δ : ℝ) (r k : ℕ) (g h : Field d N)
    (a b : Config d N) (e : PinnedEdgeSlot d N)
    (hr : ∀ z, responseRadius e.1 z≤r+1 → h z=(quarterSpinField^[k]) g z)
    (hl : ∀ z, responseRadius e.1 z≤1 → b z=a z+(((k:ℝ)*(π/2):ℝ):Angle))
    (hp : ActivePinnedSlot e → edgeNext e=none → k=0)
    (hb : ∀ j : PinnedEdgeSlot d N, responseRadius e.1 j.1≤2 → Seed.labelBond b j=Seed.labelBond a j) :
    let v := fun z => acceptedLocalCorrection μ t δ r z g
    let v' := fun z => acceptedLocalCorrection μ t δ r z h
    let W (j : Field d N) (c : Config d N) :=
      correctedFluxResidual μ t δ r e j*Seed.labelBond c e+
      allocatedFlux c t (fun F => localFacePotential μ F F.1.1 r j) e
    physicalBondConstant v' e=physicalBondConstant v e ∧
    physicalBondRemainder v' b e+W h b=physicalBondRemainder v a e+W g a := by
  intro v v' W
  have hz := hb e (by rw [readRadius_self];decide)
  have H := allocatedFlux_quarter_reads μ t r k g h a b e hr hb
  by_cases ha : ActivePinnedSlot e
  · cases hy : edgeNext e with
    | some y =>
      have had : responseRadius e.1 y≤1 := by
        rcases e with ⟨x,i,c⟩
        cases c <;> simp_all [edgeNext]
        exact (readRadius_adjacent hy).1
      have h₁ z (hz : responseRadius e.1 z≤r) := hr z (by omega)
      have h₂ z (hz : responseRadius y z≤r) := hr z (by have := responseRadius_triangle e.1 y z;omega)
      have hf := correctedFluxResidual_quarter_reads hd μ t δ r k e y hy g h hr
      have hI := physicalBondRemainder_quarter_reads hd μ t δ r k g h a b e y hy h₁ h₂
        (hl _ (by rw [readRadius_self];decide)) (hl y had)
      refine ⟨(physical_bond_quarter_reads hd μ t δ r k g h e y hy h₁ h₂).1,?_⟩
      dsimp only [W,v,v']
      rw [hI,hf,H,hz]
    | none =>
      have hk := hp ha hy
      have he z (hz : responseRadius e.1 z≤r+1) : h z=g z := by simpa [hk] using hr z hz
      have hF := correctedFluxResidual_reads μ t δ r e h g he
      have hv : v' e.1=v e.1 := acceptedLocalCorrection_reads μ t δ r e.1 h g (fun z hz => he z (by omega))
      have hL : siteLift v' e.1=siteLift v e.1 := by funext s;simp only [siteLift,hv]
      have hR : otherLift v' e=otherLift v e := by funext s;simp only [otherLift,hy,Option.elim_none]
      have hC : physicalBondConstant v' e=physicalBondConstant v e := by simp only [physicalBondConstant,ha,if_true,hL,hR]
      refine ⟨hC,?_⟩
      dsimp only [W]
      rw [H,hF,hz]
      apply congrArg (·+_)
      simp only [physicalBondRemainder,if_pos ha,hL,hR,hv,hz]
      change bondRemainder _ _ _ ((pinnedValue b (edgeNext e)).toReal+_) (pinnedValue b (edgeNext e)).toReal =
        bondRemainder _ _ _ ((pinnedValue a (edgeNext e)).toReal+_) (pinnedValue a (edgeNext e)).toReal
      rw [hy]
      rfl
  · have hz' (c : Config d N) : Seed.labelBond c e=0 := by
      rcases e with ⟨x,i,side⟩
      cases side <;> simp_all [ActivePinnedSlot,Seed.labelBond]
    simp only [physicalBondConstant,physicalBondRemainder,if_neg ha,W,hz',mul_zero,zero_add,H,and_self]

/-- Exact equality on an arbitrary far owner block with its true nonlinear
energy, stored baseline, and locally redistributed face-current shares. -/
theorem far_surgeryBlockTerm_eq {ι : Type*} [DecidableEq ι] (hd : 0<d) (owner : Site d N → ι)
    (hw : 2≤w) (hN : w≤N) (P : Finset (Cell d)) (hP : P.Nonempty) (hp : P⊆rectIndex d N w)
    (j : ℕ) (o : ι) (hfar : ∀ x, owner x=o → rectOwner (by omega) hN x∉tube (rectIndex d N w) P (j+20))
    (μ t δ : ℝ) (r : ℕ) (hr : r<w) (g : Field d N) (a b : Config d N) :
    let A := tube (rectIndex d N w) P (j+8)
    let F := ownedSites (rectOwner (by omega : 0<w) hN) A
    ∀ (p : Angle) (axis : (CoarseComplement A).ConnectedComponent → Angle),
      p∈fourWells → (∀ c, axis c∈fourWells) →
      (∀ z, collarWeight F w z=1 → extendLabel b z=extendLabel a z+componentRotation N w A p axis z) →
      let h := rotatedField (componentRotation N w A p axis) g
      surgeryBlockTerm owner o μ t δ r h b=surgeryBlockTerm owner o μ t δ r g a := by
  intro A F p axis hp' haxis htrace h
  let v (f : Field d N) (z : Site d N) := acceptedLocalCorrection μ t δ r z f
  let k (f : Field d N) (G : RelativeFace d N) := localFacePotential μ G G.1.1 r f
  let W (f : Field d N) (c : Config d N) (e : PinnedEdgeSlot d N) :=
    physicalBondRemainder (v f) c e+correctedFluxResidual μ t δ r e f*Seed.labelBond c e+allocatedFlux c t (k f) e
  have patch (x : Site d N) (hx : owner x=o) :=
    far_normal_form_reads hw hN P hP hp j x (hfar x hx) r hr g a b p axis hp' haxis htrace
  have sites (x : Site d N) (hx : x∈blockSites owner o) :
      siteAxisBaseline h t (v h) x=siteAxisBaseline g t (v g) x ∧
      sitePotential h t (v h) x (b x).toReal=sitePotential g t (v g) x (a x).toReal := by
    obtain ⟨i,hf,hl,hp,_⟩ := patch x (Finset.mem_filter.mp hx).2
    exact physical_site_quarter_reads hd μ t δ r i.val x g h (a x) (b x)
      (hl _ (by rw [readRadius_self];decide)) hf hp
  have rows (e : PinnedEdgeSlot d N) (he : e∈blockSlots owner o) :
      physicalBondConstant (v h) e=physicalBondConstant (v g) e ∧ W h b e=W g a e := by
    obtain ⟨i,hf,hl,hp,hb⟩ := patch e.1 (Finset.mem_filter.mp he).2
    have H := row_invariant hd μ t δ r i.val g h a b e hf hl (hp e rfl) hb
    exact ⟨H.1,by simpa only [W,k,v,add_assoc] using H.2⟩
  have live (e : PinnedEdgeSlot d N) (he : e∈blockLiveSlots owner o) :
      endpointBondMean (siteLift (v h) e.1) (otherLift (v h) e)=endpointBondMean (siteLift (v g) e.1) (otherLift (v g) e) := by
    obtain ⟨he',ha⟩ := Finset.mem_filter.mp he
    simpa only [physicalBondConstant,if_pos ha] using (rows e he').1
  change ((∑ x∈blockSites owner o, siteAxisBaseline h t (v h) x)+_) +
    ((∑ x∈blockSites owner o, sitePotential h t (v h) x (b x).toReal)+∑ e∈blockSlots owner o,W h b e) = _
  exact congrArg₂ (·+·)
    (congrArg₂ (·+·) (Finset.sum_congr rfl fun x hx => (sites x hx).1) (Finset.sum_congr rfl live))
    (congrArg₂ (·+·) (Finset.sum_congr rfl fun x hx => (sites x hx).2)
      (Finset.sum_congr rfl fun e he => (rows e he).2))

end
end RFHeisenberg.Collar
