import RFHeisenberg.PhysicalFaceRotation
import RFHeisenberg.PhysicalFaceAllocation

/-! Locality and common-rotation covariance of the redistributed face current.
Every side of a face sharing a bond is based within two steps of that bond. -/
namespace RFHeisenberg.Wall
open Real Function KilledWalk
noncomputable section
variable {d N : ℕ}

private theorem sideRadius {x y : Site d N} {i : Fin d × Bool} (h : sideEnd x i=some y) :
    responseRadius x y≤1 ∧ responseRadius y x≤1 := by
  cases i with | mk j b =>
    cases b <;> simp_all [sideEnd]
    exact readRadius_adjacent h

theorem face_slot_radius (F : RelativeFace d N) (i : Fin 4) (e : PinnedEdgeSlot d N)
    (he : faceSlot F i=some e) : responseRadius e.1 F.1.1≤1 ∧ responseRadius F.1.1 e.1≤1 := by
  fin_cases i
  · simp [faceSlot] at he
    subst e;simp [readRadius_self]
  · cases hs : sideEnd F.1.1 F.1.2.1 with
    | none => simp [faceSlot,hs] at he
    | some y =>
      simp [faceSlot,hs] at he
      subst e; exact (sideRadius hs).symm
  · cases hs : sideEnd F.1.1 F.1.2.2 with
    | none => simp [faceSlot,hs] at he
    | some y =>
      simp [faceSlot,hs] at he
      subst e; exact (sideRadius hs).symm
  · simp [faceSlot] at he
    subst e;simp [readRadius_self]

private theorem signed_slot (F : RelativeFace d N) (i : Fin 4) (u : PinnedEdgeSlot d N → ℝ) :
    faceEdges u F i=(if i<2 then 1 else -1)*(faceSlot F i).elim 0 u := by
  fin_cases i <;> cases h : sideEnd F.1.1 F.1.2.1 <;> cases k : sideEnd F.1.1 F.1.2.2 <;>
    simp [faceEdges,faceSlot,sideRead,h,k]

/-- To compare a redistributed bond it suffices to compare the field on one
read radius plus one step and the signed principal bonds in a two-step
stencil. This permits all four corners of a square to cross an angular cut. -/
theorem allocatedFlux_quarter_reads (μ t : ℝ) (r k : ℕ) (g h : Field d N) (a b : Config d N)
    (e : PinnedEdgeSlot d N)
    (hr : ∀ z, responseRadius e.1 z≤r+1 → h z=(quarterSpinField^[k]) g z)
    (hb : ∀ j : PinnedEdgeSlot d N, responseRadius e.1 j.1≤2 → Seed.labelBond b j=Seed.labelBond a j) :
    allocatedFlux b t (fun F : RelativeFace d N => localFacePotential μ F F.1.1 r h) e =
      allocatedFlux a t (fun F : RelativeFace d N => localFacePotential μ F F.1.1 r g) e := by
  unfold allocatedFlux
  apply Finset.sum_congr rfl
  intro F _
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : faceSlot F i=some e
  · simp only [hi,if_true]
    have near := (face_slot_radius F i e hi).1
    have H := localFacePotential_quarter_reads μ F F.1.1 r k g h (fun y hy => hr y (by
      have := responseRadius_triangle e.1 F.1.1 y; omega))
    have hE : faceEdges (Seed.labelBond b) F=faceEdges (Seed.labelBond a) F := by
      funext j
      rw [signed_slot F j,signed_slot F j]
      cases hj : faceSlot F j with
      | none => rfl
      | some v =>
        have hv := (face_slot_radius F j v hj).2
        simp only [Option.elim_some,hb v (by have := responseRadius_triangle e.1 F.1.1 v.1;omega)]
    have hC : relativeCurl (Seed.labelBond b) F=relativeCurl (Seed.labelBond a) F := by
      rw [←sum_faceEdges,←sum_faceEdges,hE]
    rw [H]
    unfold facePortion
    rw [hE,hC]
    congr 1
    change (∑ j, faceEdges (Seed.labelBond b) F j ^ 2) = ∑ j, faceEdges (Seed.labelBond a) F j ^ 2
    rw [hE]
  · simp only [if_neg hi]

end
end RFHeisenberg.Wall
