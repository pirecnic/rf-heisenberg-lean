import RFHeisenberg.RectangularCollarSurgery

/-! Constructing the rotation on every connected component from compatible prescribed axes. -/

namespace RFHeisenberg.Collar
open Seed KilledWalk
noncomputable section
variable {d : ℕ}

/-- Only bonds on which the comparison requires the rotation to agree join sites.
Both orientations give the same undirected graph. -/
def collarRotationGraph (B : Finset (Block.LatticeBond d)) (η : Block.LatticePoint d → ℝ) :
    SimpleGraph (Block.LatticePoint d) where
  Adj x y := x≠y ∧ ∃ e ∈ B, 0<max (η e.1) (η (Block.bondTip e)) ∧
    ((x=e.1 ∧ y=Block.bondTip e) ∨ (y=e.1 ∧ x=Block.bondTip e))
  symm := by
    rintro x y ⟨hn,e,he,hpos,hxy⟩
    exact ⟨hn.symm,e,he,hpos,hxy.symm⟩
  loopless := fun x hx => hx.1 rfl

theorem rotationGraph_adj {B : Finset (Block.LatticeBond d)} {η : Block.LatticePoint d → ℝ}
    {e : Block.LatticeBond d} (he : e ∈ B) (hm : 0<max (η e.1) (η (Block.bondTip e))) :
    (collarRotationGraph B η).Adj e.1 (Block.bondTip e) := by
  refine ⟨?_,e,he,hm,Or.inl ⟨rfl,rfl⟩⟩
  intro heq
  have h := congrFun heq e.2
  simp [Block.bondTip_apply] at h

/-- A partial assignment constant on comparable prescribed sites extends to an
assignment constant on full graph components. The default rotation is the identity. -/
theorem exists_component_assignment {X : Type*} (G : SimpleGraph X)
    (prescribed : X → Real.Angle → Prop) (hmem : ∀ x q, prescribed x q → q ∈ fourWells)
    (hcompat : ∀ x y q t, G.Reachable x y → prescribed x q → prescribed y t → q=t) :
    ∃ r : X → Real.Angle, (∀ x, r x ∈ fourWells) ∧
      (∀ x y, G.Reachable x y → r x=r y) ∧ (∀ x q, prescribed x q → r x=q) := by
  classical
  let anchors (c : G.ConnectedComponent) (v : Real.Angle) :=
    ∃ x, G.connectedComponentMk x=c ∧ prescribed x v
  let color (c : G.ConnectedComponent) : Real.Angle := if h : ∃ v, anchors c v then h.choose else 0
  have hz : (0:Real.Angle) ∈ fourWells := ⟨0,by simp⟩
  refine ⟨fun x => color (G.connectedComponentMk x),?_,?_,?_⟩
  · intro x
    change color (G.connectedComponentMk x) ∈ fourWells
    dsimp only [color]
    split
    next h =>
      obtain ⟨z,_,hz⟩ := h.choose_spec
      exact hmem z _ hz
    next => exact hz
  · intro x y hr
    exact congrArg color (Quot.sound hr)
  · intro x q hq
    have h : ∃ v, anchors (G.connectedComponentMk x) v := ⟨q,x,rfl,hq⟩
    change color (G.connectedComponentMk x)=q
    rw [show color (G.connectedComponentMk x) = h.choose from dif_pos h]
    obtain ⟨z,hz,hval⟩ := h.choose_spec
    exact hcompat z x _ _ (SimpleGraph.ConnectedComponent.exact hz) hval hq

theorem difference_of_axes {p q : Real.Angle} (hp : p ∈ fourWells) (hq : q ∈ fourWells) :
    p-q ∈ fourWells := by
  have hc : IsClosed fourWells := (Set.finite_range _).isClosed
  have hn : fourWells.Nonempty := ⟨p,hp⟩
  apply (hc.mem_iff_infDist_zero hn).mpr
  have h := infDist_add_axis (p-q) q hq
  simpa [Metric.infDist_zero_of_mem hp] using h.symm

/-- The rotation constraints are imposed only on the physical exterior and on the
charged sites in the selected blocks. Reachability compatibility constructs the
rotation also through uncharged sites and the interiors of finite holes. -/
theorem exists_collar_component_map {N w : ℕ} (B : Finset (Block.LatticeBond d))
    (η : Block.LatticePoint d → ℝ) (S : Finset (Block.LatticePoint d))
    (p : Real.Angle) (hp : p ∈ fourWells)
    (axes : Wall.Cell d N w → Real.Angle) (ha : ∀ j, axes j ∈ fourWells) :
    let fixed := fun z q => (z ∉ Set.range (gridSite (d:=d) (N:=N)) ∧ q=0) ∨
      ∃ (j : Wall.Cell d N w) (k : Wall.Shape j), z=gridSite (Wall.embed j k) ∧ z ∈ S ∧ q=p-axes j
    (∀ x y q t, (collarRotationGraph B η).Reachable x y → fixed x q → fixed y t → q=t) →
    ∃ r : Block.LatticePoint d → Real.Angle,
      (∀ z, r z ∈ fourWells) ∧
      (∀ z ∉ Set.range (gridSite (d:=d) (N:=N)), r z=0) ∧
      (∀ e ∈ B, 0<max (η e.1) (η (Block.bondTip e)) → r e.1=r (Block.bondTip e)) ∧
      (∀ (j : Wall.Cell d N w) (k : Wall.Shape j), gridSite (Wall.embed j k) ∈ S →
        r (gridSite (Wall.embed j k))=p-axes j) := by
  intro fixed hcompat
  have hmem (z q) (h : fixed z q) : q ∈ fourWells := by
    rcases h with ⟨_,rfl⟩|⟨j,_,_,_,rfl⟩
    · exact ⟨0,by simp⟩
    · exact difference_of_axes hp (ha j)
  obtain ⟨r,hr,hreach,hfix⟩ := exists_component_assignment (collarRotationGraph B η)
    fixed hmem hcompat
  exact ⟨r,hr,(fun z hz => hfix z 0 (Or.inl ⟨hz,rfl⟩)),
    (fun e he hm => hreach _ _ (rotationGraph_adj he hm).reachable),
    (fun j k hk => hfix _ _ (Or.inr ⟨j,k,rfl,hk,rfl⟩))⟩

/-- Both the rotation and the actual configuration are constructed from compatible
prescribed axes and the pinned trace, with the full W.4 annular gain. -/
theorem component_collar_surgery (d : ℕ) :
    ∃ K : ℝ, 0<K ∧ ∀ {N w : ℕ} (hw : 2≤w) (hN : w≤N) (a : Config d N)
      (P : Finset (Cell d)) (hP : P.Nonempty) (hp : P ⊆ rectIndex d N w) (j : ℕ),
    let o := rectOwner (d:=d) (by omega : 0<w) hN
    let I := rectIndex d N w
    let U := tube I P (j+20)
    let η := collarWeight (ownedSites o (tube I P (j+8))) w
    let B := ownedBonds o U
    let E := collarTransitionEdges B η
    let S := (E.image Prod.fst ∪ E.image Block.bondTip) ∪
      (ownedSites o U).filter (fun z => 0<η z ∧ η z<1)
    let D := fun z : Config d N => labelCost z w o (fun e => o e.1)
    ∃ axes : Wall.Cell d N w → Real.Angle, (∀ t, axes t ∈ fourWells) ∧
      (∀ t, (w:ℝ)⁻¹^2*(∑ k : Wall.Shape t, dist (a (Wall.embed t k)) (axes t)^2) ≤
        (32*(d:ℝ)+2)*D a (blockIndex t)) ∧
      ∀ (p : Real.Angle), p ∈ fourWells →
      let fixed := fun z q => (z ∉ Set.range (gridSite (d:=d) (N:=N)) ∧ q=0) ∨
        ∃ (t : Wall.Cell d N w) (k : Wall.Shape t), z=gridSite (Wall.embed t k) ∧ z ∈ S ∧ q=p-axes t
      (∀ x y q t, (collarRotationGraph B η).Reachable x y → fixed x q → fixed y t → q=t) →
      (∀ z ∉ Set.range (gridSite (d:=d) (N:=N)), η z=1 ∨ p=0) →
      ∃ (r : Block.LatticePoint d → Real.Angle) (b : Config d N),
        (∀ z, r z ∈ fourWells) ∧
        (∀ z ∉ Set.range (gridSite (d:=d) (N:=N)), r z=0) ∧
        (∀ e ∈ B, 0<max (η e.1) (η (Block.bondTip e)) → r e.1=r (Block.bondTip e)) ∧
        (∀ z, η z=0 → extendLabel b z=p) ∧
        (∀ z, η z=1 → extendLabel b z=extendLabel a z+r z) ∧
        (∑ c ∈ U, D b c) ≤ K*(1+Real.log w)*
          ((∑ c ∈ tube I P (j+30), D a c)-∑ c ∈ tube I P j, D a c) := by
  obtain ⟨K,hK,h⟩ := rectangular_collar_surgery d
  refine ⟨K,hK,?_⟩
  intro N w hw hN a P hP hp j o I U η B E S D
  obtain ⟨axes,ha,hcost,htrial⟩ := h hw hN a P hP hp j
  refine ⟨axes,ha,hcost,?_⟩
  intro p hp' fixed hcompat hpin
  obtain ⟨r,hr,hout,hb,hm⟩ := exists_collar_component_map B η S p hp' axes ha hcompat
  obtain ⟨b,h₀,h₁,he⟩ := htrial p hp' r hr hout hpin hb hm
  exact ⟨r,b,hr,hout,hb,h₀,h₁,he⟩

end
end RFHeisenberg.Collar
