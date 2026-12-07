import RFHeisenberg.ConnectedTour

/-! Both sides of a complementary component of a connected set are connected. -/
namespace RFHeisenberg.Chaining
open SimpleGraph
variable {V : Type*} (G : SimpleGraph V) (T : Set V)

/-- The vertices of a complementary component viewed in the ambient graph. -/
def componentSide (C : (G.induce Tᶜ).ConnectedComponent) : Set V :=
  {x | ∃ hx : x ∉ T, (G.induce Tᶜ).connectedComponentMk ⟨x,hx⟩=C}

variable {G T} {C : (G.induce Tᶜ).ConnectedComponent}

theorem side_outside {x : V} (hx : x ∈ componentSide G T C) : x ∉ T := hx.choose

theorem side_adjacent {x y : V} (hx : x ∈ componentSide G T C) (hy : y ∉ T)
    (h : G.Adj x y) : y ∈ componentSide G T C := by
  obtain ⟨hxT,hxC⟩ := hx
  exact ⟨hy,(ConnectedComponent.connectedComponentMk_eq_of_adj
    (show (G.induce Tᶜ).Adj ⟨y,hy⟩ ⟨x,hxT⟩ from h.symm)).trans hxC⟩

theorem side_preconnected (C : (G.induce Tᶜ).ConnectedComponent) :
    (G.induce (componentSide G T C)).Preconnected := by
  let D := componentSide G T C
  let m : C.toSimpleGraph →g G.induce D :=
    { toFun := fun v => ⟨v.val.val,v.val.property,v.property⟩, map_rel' := fun h => h }
  rintro ⟨x,⟨hxT,hxC⟩⟩ ⟨y,⟨hyT,hyC⟩⟩
  exact (C.reachable_toSimpleGraph (u:=⟨x,hxT⟩) (v:=⟨y,hyT⟩) hxC hyC).map m

private theorem path_to_core {x a : V} (w : G.Walk x a) (ha : a ∈ T)
    (hx : x ∉ componentSide G T C) :
    ∃ b ∈ T, ∃ hb : b ∉ componentSide G T C,
      (G.induce (componentSide G T C)ᶜ).Reachable ⟨x,hx⟩ ⟨b,hb⟩ := by
  induction w with
  | nil => exact ⟨_,ha,hx,.rfl⟩
  | @cons x y a h w ih =>
    by_cases hT : x ∈ T
    · exact ⟨_,hT,hx,.rfl⟩
    · have hy : y ∉ componentSide G T C := fun hc => hx (side_adjacent hc hT h.symm)
      obtain ⟨b,hbT,hb,hpath⟩ := ih ha hy
      exact ⟨b,hbT,hb,(show (G.induce (componentSide G T C)ᶜ).Adj ⟨x,hx⟩ ⟨y,hy⟩ from h).reachable.trans hpath⟩

theorem compl_side_preconnected (hG : G.Preconnected) (hT : (G.induce T).Connected)
    (C : (G.induce Tᶜ).ConnectedComponent) :
    (G.induce (componentSide G T C)ᶜ).Preconnected := by
  obtain ⟨⟨a,ha⟩⟩ := hT.nonempty
  have hsub : T ⊆ (componentSide G T C)ᶜ := fun _ ht h => side_outside h ht
  let m := (G.induceHomOfLE hsub).toHom
  intro x y
  obtain ⟨b,hbT,hb,hxb⟩ := path_to_core (hG x.val a).some ha x.property
  obtain ⟨c,hcT,hc,hyc⟩ := path_to_core (hG y.val a).some ha y.property
  exact hxb.trans (((hT ⟨b,hbT⟩ ⟨c,hcT⟩).map m).trans hyc.symm)

end RFHeisenberg.Chaining
