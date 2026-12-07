import RFHeisenberg.LatticeBoxPaths

namespace RFHeisenberg.Chaining
open Block SimpleGraph
variable {d : ℕ}

theorem induce_reach {α : Type*} {G : SimpleGraph α} (S : Set α)
    {x y : α} (w : G.Walk x y) (h : ∀ z∈w.support, z∈S) (hx : x∈S) (hy : y∈S) :
    (G.induce S).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction w with
  | nil => exact .rfl
  | @cons x z y hxz p ih =>
    have hs : ∀ t∈p.support, t∈S := fun t ht => h t (List.mem_cons_of_mem _ ht)
    have hz := hs z p.start_mem_support
    exact (Adj.reachable (G:=G.induce S) (u:=⟨x,hx⟩) (v:=⟨z,hz⟩) hxz).trans (ih hs hz hy)

/-- Endpoints of a coordinate box contained in an induced set can be joined
by single-coordinate lattice steps inside the set. -/
theorem box_reachable (S : Set (LatticePoint d)) (x y : S)
    (h : ∀ v : LatticePoint d, (∀ i, min (x.val i) (y.val i) ≤ v i ∧
      v i ≤ max (x.val i) (y.val i)) → v∈S) : ((latticeGraph d).induce S).Reachable x y := by
  obtain ⟨p,hp⟩ := exists_lattice_box_walk x.val y.val
  exact induce_reach S p (fun z hz => h z (hp z hz)) x.property y.property

end RFHeisenberg.Chaining
