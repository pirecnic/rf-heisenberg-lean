import RFHeisenberg.SeedBoundaryEnclosure
import RFHeisenberg.SeedComponentTrial

/-! An observed site with the wrong good-block axis is enclosed by one actual seed cluster. -/
namespace RFHeisenberg.Collar
open Chaining Seed SimpleGraph
noncomputable section
variable {d : ℕ}

def enclosesSite (S : Finset (Cell d)) (x : Cell d) : Prop :=
  x∈S ∨ ∃ h : x∉S, ((((latticeGraph d).induce (S:Set _)ᶜ).connectedComponentMk ⟨x,h⟩).supp).Finite

theorem enclosesSite_mono {S T : Finset (Cell d)} (hST : S⊆T) {x : Cell d}
    (hx : enclosesSite S x) : enclosesSite T x := by
  classical
  by_cases h : x∈T
  · exact Or.inl h
  obtain hS|⟨hs,hfin⟩ := hx
  · exact (h (hST hS)).elim
  refine Or.inr ⟨h,?_⟩
  let incl := (latticeGraph d).induceHomOfLE (show (T:Set (Cell d))ᶜ ⊆ (S:Set (Cell d))ᶜ from
    fun y hy hh => hy (hST hh))
  apply (hfin.preimage incl.injective.injOn).subset
  intro y hy
  exact ConnectedComponent.sound ((ConnectedComponent.exact hy).map incl.toHom)

/-- A globally labeled good site with a nonzero label determines an enclosing
single seed component. Outside the finite physical rectangle the label is zero.
Only nearest-neighbor agreement on pairs of good blocks is needed here. -/
theorem wrong_label_seed_cluster {L : Type*} (zero : L) (hd : 2≤d)
    (I Q : Finset (Cell d)) (label : Cell d → L)
    (hout : ∀ v∉I, label v=zero)
    (hloc : ∀ x y, (latticeGraph d).Adj x y → x∉Q → y∉Q → label x=label y)
    (x : Cell d) (hobs : x∈Q ∨ label x≠zero) (k : ℕ) :
    ∃ s : (Q:Set (Cell d)), enclosesSite (seedCluster k Q s) x := by
  classical
  by_cases hx : x∈Q
  · let s : (Q:Set (Cell d)) := ⟨x,hx⟩
    exact ⟨s,Or.inl (seedCluster_properties k Q s).1⟩
  have hbad := hobs.resolve_left hx
  let G := (latticeGraph d).induce (Q:Set (Cell d))ᶜ
  let good := G.connectedComponentMk ⟨x,hx⟩
  let T := I.filter (fun y => y∈componentSide (latticeGraph d) (Q:Set (Cell d)) good)
  have hconst (y) (hy : y∈componentSide (latticeGraph d) (Q:Set (Cell d)) good) : label y=label x := by
    obtain ⟨hyQ,hyC⟩ := hy
    obtain ⟨w⟩ := ConnectedComponent.exact hyC
    have hc {u v : ↥((Q:Set (Cell d))ᶜ)} (p : G.Walk u v) : label u.val=label v.val := by
      induction p with
      | nil => rfl
      | @cons u v _ h _ ih => exact (hloc u.val v.val h u.property v.property).trans ih
    exact hc w
  have heq : (T:Set (Cell d))=componentSide (latticeGraph d) (Q:Set (Cell d)) good := by
    ext y
    change y∈T ↔ _
    constructor
    · exact fun hy => (Finset.mem_filter.mp hy).2
    · intro hy
      have hyI : y∈I := by
        by_contra hn
        exact hbad ((hconst y hy).symm.trans (hout y hn))
      exact Finset.mem_filter.mpr ⟨hyI,hy⟩
  have hxT : x∈T := by change x∈(T:Set (Cell d)); rw [heq]; exact ⟨hx,rfl⟩
  have hT : ((latticeGraph d).induce (T:Set (Cell d))).Connected :=
    { preconnected := heq ▸ (side_preconnected good), nonempty := ⟨⟨x,hxT⟩⟩ }
  obtain ⟨C,hC,_⟩ := existsUnique_infinite_lattice_component hd T
  let B := sideBoundary (d:=d) (T:Set (Cell d)) C
  have hQ (y) (hy : y∈B) : y∈Q := by
    obtain ⟨hD,u,hu,huy⟩ := hy
    by_contra hn
    have hu' := heq ▸ hu
    have hmem := side_adjacent hu' hn huy
    exact side_outside hD (heq ▸ hmem)
  obtain ⟨y,hy⟩ := side_boundary_nonempty (T:Set (Cell d)) ⟨x,hxT⟩ C
  let s : (Q:Set (Cell d)) := ⟨y,hQ y hy⟩
  let S := seedCluster k Q s
  obtain ⟨hs,_,_,hclose⟩ := seedCluster_properties k Q s
  have hB : B⊆(S:Set (Cell d)) := by
    intro z hz
    obtain ⟨p⟩ := side_boundary_preconnected (T:Set (Cell d)) hT C ⟨y,hy⟩ ⟨z,hz⟩
    have move {u v : B} (q : ((starGraph d).induce B).Walk u v) (hu : u.val∈S) : v.val∈S := by
      induction q with
      | nil => exact hu
      | @cons u v w hh q ih =>
        apply ih (hclose u.val hu v.val (hQ v.val v.property) _)
        apply (mem_cube ..).2
        intro i
        have hi := (show (starGraph d).Adj u.val v.val from hh).2 i
        push_cast
        omega
    exact move p hs
  exact ⟨s,exterior_boundary_encloses hd T S C hC hB x hxT⟩

end
end RFHeisenberg.Collar
