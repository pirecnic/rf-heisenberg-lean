import RFHeisenberg.FaceOverlap
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # A closed tour through a finite connected lattice set

While some vertex remains unvisited, connectivity gives an edge crossing from
the visited set to its complement. Inserting an out-and-back detour along that
edge adds one visited vertex and two steps to the tour.
-/

namespace RFHeisenberg.Chaining

open SimpleGraph RFHeisenberg.Block

variable {V : Type*} {G : SimpleGraph V}

private theorem walk_crosses_set (s : Set V) {a b : V} (w : G.Walk a b)
    (ha : a ∈ s) (hb : b ∉ s) : ∃ x ∈ s, ∃ y ∉ s, G.Adj x y := by
  induction w with
  | nil => exact (hb ha).elim
  | @cons a c b hac w ih =>
    by_cases hc : c ∈ s
    · exact ih hc hb
    · exact ⟨a, ha, c, hc, hac⟩

private theorem insert_detour {root x y : V} (p : G.Walk root root)
    (hx : x ∈ p.support) (hxy : G.Adj x y) : ∃ p' : G.Walk root root,
    p'.length = p.length + 2 ∧ ∀ z, z ∈ p'.support ↔ z = y ∨ z ∈ p.support := by
  obtain ⟨before, after, rfl⟩ := Walk.mem_support_iff_exists_append.mp hx
  refine ⟨before.append (.cons hxy (.cons hxy.symm after)), ?_, ?_⟩
  · simp only [Walk.length_append, Walk.length_cons]
    omega
  · intro z
    simp only [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons]
    have h := after.start_mem_support
    aesop

/-- A connected graph on `n` vertices admits a closed walk from any specified
root visiting every vertex in exactly `2*(n-1)` steps. -/
theorem exists_spanning_closed_walk [Fintype V] (hG : G.Connected) (root : V) :
    ∃ p : G.Walk root root, p.length = 2 * (Fintype.card V - 1) ∧ ∀ x, x ∈ p.support := by
  classical
  letI : Nonempty V := ⟨root⟩
  have grow (k : ℕ) (hk : k + 1 ≤ Fintype.card V) : ∃ p : G.Walk root root,
      p.support.toFinset.card = k + 1 ∧ p.length = 2*k := by
    induction k with
    | zero => exact ⟨.nil, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨p, hcard, hlen⟩ := ih (by omega)
      have hout : ∃ b, b ∉ p.support := by
        by_contra! hall
        have heq : p.support.toFinset = Finset.univ := Finset.eq_univ_of_forall (by simpa using hall)
        rw [heq, Finset.card_univ] at hcard
        omega
      obtain ⟨b, hb⟩ := hout
      obtain ⟨w⟩ := hG root b
      obtain ⟨x, hx, y, hy, hxy⟩ := walk_crosses_set {z | z ∈ p.support} w p.start_mem_support hb
      obtain ⟨p', hl', hm'⟩ := insert_detour p hx hxy
      have heq : p'.support.toFinset = insert y p.support.toFinset := by
        ext z
        simpa only [List.mem_toFinset, Finset.mem_insert] using hm' z
      refine ⟨p', ?_, by omega⟩
      have hy' : y ∉ p.support.toFinset := fun h => hy (List.mem_toFinset.mp h)
      rw [heq, Finset.card_insert_of_notMem hy', hcard]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  obtain ⟨p, hc, hl⟩ := grow (Fintype.card V - 1) (by omega)
  refine ⟨p, hl, fun x => List.mem_toFinset.mp ?_⟩
  have huniv : p.support.toFinset = Finset.univ := p.support.toFinset.card_eq_iff_eq_univ.mp (by omega)
  simp [huniv]

/-- Two lattice sites are adjacent exactly when they are endpoints of a
positive coordinate bond, in either order. -/
def latticeGraph (d : ℕ) : SimpleGraph (LatticePoint d) where
  Adj x y := ∃ i : Fin d, y = bondTip (x,i) ∨ x = bondTip (y,i)
  symm := fun _ _ ⟨i, hi⟩ => ⟨i, hi.symm⟩
  loopless := by
    rintro x ⟨i, hi⟩
    have heq := congrFun (or_self_iff.mp hi) i
    simp [bondTip_apply] at heq

/-- The tour from the origin stays entirely in `sites` and visits every member.
Connectivity is that of the nearest-neighbor graph induced on the site set. -/
theorem exists_connected_lattice_tour {d : ℕ} (sites : Finset (LatticePoint d))
    (h0 : 0 ∈ sites) (hconn : ((latticeGraph d).induce (sites : Set _)).Connected) :
    ∃ p : (latticeGraph d).Walk 0 0,
      p.support.toFinset = sites ∧ p.length = 2 * (sites.card - 1) := by
  classical
  obtain ⟨p, hlen, hall⟩ := exists_spanning_closed_walk hconn ⟨0, h0⟩
  let incl := (SimpleGraph.Embedding.induce (G := latticeGraph d) (sites : Set _)).toHom
  refine ⟨p.map incl, ?_, ?_⟩
  · ext x
    simp only [List.mem_toFinset, Walk.support_map, List.mem_map]
    constructor
    · rintro ⟨v, _, rfl⟩
      exact v.property
    · intro hx
      exact ⟨⟨x,hx⟩, hall _, rfl⟩
  · simpa using hlen

end RFHeisenberg.Chaining
