import RFHeisenberg.ConnectedTour
import RFHeisenberg.FaceTourBudget
import Mathlib.Data.Fin.Tuple.Sort

/-! # Ordering decorated faces by the first visit to their fine anchors

Several faces may have the same anchor. Sorting by the first visit time,
with the original finite index breaking ties, retains every face exactly once.
-/

namespace RFHeisenberg.Chaining

open RFHeisenberg.Block

variable {d : ℕ} {C : Type*}

theorem latticeL1_of_adj {x y : LatticePoint d} (h : (latticeGraph d).Adj x y) :
    latticeL1 y x = 1 := by
  have hstep (a : LatticePoint d) (i : Fin d) : latticeL1 (bondTip (a,i)) a = 1 := by
    unfold latticeL1
    have hcoord (j : Fin d) : ((bondTip (a,i)) j - a j).natAbs = if j = i then 1 else 0 := by
      by_cases hj : j = i <;> simp [bondTip_apply, hj]
    simp [hcoord]
  obtain ⟨i, h | h⟩ := h
  · exact h ▸ hstep x i
  · rw [latticeL1_comm, h]
    exact hstep y i

theorem monotone_prepend_zero {q : ℕ} {f : Fin q → ℕ} (hf : Monotone f) :
    Monotone (Fin.cons (α := fun _ => ℕ) 0 f) := by
  intro i j hij
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
  · simp
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
  · exact ((Fin.succ_pos a).not_ge hij).elim
  · simpa using hf (Fin.succ_le_succ_iff.mp hij)

/-- Enumerate an arbitrary finite set of decorated faces exactly once, with
the ℓ¹ budget from (F.5). The supplied anchors may coincide. -/
theorem exists_face_enumeration_of_walk_anchors
    (F : Finset (LatticeBond d × (C × C))) {endSite : LatticePoint d}
    (p : (latticeGraph d).Walk 0 endSite) {s c n : ℕ} (hs : 0 < s) (hp : p.length ≤ 3*n)
    (anchor : ↥F → LatticePoint d) (hvisit : ∀ f, anchor f ∈ p.support)
    (hclose : ∀ f, latticeL1 (scaleLatticePoint s f.val.1.1) (anchor f) ≤ c*d*s) :
    ∃ v : FaceEnumeration d F.card C, Set.range v = (F : Set _) ∧
      Function.Injective v ∧ faceTourLength v ≤ 2*c*d*F.card + (3*n)/s := by
  classical
  let first (f : ↥F) := (p.takeUntil (anchor f) (hvisit f)).length
  let initial := F.equivFin.symm
  let order := Tuple.sort (first ∘ initial)
  let enum := order.trans initial
  let v : FaceEnumeration d F.card C := fun j => (enum j).val
  let visit (j : Fin F.card) := first (enum j)
  let times := Fin.cons (α := fun _ => ℕ) 0 visit
  have hmono : Monotone visit := Tuple.monotone_sort (first ∘ initial)
  have hbound (j : Fin (F.card+1)) : times j ≤ p.length := by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact Nat.zero_le _
    · exact p.length_takeUntil_le (hvisit (enum k))
  refine ⟨v, ?_, Subtype.val_injective.comp enum.injective, ?_⟩
  · ext f
    constructor
    · rintro ⟨j, rfl⟩
      exact (enum j).property
    · intro hf
      exact ⟨enum.symm ⟨f,hf⟩, congrArg Subtype.val (enum.apply_symm_apply ⟨f,hf⟩)⟩
  · apply faceTourLength_to_integer_budget v hs
    apply faceTourLength_of_ordered_walk v s c n p.length hp p.getVert p.getVert_zero
      (fun k hk => (latticeL1_of_adj (p.adj_getVert_succ hk)).le) times
      (monotone_prepend_zero hmono) (by simp [times]) (hbound _)
    intro j
    change latticeL1 (scaleLatticePoint s (enum j).val.1.1) (p.getVert (first (enum j))) ≤ _
    rw [show p.getVert (first (enum j)) = anchor (enum j) from
      p.getVert_length_takeUntil (hvisit (enum j))]
    exact hclose (enum j)

/-- A connected site set containing the origin supplies the walk for the
ordering. An anchor need only be exhibited somewhere in the site set. -/
theorem exists_face_enumeration_of_connected_anchors
    (F : Finset (LatticeBond d × (C × C))) (sites : Finset (LatticePoint d))
    (h0 : 0 ∈ sites) (hconn : ((latticeGraph d).induce (sites : Set _)).Connected)
    {s c n : ℕ} (hs : 0 < s) (hn : sites.card ≤ n)
    (hanchor : ∀ f ∈ F, ∃ x ∈ sites, latticeL1 (scaleLatticePoint s f.1.1) x ≤ c*d*s) :
    ∃ v : FaceEnumeration d F.card C, Set.range v = (F : Set _) ∧
      Function.Injective v ∧ faceTourLength v ≤ 2*c*d*F.card + (3*n)/s := by
  classical
  obtain ⟨p, hsites, hlen⟩ := exists_connected_lattice_tour sites h0 hconn
  choose a ha hclose using fun f : ↥F => hanchor f.val f.property
  apply exists_face_enumeration_of_walk_anchors F p hs (by omega) a _ hclose
  intro f
  apply List.mem_toFinset.mp
  rw [hsites]
  exact ha f

end RFHeisenberg.Chaining
