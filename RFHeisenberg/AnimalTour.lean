import RFHeisenberg.EnclosingTour
import RFHeisenberg.OrderedFaces

/-! # The geometric visit budget for marked points in (G.1)

Members of an animal are connected by steps of maximum coordinate length one.
Enclosure of the origin uses the nearest-neighbor complement. Both adjacency
relations enter the proof.
-/

namespace RFHeisenberg.Chaining
open RFHeisenberg.Block SimpleGraph

def starGraph (d : ℕ) : SimpleGraph (LatticePoint d) where
  Adj a b := a ≠ b ∧ ∀ i, (a i-b i).natAbs ≤ 1
  symm := by
    intro a b h
    exact ⟨h.1.symm, fun i => by rw [← Int.natAbs_neg, neg_sub]; exact h.2 i⟩
  loopless := fun x h => h.1 rfl

variable {d : ℕ}

def nearestToStar (d : ℕ) : latticeGraph d →g starGraph d where
  toFun := id
  map_rel' := by
    intro x y h
    refine ⟨h.ne, fun j => ?_⟩
    change (x j-y j).natAbs ≤ 1
    obtain ⟨i, e | e⟩ := h
    · rw [e, bondTip_apply]
      by_cases hj : j = i <;> simp [hj]
    · rw [e, bondTip_apply]
      by_cases hj : j = i <;> simp [hj]

private theorem star_coord_travel {a b : LatticePoint d} (w : (starGraph d).Walk a b) (i : Fin d) :
    b i-a i ≤ (w.length : ℤ) := by
  induction w with
  | nil => simp
  | @cons a z b h tail ih =>
    have hs := h.2 i
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private theorem stars_have_tour (S : Finset (LatticePoint d)) (hd : 0 < d)
    (hconn : ((starGraph d).induce (S : Set _)).Connected) (ha : AnchoredSupport S) :
    ∃ x ∈ S, ∃ w : (starGraph d).Walk 0 x,
      (∀ y ∈ S, y ∈ w.support) ∧ w.length ≤ 3*S.card := by
  classical
  have approach : ∃ x : ↥S, ∃ w : (starGraph d).Walk 0 x.val, w.length ≤ S.card := by
    rcases ha with h0 | ⟨h0,hcomp⟩
    · exact ⟨⟨0,h0⟩,.nil,Nat.zero_le _⟩
    let i : Fin d := ⟨0,hd⟩
    obtain ⟨k,hk⟩ := ray_hits S h0 hcomp i true
    obtain ⟨l,hl⟩ := ray_hits S h0 hcomp i false
    let a : ↥S := ⟨axisRay i true k,hk⟩
    let b : ↥S := ⟨axisRay i false l,hl⟩
    obtain ⟨p,hpath⟩ := (hconn b a).exists_isPath
    let incl := (Embedding.induce (G := starGraph d) (S : Set _)).toHom
    have hspan := star_coord_travel (p.map incl) i
    change axisRay i true k i - axisRay i false l i ≤ ((p.map incl).length : ℤ) at hspan
    simp [axisRay] at hspan
    have hlength : p.length < S.card := by simpa using hpath.length_lt
    obtain ⟨w,hw⟩ := walk_to_ray i k
    exact ⟨a,w.map (nearestToStar d),by simp [hw]; omega⟩
  obtain ⟨x,p,hp⟩ := approach
  obtain ⟨loop,hlen,hcover⟩ := exists_spanning_closed_walk hconn x
  let incl := (Embedding.induce (G := starGraph d) (S : Set _)).toHom
  have hl : loop.length = 2*(S.card-1) := by simpa using hlen
  refine ⟨x,x.property,p.append (loop.map incl), ?_, ?_⟩
  · intro y hy
    rw [Walk.mem_support_append_iff]
    right
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨⟨y,hy⟩, hcover _, rfl⟩
  · simp only [Walk.length_append,Walk.length_map]
    omega

private theorem star_segment_le {a b : LatticePoint d} (w : (starGraph d).Walk a b)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) :
    latticeL1 (w.getVert j) (w.getVert i) ≤ d*(j-i) := by
  induction j, hij using Nat.le_induction with
  | base => simp [latticeL1]
  | succ k hik ih =>
    have hstep := (w.adj_getVert_succ (by omega : k < w.length)).symm
    have hcost : latticeL1 (w.getVert (k+1)) (w.getVert k) ≤ d := by
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hstep.2 j))
    calc
      _ ≤ _ := latticeL1_triangle _ (w.getVert k) _
      _ ≤ d + d*(k-i) := Nat.add_le_add hcost (ih (by omega))
      _ = _ := by rw [show k+1-i=(k-i)+1 by omega, Nat.mul_add]; omega

/-- The first visits to any subset of marked sites yield an injective list
with an integer ℓ¹ budget. The constant 3d also covers the initial approach. -/
theorem marked_animal_enumeration {S marks : Finset (LatticePoint d)} (hd : 0 < d)
    (ha : AnchoredSupport S) (hc : ((starGraph d).induce (S : Set _)).Connected)
    (hsub : marks ⊆ S) :
    ∃ v : Fin marks.card → LatticePoint d, Set.range v = (marks : Set _) ∧
      Function.Injective v ∧ pointTourLength v ≤ 3*d*S.card := by
  classical
  obtain ⟨_,_,p,hvisit,hlen⟩ := stars_have_tour S hd hc ha
  let t (x : ↥marks) := (p.takeUntil x.val (hvisit _ (hsub x.property))).length
  let e := marks.equivFin.symm
  let order := (Tuple.sort (t ∘ e)).trans e
  let v (j : Fin marks.card) := (order j).val
  let τ := Fin.cons (α := fun _ => ℕ) 0 (t ∘ order)
  have hmono : Monotone τ := monotone_prepend_zero (Tuple.monotone_sort (t ∘ e))
  have hτ (k : Fin (marks.card+1)) : τ k ≤ p.length := by
    refine Fin.cases ?_ (fun j => ?_) k
    · exact Nat.zero_le _
    · exact p.length_takeUntil_le _
  have hver (k : Fin (marks.card+1)) :
      Fin.cons (α := fun _ => LatticePoint d) 0 v k = p.getVert (τ k) := by
    refine Fin.cases ?_ (fun j => ?_) k
    · exact p.getVert_zero.symm
    · exact (p.getVert_length_takeUntil _).symm
  refine ⟨v,?_,Subtype.val_injective.comp order.injective,?_⟩
  · ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact (order j).property
    · intro hx
      exact ⟨order.symm ⟨x,hx⟩,congrArg Subtype.val (order.apply_symm_apply ⟨x,hx⟩)⟩
  · rw [pointTourLength_eq]
    simp_rw [hver]
    calc
      _ ≤ ∑ j : Fin marks.card, d*(τ j.succ - τ j.castSucc) :=
        Finset.sum_le_sum (fun j _ => star_segment_le p (hmono (Fin.castSucc_le_succ j)) (hτ _))
      _ = d*(τ (Fin.last marks.card)-τ 0) := by rw [← Finset.mul_sum, ordered_time_sum τ hmono]
      _ ≤ d*p.length := Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans (hτ _))
      _ ≤ d*(3*S.card) := Nat.mul_le_mul_left _ hlen
      _ = _ := by ring

end RFHeisenberg.Chaining
