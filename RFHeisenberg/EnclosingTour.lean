import RFHeisenberg.ConnectedTour

/-! # Reaching a connected contour enclosing the origin

If the origin belongs to a finite component of the complement, both coordinate
rays meet the contour. Their separation along that coordinate is bounded by
the length of a simple path within the contour. This pays for the initial walk
from the origin before touring the contour itself.
-/

namespace RFHeisenberg.Chaining

open SimpleGraph RFHeisenberg.Block

variable {d : ℕ}

/-- The support contains the origin or encloses it in a finite nearest-neighbor
component of its complement. -/
def AnchoredSupport (S : Finset (LatticePoint d)) : Prop :=
  0 ∈ S ∨ ∃ h0 : 0 ∉ S,
    ((((latticeGraph d).induce (S : Set (LatticePoint d))ᶜ).connectedComponentMk
      ⟨0,h0⟩).supp).Finite

def axisRay (i : Fin d) (pos : Bool) (n : ℕ) : LatticePoint d :=
  fun j => if j = i then (if pos then (n : ℤ) else -(n : ℤ)) else 0

private theorem ray_zero (i : Fin d) (pos : Bool) : axisRay i pos 0 = 0 := by
  funext j
  simp [axisRay]

theorem ray_adj (i : Fin d) (pos : Bool) (n : ℕ) :
    (latticeGraph d).Adj (axisRay i pos n) (axisRay i pos (n+1)) := by
  refine ⟨i, ?_⟩
  cases pos
  · right
    funext j
    by_cases hj : j = i <;> simp [axisRay, bondTip_apply, hj]
  · left
    funext j
    by_cases hj : j = i <;> simp [axisRay, bondTip_apply, hj]

theorem ray_hits (S : Finset (LatticePoint d)) (h0 : 0 ∉ S)
    (hfin : ((((latticeGraph d).induce (S : Set (LatticePoint d))ᶜ).connectedComponentMk
      ⟨0,h0⟩).supp).Finite) (i : Fin d) (pos : Bool) : ∃ k, axisRay i pos k ∈ S := by
  classical
  by_contra! hmiss
  let outside := (latticeGraph d).induce (S : Set (LatticePoint d))ᶜ
  let r (k : ℕ) : ↥((S : Set (LatticePoint d))ᶜ) := ⟨axisRay i pos k, hmiss k⟩
  let origin : ↥((S : Set (LatticePoint d))ᶜ) := ⟨0,h0⟩
  have hinj : Function.Injective r := by
    intro k l h
    have hi := congrArg (fun x : ↥((S : Set (LatticePoint d))ᶜ) => x.val i) h
    cases pos <;> simpa [r,axisRay] using hi
  have reachable (k : ℕ) : outside.Reachable origin (r k) := by
    induction k with
    | zero =>
      have h : r 0 = origin := Subtype.ext (ray_zero i pos)
      rw [h]
    | succ k ih =>
      have hn : outside.Adj (r k) (r (k+1)) := ray_adj i pos k
      exact ih.trans hn.reachable
  apply Set.infinite_range_of_injective hinj
  apply hfin.subset
  rintro _ ⟨k, rfl⟩
  exact ConnectedComponent.sound (reachable k).symm

private theorem coord_diff_le_length {a b : LatticePoint d} (p : (latticeGraph d).Walk a b)
    (i : Fin d) : b i - a i ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons a v b hav w ih =>
    have hstep : v i - a i ≤ 1 := by
      obtain ⟨j, h | h⟩ := hav
      · rw [h, bondTip_apply]
        by_cases hi : i = j <;> simp [hi]
      · rw [h, bondTip_apply]
        by_cases hi : i = j <;> simp [hi]
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

theorem walk_to_ray (i : Fin d) (k : ℕ) :
    ∃ p : (latticeGraph d).Walk 0 (axisRay i true k), p.length = k := by
  induction k with
  | zero => rw [ray_zero]; exact ⟨.nil, rfl⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨p.concat (ray_adj i true k), by simp [hp]⟩

/-- A contour satisfying either anchoring condition is reached from the origin
in fewer than `S.card` steps, then toured in `2*(S.card-1)` more. -/
theorem exists_anchored_lattice_tour (S : Finset (LatticePoint d))
    (hconn : ((latticeGraph d).induce (S : Set _)).Connected) (ha : AnchoredSupport S) :
    ∃ x ∈ S, ∃ p : (latticeGraph d).Walk 0 x, (∀ z ∈ S, z ∈ p.support) ∧ p.length ≤ 3*S.card := by
  classical
  by_cases h0 : 0 ∈ S
  · obtain ⟨p, hp, hl⟩ := exists_connected_lattice_tour S h0 hconn
    exact ⟨0,h0,p,fun z hz => List.mem_toFinset.mp (hp ▸ hz), by omega⟩
  obtain ⟨_, hfin⟩ := ha.resolve_left h0
  have hd : 0 < d := by
    by_contra! hd
    have hd0 : d = 0 := by omega
    subst d
    obtain ⟨x⟩ := hconn.nonempty
    exact h0 (Subsingleton.elim x.val 0 ▸ x.property)
  let i : Fin d := ⟨0,hd⟩
  obtain ⟨k, hk⟩ := ray_hits S h0 hfin i true
  obtain ⟨l, hl⟩ := ray_hits S h0 hfin i false
  let plus : ↥S := ⟨axisRay i true k,hk⟩
  let minus : ↥S := ⟨axisRay i false l,hl⟩
  let incl := (SimpleGraph.Embedding.induce (G := latticeGraph d) (S : Set _)).toHom
  obtain ⟨path,hpath⟩ := (hconn minus plus).exists_isPath
  have hspan := coord_diff_le_length (path.map incl) i
  change axisRay i true k i - axisRay i false l i ≤ ((path.map incl).length : ℤ) at hspan
  simp [axisRay] at hspan
  have hshort : path.length < S.card := by simpa using hpath.length_lt
  have hkshort : k < S.card := by omega
  obtain ⟨approach, hlen⟩ := walk_to_ray i k
  obtain ⟨loop, hloop, hcover⟩ := exists_spanning_closed_walk hconn plus
  have hlo : loop.length = 2 * (S.card - 1) := by simpa using hloop
  refine ⟨plus.val, plus.property, approach.append (loop.map incl), ?_, ?_⟩
  · intro z hz
    rw [Walk.mem_support_append_iff]
    right
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨⟨z,hz⟩, hcover _, rfl⟩
  · simp only [Walk.length_append, Walk.length_map, hlen, hlo]
    omega

end RFHeisenberg.Chaining
