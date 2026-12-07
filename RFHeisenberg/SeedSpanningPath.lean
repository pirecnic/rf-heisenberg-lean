import RFHeisenberg.RectangularCoreConnected

/-! A connected path through a seed component with a linear bound on its size. -/
namespace RFHeisenberg.Collar
open Block Chaining Seed SimpleGraph
variable {d N w : ℕ}

private theorem half_bridge {u v : Cell d} (hu : u∈rectIndex d N w) (hv : v∈rectIndex d N w)
    (k : ℕ) (hnear : v∈cube u (100*k+100)) :
    ∃ q : (latticeGraph d).Walk u v, q.length≤d*(100*k+100) ∧
      ∀ z∈q.support, z∈rectIndex d N w ∧ (z∈cube u (50*k+52) ∨ z∈cube v (50*k+52)) := by
  let m : Cell d := fun i => (u i+v i)/2
  have hm (i) : min (u i) (v i)≤m i ∧ m i≤max (u i) (v i) := by dsimp [m]; omega
  have bound (i) := (mem_cube ..).1 hnear i
  have hmid (i) : (m i-u i).natAbs≤50*k+50 ∧ (m i-v i).natAbs≤50*k+50 := by
    have := bound i; dsimp [m]; push_cast at *; omega
  obtain ⟨p,hp,ha⟩ := exists_shortest_lattice_box_walk u m
  obtain ⟨q,hq,hb⟩ := exists_shortest_lattice_box_walk m v
  have hlen {x y : Cell d} (h : ∀ i, (x i-y i).natAbs≤50*k+50) :
      travelDistance x y ≤ d*(50*k+50) := by
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans
    simp
  refine ⟨p.append q,?_,?_⟩
  · rw [Walk.length_append,hp,hq]
    have h₁ := hlen (x:=u) (y:=m) (fun i => by have := (hmid i).1; omega)
    have h₂ := hlen (x:=m) (y:=v) (fun i => (hmid i).2)
    calc
      _ ≤ d*(50*k+50)+d*(50*k+50) := Nat.add_le_add h₁ h₂
      _ = _ := by ring
  · intro z hz
    have hi := (mem_rectIndex_iff ..).1 hu
    have hi' := (mem_rectIndex_iff ..).1 hv
    rcases (Walk.mem_support_append_iff p q).mp hz with hz|hz
    · refine ⟨(mem_rectIndex_iff ..).2 (fun i => ?_),Or.inl ((mem_cube ..).2 (fun i => ?_))⟩
      · have := ha z hz i; have := hm i; have := hi i; have := hi' i; omega
      · have := ha z hz i; have := (hmid i).1; push_cast; omega
    · refine ⟨(mem_rectIndex_iff ..).2 (fun i => ?_),Or.inr ((mem_cube ..).2 (fun i => ?_))⟩
      · have := hb z hz i; have := hm i; have := hi i; have := hi' i; omega
      · have := hb z hz i; have := (hmid i).2; push_cast; omega

/-- Long-range seed adjacency for the chosen layer count. -/
def seedRangeGraph (d k : ℕ) : SimpleGraph (Cell d) where
  Adj u v := u≠v ∧ v∈cube u (100*k+100)
  symm := fun u v h => ⟨h.1.symm,(cube_symm u v _).mp h.2⟩
  loopless := fun _ h => h.1 rfl

private theorem expand_seed_walk (k : ℕ) (S : Finset (Cell d)) (hS : S⊆rectIndex d N w)
    {a b : (S:Set (Cell d))} (p : ((seedRangeGraph d k).induce (S:Set _)).Walk a b) :
    ∃ q : (latticeGraph d).Walk a.val b.val, q.length≤d*(100*k+100)*p.length ∧
      (∀ z∈p.support, z.val∈q.support) ∧
      ∀ z∈q.support, z∈rectIndex d N w ∧ ∃ s∈S, z∈cube s (50*k+52) := by
  induction p with
  | @nil a =>
    refine ⟨.nil,by simp,by simp,?_⟩
    intro z hz
    simp only [Walk.support_nil,List.mem_singleton] at hz
    subst z
    exact ⟨hS a.property,a.val,a.property,(mem_cube ..).2 (fun _ => by omega)⟩
  | @cons a c b hac p ih =>
    obtain ⟨q,hq,hvisit,hnear⟩ := ih
    obtain ⟨path,hpath,hgeo⟩ := half_bridge (hS a.property) (hS c.property) k hac.2
    refine ⟨path.append q,?_,?_,?_⟩
    · rw [Walk.length_append,Walk.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact (Walk.mem_support_append_iff path q).mpr (Or.inl path.start_mem_support)
      · exact (Walk.mem_support_append_iff path q).mpr (Or.inr (hvisit z hz))
    · intro z hz
      rcases (Walk.mem_support_append_iff path q).mp hz with hz|hz
      · obtain ⟨hi,hh⟩ := hgeo z hz
        exact ⟨hi,hh.elim (fun h => ⟨_,a.property,h⟩) (fun h => ⟨_,c.property,h⟩)⟩
      · exact hnear z hz

/-- The replacement paths through a connected seed cluster are connected, stay
in the physical rectangle, and use at most a dimensional constant times `(k+1)|S|` sites. -/
theorem exists_seed_spanning_path (k : ℕ) (S : Finset (Cell d)) (hS : S⊆rectIndex d N w)
    (hconn : ((seedRangeGraph d k).induce (S:Set _)).Connected) :
    ∃ P : Finset (Cell d), S⊆P ∧ P⊆rectIndex d N w ∧ ((latticeGraph d).induce (P:Set _)).Connected ∧
      P.card≤(200*d+1)*(k+1)*S.card ∧ ∀ p∈P, ∃ s∈S, p∈cube s (50*k+52) := by
  classical
  obtain ⟨a⟩ := hconn.nonempty
  obtain ⟨tour,hlen,hvisit⟩ := exists_spanning_closed_walk hconn a
  obtain ⟨q,hq,hinc,hnear⟩ := expand_seed_walk k S hS tour
  let P := q.support.toFinset
  have hne : S.Nonempty := ⟨a.val,a.property⟩
  have hcard : Fintype.card (S:Set (Cell d))=S.card := Fintype.card_coe _
  have hlen' : q.length≤ d*(100*k+100)*(2*S.card) := by
    apply hq.trans
    apply Nat.mul_le_mul_left
    rw [hlen,hcard]
    omega
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · intro s hs
    exact List.mem_toFinset.mpr (hinc ⟨s,hs⟩ (hvisit _))
  · intro z hz
    exact (hnear z (List.mem_toFinset.mp hz)).1
  · let m := (latticeGraph d).induce (P:Set (Cell d))
    let root : (P:Set (Cell d)) := ⟨a.val,List.mem_toFinset.mpr q.start_mem_support⟩
    have reach (x : (P:Set (Cell d))) : m.Reachable root x := by
      obtain ⟨l,r,hlr⟩ := Walk.mem_support_iff_exists_append.mp (List.mem_toFinset.mp x.property)
      apply induce_reach (P:Set (Cell d)) l _ root.property x.property
      intro z hz
      exact List.mem_toFinset.mpr (hlr ▸ (Walk.mem_support_append_iff l r).mpr (Or.inl hz))
    exact { preconnected := fun u v => (reach u).symm.trans (reach v), nonempty := ⟨root⟩ }
  · apply (List.toFinset_card_le q.support).trans
    rw [Walk.length_support]
    calc
      _ ≤ d*(100*k+100)*(2*S.card)+1 := by omega
      _ ≤ d*(100*k+100)*(2*S.card)+(k+1)*S.card := by
        have := Finset.card_pos.mpr hne
        exact Nat.add_le_add_left (Nat.mul_pos (by omega) this) _
      _ = _ := by ring
  · intro z hz
    exact (hnear z (List.mem_toFinset.mp hz)).2

end RFHeisenberg.Collar
