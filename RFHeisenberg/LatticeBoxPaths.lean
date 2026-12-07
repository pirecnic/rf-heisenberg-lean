import RFHeisenberg.ConnectedTour
import RFHeisenberg.ActualSeedGeometry

/-! Coordinate-monotone nearest-neighbor walks inside lattice rectangles. -/
namespace RFHeisenberg.Chaining
open Block SimpleGraph
variable {d : ℕ}

def travelDistance (u v : LatticePoint d) := ∑ i, (u i-v i).natAbs

/-- The walk stays in the coordinate intervals determined by its endpoints. -/
theorem exists_shortest_lattice_box_walk (u a : LatticePoint d) :
    ∃ w : (latticeGraph d).Walk u a, w.length=travelDistance u a ∧ ∀ v ∈ w.support, ∀ i,
      min (u i) (a i) ≤ v i ∧ v i ≤ max (u i) (a i) := by
  classical
  by_cases he : u=a
  · subst u
    exact ⟨.nil,by simp [travelDistance],by simp⟩
  · obtain ⟨i,hi⟩ : ∃ i, u i≠a i := Function.ne_iff.mp he
    let z := Function.update u i (if u i<a i then u i+1 else u i-1)
    have hz (k : Fin d) : min (u k) (a k)≤z k ∧ z k≤max (u k) (a k) := by
      by_cases hk : k=i
      · subst k; simp only [z,Function.update_self]; split <;> omega
      · simp [z,hk]
    have hza : (latticeGraph d).Adj u z := by
      refine ⟨i,?_⟩
      by_cases hlt : u i<a i
      · left; funext k
        by_cases hk : k=i <;> simp [z,hlt,bondTip_apply,hk]
      · right; funext k
        by_cases hk : k=i <;> simp [z,hlt,bondTip_apply,hk]
    have hstep : travelDistance z a + 1 = travelDistance u a := by
      unfold travelDistance
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ (fun k => (u k-a k).natAbs) (Finset.mem_univ i)]
      have heq : (∑ k ∈ Finset.univ.erase i, (z k-a k).natAbs)=
          ∑ k ∈ Finset.univ.erase i, (u k-a k).natAbs := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [z,(Finset.mem_erase.mp hk).1]
      rw [heq]
      simp only [z,Function.update_self]
      split <;> omega
    have hdist : travelDistance z a < travelDistance u a := by omega
    obtain ⟨p,hlen,hp⟩ := exists_shortest_lattice_box_walk z a
    refine ⟨.cons hza p,by simpa only [Walk.length_cons,hlen] using hstep,?_⟩
    intro v hv k
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨min_le_left ..,le_max_left ..⟩
    · have hh := hp v hv k
      have hh' := hz k
      omega
termination_by travelDistance u a

theorem exists_lattice_box_walk (u a : LatticePoint d) :
    ∃ w : (latticeGraph d).Walk u a, ∀ v ∈ w.support, ∀ i,
      min (u i) (a i) ≤ v i ∧ v i ≤ max (u i) (a i) := by
  obtain ⟨w,_,h⟩ := exists_shortest_lattice_box_walk u a
  exact ⟨w,h⟩

theorem lattice_preconnected (d : ℕ) : (latticeGraph d).Preconnected := by
  intro x y
  obtain ⟨w,_⟩ := exists_lattice_box_walk x y
  exact ⟨w⟩

theorem exists_walk_in_cube (a x : LatticePoint d) (r : ℕ) (hx : x ∈ Seed.cube a r) :
    ∃ w : (latticeGraph d).Walk x a, ∀ v ∈ w.support, v ∈ Seed.cube a r := by
  obtain ⟨w,hw⟩ := exists_lattice_box_walk x a
  refine ⟨w, fun v hv => (Seed.mem_cube ..).2 (fun i => ?_)⟩
  have h := hw v hv i
  have h' := (Seed.mem_cube ..).1 hx i
  omega

end RFHeisenberg.Chaining
