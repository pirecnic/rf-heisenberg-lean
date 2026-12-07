import RFHeisenberg.CollarCoarseComponents
import RFHeisenberg.RectangularCoreConnected

/-! Far physical stencils lie in the constant-weight region and have one coarse
complementary component, including when a stencil crosses a physical pin. -/

namespace RFHeisenberg.Collar
open Seed KilledWalk
noncomputable section
variable {d N w : ℕ}

/-- The twelve coarse layers between the core and the comparison region leave
a gap strictly greater than ten physical widths throughout the two-width stencil. -/
theorem far_stencil_distance (hw : 0<w) (hN : w≤N) (P : Finset (Cell d))
    (hP : P.Nonempty) (hp : P⊆rectIndex d N w) (j : ℕ) (x : Site d N)
    (hx : rectOwner hw hN x∉tube (rectIndex d N w) P (j+20)) (z : Cell d)
    (hz : z∈cube (gridSite x) (2*w)) :
    10*(w:ℝ)<coreDistance (ownedSites (rectOwner hw hN) (tube (rectIndex d N w) P (j+8))) z := by
  by_contra! hshort
  let A := tube (rectIndex d N w) P (j+8)
  let F := ownedSites (rectOwner hw hN) A
  obtain ⟨v,hv,he⟩ := coreDistance_attained F (rectCore_nonempty hw hN hP hp _) z
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
  have near (i : Fin d) : |gridSite x i-gridSite y i| ≤ (12:ℤ)*w := by
    have h₁ := (mem_cube ..).1 hz i
    have h₂ := dist_le_pi_dist (fun k => (z k:ℝ)) (fun k => (gridSite y k:ℝ)) i
    rw [Real.dist_eq] at h₂
    change |(z i:ℝ)-(gridSite y i:ℝ)| ≤ _ at h₂
    rw [← he] at h₂
    have h : |z i-gridSite y i| ≤ (10:ℤ)*w := by exact_mod_cast h₂.trans hshort
    have := abs_le.mp h
    rw [abs_le]
    push_cast at h₁
    omega
  have h := tube_near (Finset.mem_filter.mp hy).2 (rectOwner_mem hw hN x)
    (rectOwner_near hw hN x y 12 near)
  exact hx (by simpa only [Nat.add_assoc] using h)

private theorem outside_of_gap (hw : 0<w) (hN : w≤N) (A : Finset (Cell d))
    (hA : A⊆rectIndex d N w) (z : Cell d)
    (hgap : 0<coreDistance (ownedSites (rectOwner hw hN) A) z) : globalOwner N w z∉A := by
  intro hm
  have hindex := (mem_rectIndex_iff _).1 (hA hm)
  have hz (i) : 0≤z i ∧ z i<(N:ℤ) := by
    have hi := hindex i
    by_cases hl : z i<0
    · simp only [globalOwner,if_pos hl] at hi
      omega
    · by_cases hu : (N:ℤ)≤z i
      · simp only [globalOwner,if_neg hl,if_pos hu] at hi
        omega
      · omega
  let y : Site d N := fun i => ⟨(z i).toNat,by have := hz i; omega⟩
  have he : gridSite y=z := funext (fun i => Int.toNat_of_nonneg (hz i).1)
  rw [← he,globalOwner_gridSite hw hN] at hm
  have hmem : z∈ownedSites (rectOwner hw hN) A :=
    Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,he⟩
  rw [coreDistance_zero _ hmem] at hgap
  exact lt_irrefl _ hgap

private theorem component_step {A : Finset (Cell d)} (hw : 0<w) (hN : w≤N)
    {z v : Cell d} (hz : globalOwner N w z∉A) (hv : globalOwner N w v∉A)
    (h : (Chaining.latticeGraph d).Adj z v) :
    (CoarseComplement A).connectedComponentMk ⟨_,hz⟩ =
      (CoarseComplement A).connectedComponentMk ⟨_,hv⟩ := by
  have bond (e : Block.LatticeBond d) (hb : globalOwner N w e.1∉A)
      (ht : globalOwner N w (Block.bondTip e)∉A) :
      (CoarseComplement A).connectedComponentMk ⟨_,hb⟩ =
        (CoarseComplement A).connectedComponentMk ⟨_,ht⟩ := by
    rcases globalOwner_bond hw hN e with he|he
    · exact congrArg _ (Subtype.ext he.symm)
    · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (show (CoarseComplement A).Adj ⟨_,hb⟩ ⟨_,ht⟩ from he)
  obtain ⟨i,rfl|rfl⟩ := h
  · exact bond (z,i) hz hv
  · exact (bond (v,i) hv hz).symm

private theorem constant_on_walk {α β : Type*} {G : SimpleGraph α} (f : α → β)
    (hf : ∀ a b, G.Adj a b → f a=f b) {a b : α} (p : G.Walk a b) : f a=f b := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hf _ _ h).trans ih

/-- All lattice sites within two widths of the far physical owner have weight
one and belong to a single coarse complementary component. -/
theorem far_stencil_component (hw : 0<w) (hN : w≤N) (P : Finset (Cell d))
    (hP : P.Nonempty) (hp : P⊆rectIndex d N w) (j : ℕ) (x : Site d N)
    (hx : rectOwner hw hN x∉tube (rectIndex d N w) P (j+20)) :
    let A := tube (rectIndex d N w) P (j+8)
    let F := ownedSites (rectOwner hw hN) A
    ∃ c : (CoarseComplement A).ConnectedComponent, ∀ z∈cube (gridSite x) (2*w),
      collarWeight F w z=1 ∧ ∃ hz : globalOwner N w z∉A,
        (CoarseComplement A).connectedComponentMk ⟨_,hz⟩=c := by
  intro A F
  let B := cube (gridSite x) (2*w)
  let S := (B : Set (Cell d))
  have hgap (z : S) : 10*(w:ℝ)<coreDistance F z.val := far_stencil_distance hw hN P hP hp j x hx z.val z.property
  have hwR := (Nat.cast_pos (α:=ℝ)).mpr hw
  have hout (z : S) : globalOwner N w z.val∉A := outside_of_gap hw hN A
    (fun _ h => (mem_tube.mp h).1) z.val (by linarith only [hwR,hgap z])
  let comp (z : S) := (CoarseComplement A).connectedComponentMk ⟨_,hout z⟩
  let center : S := ⟨gridSite x,(mem_cube ..).2 (fun i => by omega)⟩
  refine ⟨comp center,?_⟩
  intro z hz
  let v : S := ⟨z,hz⟩
  refine ⟨collarWeight_one _ hwR (by have := hgap v; change 10*(w:ℝ)<coreDistance F z at this; linarith),
    hout v,?_⟩
  have reach : ((Chaining.latticeGraph d).induce S).Reachable v center := by
    apply Chaining.box_reachable
    intro t ht
    apply (mem_cube ..).2
    intro i
    have hh := (mem_cube ..).1 hz i
    have hh' := ht i
    change min (z i) (gridSite x i)≤t i ∧ t i≤max (z i) (gridSite x i) at hh'
    omega
  exact constant_on_walk comp (fun a b hab => component_step hw hN (hout a) (hout b) hab) reach.some

/-- The four-well rotation picked for a far stencil is constant across all its
sites, including exterior pin sites. -/
theorem far_stencil_rotation (hw : 0<w) (hN : w≤N) (P : Finset (Cell d))
    (hP : P.Nonempty) (hp : P⊆rectIndex d N w) (j : ℕ) (x : Site d N)
    (hx : rectOwner hw hN x∉tube (rectIndex d N w) P (j+20)) :
    let A := tube (rectIndex d N w) P (j+8)
    let F := ownedSites (rectOwner hw hN) A
    ∀ (p : Real.Angle) (axis : (CoarseComplement A).ConnectedComponent → Real.Angle),
      p∈fourWells → (∀ c, axis c∈fourWells) → ∃ q∈fourWells, ∀ z∈cube (gridSite x) (2*w),
        collarWeight F w z=1 ∧ componentRotation N w A p axis z=q := by
  intro A F p axis hp' haxis
  obtain ⟨c,hc⟩ := far_stencil_component hw hN P hP hp j x hx
  refine ⟨p-axis c,difference_of_axes hp' (haxis c),?_⟩
  intro z hz
  obtain ⟨hη,ho,he⟩ := hc z hz
  refine ⟨hη,?_⟩
  change globalOwner N w z∉A at ho
  change (CoarseComplement A).connectedComponentMk ⟨_,ho⟩=c at he
  simp only [componentRotation,dif_neg ho,he]

/-- The trial's actual extended spins are one quarter-turn translate throughout
the stencil. If the stencil meets the exterior, its pinned spin forces that
quarter-turn to be zero on the entire stencil. -/
theorem far_stencil_trial (hw : 0<w) (hN : w≤N) (P : Finset (Cell d))
    (hP : P.Nonempty) (hp : P⊆rectIndex d N w) (j : ℕ) (x : Site d N)
    (hx : rectOwner hw hN x∉tube (rectIndex d N w) P (j+20)) (a b : Config d N) :
    let A := tube (rectIndex d N w) P (j+8)
    let F := ownedSites (rectOwner hw hN) A
    ∀ (p : Real.Angle) (axis : (CoarseComplement A).ConnectedComponent → Real.Angle),
      p∈fourWells → (∀ c, axis c∈fourWells) →
      (∀ z, collarWeight F w z=1 → extendLabel b z=extendLabel a z+componentRotation N w A p axis z) →
      ∃ q∈fourWells, (∀ z∈cube (gridSite x) (2*w), extendLabel b z=extendLabel a z+q) ∧
        ((∃ z∈cube (gridSite x) (2*w), z∉Set.range (gridSite (d:=d) (N:=N))) → q=0) := by
  intro A F p axis hp' haxis htrial
  obtain ⟨q,hq,hr⟩ := far_stencil_rotation hw hN P hP hp j x hx p axis hp' haxis
  have he (z) (hz : z∈cube (gridSite x) (2*w)) : extendLabel b z=extendLabel a z+q := by
    obtain ⟨hη,he⟩ := hr z hz
    exact (htrial z hη).trans (congrArg (extendLabel a z+·) he)
  refine ⟨q,hq,he,?_⟩
  rintro ⟨z,hz,hout⟩
  have h := he z hz
  rw [extendLabel_exterior a hout,extendLabel_exterior b hout,zero_add] at h
  exact h.symm

end
end RFHeisenberg.Collar
