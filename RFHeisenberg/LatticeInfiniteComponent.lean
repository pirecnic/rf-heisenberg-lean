import RFHeisenberg.LatticeBoxReachable

/-! Uniqueness of the infinite nearest-neighbor lattice component outside a finite set. -/

namespace RFHeisenberg.Chaining
open Seed Block SimpleGraph
noncomputable section
variable {d : ℕ}

theorem finite_in_cube (A : Finset (Cell d)) :
    ∃ r : ℕ, A ⊆ cube 0 r := by
  classical
  let size (v : Cell d) := ∑ i, (v i).natAbs
  refine ⟨∑ a ∈ A, size a,?_⟩
  intro v hv
  apply (mem_cube ..).2
  intro i
  have hi : (v i).natAbs ≤ size v := Finset.single_le_sum (f:=fun j => (v j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hv' : size v ≤ ∑ a ∈ A, size a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
  have h := hi.trans hv'
  change (0:ℤ)-_ ≤ v i ∧ v i ≤ 0+_
  omega

private def farCorner (r : ℕ) : Cell d := fun _ => (r:ℤ)+1

private theorem corner_outside (hd : 2≤d) (A : Finset (Cell d)) {r : ℕ}
    (hA : A ⊆ cube 0 r) : farCorner (d:=d) r∉A := by
  intro hc
  let i : Fin d := ⟨0,by omega⟩
  have h := (mem_cube ..).1 (hA hc) i
  change _ ∧ (r:ℤ)+1 ≤ 0+r at h
  omega

private theorem fixed_far_coord (A : Finset (Cell d)) {r : ℕ} (hA : A⊆cube 0 r)
    (x y : ↥((A : Set (Cell d))ᶜ)) (i : Fin d) (he : x.val i=y.val i)
    (hf : x.val i < -(r:ℤ) ∨ (r:ℤ) < x.val i) :
    ((latticeGraph d).induce (A : Set (Cell d))ᶜ).Reachable x y := by
  apply box_reachable
  intro v hv hvin
  have h₁ := (mem_cube ..).1 (hA hvin) i
  change (0:ℤ)-r ≤ v i ∧ v i ≤ 0+r at h₁
  have h₂ := hv i
  rw [← he,min_self,max_self] at h₂
  omega

/-- Every point outside a cube containing the obstacle can reach the same upper
corner. The first straight segment fixes a far coordinate, and the second fixes
a different coordinate at the upper side of the cube. -/
theorem outside_cube_reachable (hd : 2≤d) (A : Finset (Cell d)) {r : ℕ}
    (hA : A⊆cube 0 r) (x y : ↥((A : Set (Cell d))ᶜ))
    (hx : x.val∉cube 0 r) (hy : y.val∉cube 0 r) :
    ((latticeGraph d).induce (A : Set (Cell d))ᶜ).Reachable x y := by
  classical
  let corner : ↥((A : Set (Cell d))ᶜ) := ⟨farCorner r,corner_outside hd A hA⟩
  have reach (z : ↥((A : Set (Cell d))ᶜ)) (hz : z.val∉cube 0 r) :
      ((latticeGraph d).induce (A : Set (Cell d))ᶜ).Reachable z corner := by
    rw [mem_cube] at hz
    push_neg at hz
    obtain ⟨i,hi⟩ := hz
    have hfar : z.val i < -(r:ℤ) ∨ (r:ℤ) < z.val i := by
      change (0:ℤ)-r ≤ z.val i → 0+r < z.val i at hi
      omega
    obtain ⟨j,hj⟩ : ∃ j : Fin d, j≠i := by
      let a : Fin d := ⟨0,by omega⟩
      let b : Fin d := ⟨1,by omega⟩
      by_cases h : a=i
      · exact ⟨b,h ▸ (show b≠a from fun e => by have := congrArg Fin.val e; simp [a,b] at this)⟩
      · exact ⟨a,h⟩
    let p : Cell d := Function.update z.val j ((r:ℤ)+1)
    have hpj : p j=(r:ℤ)+1 := Function.update_self ..
    have hpi : p i=z.val i := Function.update_of_ne hj.symm ..
    have hp : p∉A := by
      intro h
      have hh := (mem_cube ..).1 (hA h) j
      change _ ∧ p j ≤ 0+(r:ℤ) at hh
      omega
    let t : ↥((A : Set (Cell d))ᶜ) := ⟨p,hp⟩
    have h₁ := fixed_far_coord A hA z t i hpi.symm hfar
    have h₂ := fixed_far_coord A hA t corner j hpj (Or.inr (by change (r:ℤ)<p j; omega))
    exact h₁.trans h₂
  exact (reach x hx).trans (reach y hy).symm

/-- In dimensions at least two the complement of every finite set of lattice
vertices has exactly one infinite nearest-neighbor component. -/
theorem existsUnique_infinite_lattice_component (hd : 2≤d) (A : Finset (Cell d)) :
    ∃! c : ((latticeGraph d).induce (A : Set (Cell d))ᶜ).ConnectedComponent, c.supp.Infinite := by
  classical
  obtain ⟨r,hr⟩ := finite_in_cube A
  let corner : ↥((A : Set (Cell d))ᶜ) := ⟨farCorner r,corner_outside hd A hr⟩
  let G := (latticeGraph d).induce (A : Set (Cell d))ᶜ
  let i : Fin d := ⟨0,by omega⟩
  have hf : ∀ z∈A, z i ≤ corner.val i := by
    intro z hz
    have he := (mem_cube ..).1 (hr hz) i
    change _ ∧ z i ≤ 0+(r:ℤ) at he
    change z i ≤ (r:ℤ)+1
    omega
  refine ⟨G.connectedComponentMk corner, Seed.boundary_block_in_infinite_component A _ corner.property i (Or.inl hf),?_⟩
  intro c hc
  obtain ⟨x,hx,hxout⟩ : ∃ x∈c.supp, x.val ∉ cube 0 r := by
    by_contra! h
    apply hc
    have hfin : (Subtype.val ⁻¹' (cube (0:Cell d) r : Set (Cell d)) :
        Set ↥((A : Set (Cell d))ᶜ)).Finite :=
      (cube (0:Cell d) r).finite_toSet.preimage Subtype.val_injective.injOn
    exact hfin.subset h
  have hcorn := corner_outside hd (cube (0:Cell d) r) (by rfl : cube (0:Cell d) r ⊆ cube 0 r)
  exact ((c.mem_supp_iff x).1 hx).symm.trans
    (ConnectedComponent.sound (outside_cube_reachable hd A hr x corner hxout hcorn))

end
end RFHeisenberg.Chaining
