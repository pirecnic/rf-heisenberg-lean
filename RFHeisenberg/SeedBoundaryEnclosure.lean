import RFHeisenberg.LatticeThickSide
import RFHeisenberg.LatticeInfiniteComponent

/-! The external vertex boundary of a lattice component separates its core from infinity. -/
namespace RFHeisenberg.Chaining
open Block Seed SimpleGraph
noncomputable section
variable {d : ℕ}

def sideBoundary (T : Set (LatticePoint d)) (C : ((latticeGraph d).induce Tᶜ).ConnectedComponent) :
    Set (LatticePoint d) := {v | v ∈ componentSide _ T C ∧ ∃ u ∈ T, (latticeGraph d).Adj u v}

/-- For a finite obstacle, all vertices outside its infinite exterior component
lie in a single finite cube (including the obstacle and any bounded holes). -/
theorem exterior_complement_finite (hd : 2≤d) (T : Finset (LatticePoint d))
    (C : ((latticeGraph d).induce (T:Set _)ᶜ).ConnectedComponent) (hc : C.supp.Infinite) :
    ((componentSide (latticeGraph d) (T : Set (Cell d)) C)ᶜ : Set (Cell d)).Finite := by
  classical
  obtain ⟨r,hr⟩ := finite_in_cube T
  obtain ⟨v,hv,hfar⟩ : ∃ v∈C.supp, v.val∉cube 0 r := by
    by_contra! h
    exact hc (((cube (0:Cell d) r).finite_toSet.preimage Subtype.val_injective.injOn).subset h)
  apply (cube (0:Cell d) r).finite_toSet.subset
  intro x hx
  by_contra hn
  have hxT : x∉T := fun h => hn (hr h)
  have hpath := outside_cube_reachable hd T hr ⟨x,hxT⟩ v hn hfar
  exact hx ⟨hxT,(ConnectedComponent.sound hpath).trans hv⟩

private theorem walk_avoids_exterior {T Q : Set (LatticePoint d)}
    (C : ((latticeGraph d).induce Tᶜ).ConnectedComponent) (hb : sideBoundary T C ⊆ Q)
    {x y : ↥(Qᶜ)} (w : ((latticeGraph d).induce Qᶜ).Walk x y)
    (hx : x.val∉componentSide _ T C) : y.val∉componentSide _ T C := by
  induction w with
  | nil => exact hx
  | @cons x z y h _ ih =>
    apply ih
    intro hz
    have hadj : (latticeGraph d).Adj x.val z.val := h
    by_cases hxT : x.val∈T
    · exact z.property (hb ⟨hz,x.val,hxT,hadj⟩)
    · exact hx (side_adjacent hz hxT hadj.symm)

/-- Any finite set containing the exterior boundary either contains a core
vertex or surrounds it in a finite nearest-neighbor complementary component. -/
theorem exterior_boundary_encloses (hd : 2≤d) (T Q : Finset (LatticePoint d))
    (C : ((latticeGraph d).induce (T:Set _)ᶜ).ConnectedComponent) (hc : C.supp.Infinite)
    (hb : sideBoundary (d:=d) (T:Set (Cell d)) C ⊆ (Q:Set (Cell d))) (x : LatticePoint d) (hx : x∈T) :
    x∈Q ∨ ∃ h : x∉Q, ((((latticeGraph d).induce (Q:Set _)ᶜ).connectedComponentMk ⟨x,h⟩).supp).Finite := by
  classical
  by_cases h : x∈Q
  · exact Or.inl h
  refine Or.inr ⟨h,?_⟩
  have hfin := exterior_complement_finite hd T C hc
  apply (hfin.preimage Subtype.val_injective.injOn).subset
  intro y hy
  obtain ⟨p⟩ := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).1 hy).symm
  exact walk_avoids_exterior C hb p (fun hc' => side_outside hc' hx)

private theorem crossing_boundary {T : Set (LatticePoint d)}
    {C : ((latticeGraph d).induce Tᶜ).ConnectedComponent} (e : LatticeBond d)
    (hc : ¬(e.1 ∈ componentSide _ T C ↔ bondTip e ∈ componentSide _ T C)) :
    sidePoint (componentSide _ T C) e ∈ sideBoundary T C := by
  classical
  let D := componentSide (latticeGraph d) T C
  have hadj : (latticeGraph d).Adj e.1 (bondTip e) := ⟨e.2,Or.inl rfl⟩
  by_cases hb : e.1∈D
  · have ht : bondTip e∈T := by
      by_contra hn
      exact hc (iff_of_true hb (side_adjacent hb hn hadj))
    exact (show sidePoint D e=e.1 from if_pos hb) ▸ ⟨hb,bondTip e,ht,hadj.symm⟩
  · have ht : bondTip e ∈ D := by
      by_contra hn
      exact hc (iff_of_false hb hn)
    have he : e.1 ∈ T := by
      by_contra hn
      exact hb (side_adjacent ht hn hadj.symm)
    exact (show sidePoint D e=bondTip e from if_neg hb) ▸ ⟨ht,e.1,he,hadj⟩

/-- All nearest-neighbor crossing endpoints on a single side of a contour form
one star component using only crossing endpoints. -/
theorem side_boundary_preconnected (T : Set (LatticePoint d)) (hT : ((latticeGraph d).induce T).Connected)
    (C : ((latticeGraph d).induce Tᶜ).ConnectedComponent) :
    ((starGraph d).induce (sideBoundary T C)).Preconnected := by
  classical
  let D := componentSide (latticeGraph d) T C
  let s (x : LatticePoint d) : Bool := decide (x∈D)
  have hside (b : Bool) : ((latticeGraph d).induce {x | s x=b}).Preconnected := by
    cases b
    · have hh : {x | s x=false}=Dᶜ := by ext; simp [s]
      rw [hh]
      exact compl_side_preconnected (lattice_preconnected d) hT C
    · have hh : {x | s x=true}=D := by ext; simp [s]
      rw [hh]
      exact side_preconnected C
  let H := (starGraph d).induce (sideBoundary T C)
  let lab (e : LatticeBond d) : Option H.ConnectedComponent :=
    if h : sidePoint D e ∈ sideBoundary T C then some (H.connectedComponentMk ⟨_,h⟩) else none
  have hcut (e : LatticeBond d) : s e.1≠s (bondTip e) ↔ ¬(e.1 ∈ D ↔ bondTip e ∈ D) := by simp [s]
  have local_eq (x : LatticePoint d) (i j : Fin d) (hij : i≠j)
      (e : LatticeBond d) (he : e∈squareBonds x i j) (f : LatticeBond d) (hf : f∈squareBonds x i j)
      (hce : s e.1≠s (bondTip e)) (hcf : s f.1≠s (bondTip f)) : lab e=lab f := by
    have hev : sidePoint D e ∈ sideBoundary T C := crossing_boundary e ((hcut e).1 hce)
    have hfv : sidePoint D f ∈ sideBoundary T C := crossing_boundary f ((hcut f).1 hcf)
    simp only [lab,dif_pos hev,dif_pos hfv,Option.some.injEq]
    by_cases hsame : sidePoint D e=sidePoint D f
    · exact congrArg H.connectedComponentMk (Subtype.ext hsame)
    · apply ConnectedComponent.connectedComponentMk_eq_of_adj
      refine ⟨hsame,fun k => ?_⟩
      have h₁ := square_coord x i j hij e he _ (sidePoint_end D e) k
      have h₂ := square_coord x i j hij f hf _ (sidePoint_end D f) k
      change (sidePoint D e k-sidePoint D f k).natAbs≤1
      omega
  have step (v : sideBoundary T C) : ∃ e : LatticeBond d, s e.1≠s (bondTip e) ∧
      lab e=some (H.connectedComponentMk v) := by
    obtain ⟨hv,u,hu,hadj⟩ := v.property
    have hno : u∉D := fun h => side_outside h hu
    have hmap (e : LatticeBond d) (he : sidePoint D e=v.val) :
        lab e=some (H.connectedComponentMk v) := by
      have hm : sidePoint D e ∈ sideBoundary T C := he ▸ v.property
      simp only [lab,dif_pos hm,Option.some.injEq]
      exact congrArg H.connectedComponentMk (Subtype.ext he)
    obtain ⟨i,he|he⟩ := hadj
    · let e : LatticeBond d := (u,i)
      refine ⟨e,(hcut e).2 (fun hh => hno (hh.mpr (he ▸ hv))),hmap e ?_⟩
      exact (show sidePoint D e=bondTip e from if_neg hno).trans he.symm
    · let e : LatticeBond d := (v.val,i)
      refine ⟨e,(hcut e).2 (fun hh => hno (he ▸ hh.mp hv)),hmap e ?_⟩
      exact if_pos hv
  intro x y
  obtain ⟨e,he,hle⟩ := step x
  obtain ⟨f,hf,hlf⟩ := step y
  apply ConnectedComponent.exact
  exact Option.some.inj (hle.symm.trans ((cut_label_constant s hside lab local_eq e f he hf).trans hlf))

theorem side_boundary_nonempty (T : Set (LatticePoint d)) (hT : T.Nonempty)
    (C : ((latticeGraph d).induce Tᶜ).ConnectedComponent) : (sideBoundary T C).Nonempty := by
  obtain ⟨a,ha⟩ := hT
  let x := C.out
  let r := ∑ i, (x.val i-a i).natAbs
  have hx : x.val ∈ cube a r := by
    apply (mem_cube ..).2
    intro i
    have h : (x.val i-a i).natAbs ≤ r :=
      Finset.single_le_sum (f:=fun j => (x.val j-a j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  obtain ⟨w,hw⟩ := exists_walk_in_cube a x.val r hx
  have hxC : x.val ∈ componentSide (latticeGraph d) T C := ⟨x.property,C.out_eq⟩
  obtain ⟨e,hc,_⟩ := walk_to_crossing w ha hw hxC
  exact ⟨_,crossing_boundary e hc⟩



end
end RFHeisenberg.Chaining
