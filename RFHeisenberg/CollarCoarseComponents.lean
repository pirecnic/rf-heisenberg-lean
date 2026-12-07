import RFHeisenberg.CollarComponentMap
import RFHeisenberg.CollarBoundaryRay

/-! Lifting the rotation prescribed on coarse complementary components to the physical box. -/
namespace RFHeisenberg.Collar
open Seed KilledWalk
noncomputable section
variable {d N w : ℕ}

abbrev CoarseComplement (A : Finset (Cell d)) :=
  (Chaining.latticeGraph d).induce (A : Set (Cell d))ᶜ

def globalOwner (N w : ℕ) (z : Block.LatticePoint d) : Cell d := fun i =>
  if z i<0 then -1 else if z i≥(N:ℤ) then (N/w:ℕ) else min (z i/w) ((N/w:ℕ)-1)

theorem globalOwner_gridSite (hw : 0<w) (hN : w≤N) (x : Site d N) :
    globalOwner N w (gridSite x)=rectOwner hw hN x := by
  funext i
  have hx := gridSite_interior x i
  simp only [globalOwner,not_lt.mpr hx.1,if_false,not_le.mpr hx.2]
  change min (((x i).val:ℤ)/w) (((N/w:ℕ):ℤ)-1) =
    ((min ((x i).val/w) (N/w-1):ℕ):ℤ)
  simp only [Nat.cast_min,Nat.cast_sub (Nat.div_pos hN hw),Nat.cast_one,Int.natCast_ediv]

private theorem rect_bounds {b : Cell d} (hb : b∈rectIndex d N w) (i : Fin d) :
    0≤b i ∧ b i<((N/w:ℕ):ℤ) := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
  change 0≤((v i).val:ℤ) ∧ ((v i).val:ℤ)<((N/w:ℕ):ℤ)
  exact ⟨Int.natCast_nonneg _,by exact_mod_cast (v i).isLt⟩

private theorem outside_coord (z : Cell d) (hz : z∉Set.range (gridSite (d:=d) (N:=N))) :
    ∃ i, z i<0 ∨ (N:ℤ)≤z i := by
  by_contra! h
  apply hz
  let x : Site d N := fun i => ⟨(z i).toNat,by have := h i; omega⟩
  exact ⟨x,by funext i; simp [x,gridSite,(h i).1]⟩

private theorem exterior_owner_infinite (A : Finset (Cell d)) (hA : A⊆rectIndex d N w)
    (z : Cell d) (hz : z∉Set.range (gridSite (d:=d) (N:=N))) :
    ∃ hb : globalOwner N w z ∉ A,
      (((CoarseComplement A).connectedComponentMk ⟨globalOwner N w z,hb⟩).supp).Infinite := by
  obtain ⟨i,hi⟩ := outside_coord z hz
  have hb : globalOwner N w z ∉ A := by
    intro ha
    have hh := rect_bounds (hA ha) i
    rcases hi with h|h
    · simp [globalOwner,h] at hh
    · have h₀ : ¬ z i<0 := by omega
      simp [globalOwner,h,h₀] at hh
  refine ⟨hb,boundary_block_in_infinite_component A _ hb i ?_⟩
  rcases hi with h|h
  · right
    intro q hq
    have := (rect_bounds (hA hq) i).1
    simp [globalOwner,h]; omega
  · left
    intro q hq
    have := (rect_bounds (hA hq) i).2
    have h₀ : ¬ z i<0 := by omega
    simp [globalOwner,h,h₀]; omega

private theorem index_one_step (N w : ℕ) (hw : 0<w) (hN : w≤N) (v : ℤ) :
    let f := fun z : ℤ => if z<0 then (-1:ℤ) else if z≥(N:ℤ) then (N/w:ℕ) else
      min (z/w) (((N/w:ℕ):ℤ)-1)
    f (v+1)=f v ∨ f (v+1)=f v+1 := by
  intro f
  have hwZ : 0<(w:ℤ) := by exact_mod_cast hw
  have hq : 0<((N/w:ℕ):ℤ) := by exact_mod_cast Nat.div_pos hN hw
  have hN' : 0<(N:ℤ) := by exact_mod_cast hw.trans_le hN
  by_cases hl : v<0
  · by_cases hl' : v+1<0
    · simp [f,hl,hl']
    · have hv : v = -1 := by omega
      subst v
      right
      change f 0=f (-1)+1
      simp only [f,lt_self_iff_false,if_false,if_neg hN'.not_ge,Int.zero_ediv,
        if_pos (by decide : (-1:ℤ)<0),min_eq_left (by omega : (0:ℤ)≤((N/w:ℕ):ℤ)-1)]
      omega
  · by_cases hh : (N:ℤ)≤v
    · have hh' : (N:ℤ)≤v+1 := by omega
      simp [f,hl,hh,hh',show ¬ v+1<0 by omega]
    · by_cases hh' : (N:ℤ)≤v+1
      · have hv : v+1=N := by omega
        have hmul : (((N/w:ℕ):ℤ)-1)*(w:ℤ) ≤ v := by
          have hdiv : ((N/w:ℕ):ℤ)*(w:ℤ)≤N := by exact_mod_cast Nat.div_mul_le_self N w
          nlinarith only [hdiv,hwZ,hv]
        have hlast := (Int.le_ediv_iff_mul_le hwZ).mpr hmul
        right
        simp only [f,if_neg hl,if_neg hh,if_pos hh',if_neg (show ¬v+1<0 by omega),min_eq_right hlast]
        omega
      · have hmono : v/w ≤ (v+1)/w := Int.ediv_le_ediv hwZ (by omega)
        have hnext : (v+1)/w ≤ v/w+1 := by
          have h := Int.ediv_le_ediv hwZ (show v+1 ≤ v+(w:ℤ) by omega)
          simpa [Int.add_ediv_of_dvd_right (dvd_refl (w:ℤ)),Int.ediv_self hwZ.ne'] using h
        simp only [f,hl,hh,hh',show ¬v+1<0 by omega,if_false]
        omega

theorem globalOwner_bond (hw : 0<w) (hN : w≤N) (e : Block.LatticeBond d) :
    globalOwner N w (Block.bondTip e)=globalOwner N w e.1 ∨
    (Chaining.latticeGraph d).Adj (globalOwner N w e.1) (globalOwner N w (Block.bondTip e)) := by
  let f := fun z : ℤ => if z<0 then (-1:ℤ) else if z≥(N:ℤ) then (N/w:ℕ) else min (z/w) (((N/w:ℕ):ℤ)-1)
  have hindex := index_one_step N w hw hN (e.1 e.2)
  change f (e.1 e.2+1) = f (e.1 e.2) ∨ f (e.1 e.2+1) = f (e.1 e.2)+1 at hindex
  have hv (i) : globalOwner N w (Block.bondTip e) i=f (e.1 i+if i=e.2 then 1 else 0) := rfl
  rcases hindex with h|h
  · left
    funext i
    rw [hv]
    by_cases hi : i=e.2
    · subst i; simpa using h
    · simp [hi,f,globalOwner]
  · right
    refine ⟨e.2,Or.inl ?_⟩
    funext i
    rw [hv,Block.bondTip_apply]
    by_cases hi : i=e.2
    · subst i; simpa using h
    · simp [hi,f,globalOwner]

private theorem active_bond_outside (hw : 2≤w) (hN : w≤N) (A : Finset (Cell d))
    (hA : A⊆rectIndex d N w) (e : Block.LatticeBond d) :
    let F := ownedSites (rectOwner (by omega : 0<w) hN) A
    let η := collarWeight F w
    0<max (η e.1) (η (Block.bondTip e)) →
      globalOwner N w e.1∉A ∧ globalOwner N w (Block.bondTip e)∉A := by
  intro F η hm
  have hw' : (0:ℝ)<w := by exact_mod_cast (show 0<w by omega)
  have hD := abs_le.mp (coreDistance_bond F e)
  have hfar (z) (hz : 0<η z) : 2*(w:ℝ)<coreDistance F z :=
    lt_of_not_ge (mt (collarWeight_zero F hw') hz.ne')
  have hwR : (2:ℝ)≤w := by exact_mod_cast hw
  have hd : 0<coreDistance F e.1 ∧ 0<coreDistance F (Block.bondTip e) := by
    rcases lt_max_iff.mp hm with h|h <;> have hh := hfar _ h <;> constructor <;> linarith
  have ho (z) (hz : 0<coreDistance F z) : globalOwner N w z ∉ A := by
    by_cases h : z ∈ Set.range (gridSite (d:=d) (N:=N))
    · obtain ⟨x,rfl⟩ := h
      rw [globalOwner_gridSite (by omega : 0<w) hN]
      intro hx
      have hmem : gridSite x ∈ F := Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
      rw [coreDistance_zero F hmem] at hz
      exact lt_irrefl _ hz
    · exact (exterior_owner_infinite A hA z h).choose
  exact ⟨ho _ hd.1,ho _ hd.2⟩

/-- The map is constant on complete coarse complementary components, including the
deep interior of each hole. It takes the identity on the original coarse core. -/
def componentRotation (N w : ℕ) (A : Finset (Cell d)) (p : Real.Angle)
    (axis : (CoarseComplement A).ConnectedComponent → Real.Angle) (z : Cell d) : Real.Angle :=
  if h : globalOwner N w z ∈ A then 0 else
    p-axis ((CoarseComplement A).connectedComponentMk ⟨globalOwner N w z,h⟩)

private theorem rotation_bond (hw : 2≤w) (hN : w≤N) (A : Finset (Cell d))
    (hA : A⊆rectIndex d N w) (p : Real.Angle) (axis : (CoarseComplement A).ConnectedComponent → Real.Angle)
    (e : Block.LatticeBond d) :
    let η := collarWeight (ownedSites (rectOwner (by omega : 0<w) hN) A) w
    0<max (η e.1) (η (Block.bondTip e)) →
      componentRotation N w A p axis e.1=componentRotation N w A p axis (Block.bondTip e) := by
  intro η hm
  obtain ⟨hb,ht⟩ := active_bond_outside hw hN A hA e hm
  have he : (CoarseComplement A).connectedComponentMk ⟨globalOwner N w e.1,hb⟩ =
      (CoarseComplement A).connectedComponentMk ⟨globalOwner N w (Block.bondTip e),ht⟩ := by
    rcases globalOwner_bond (by omega : 0<w) hN e with h|h
    · exact congrArg _ (Subtype.ext h.symm)
    · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (show (CoarseComplement A).Adj ⟨_,hb⟩ ⟨_,ht⟩ from h)
  simp only [componentRotation,dif_neg hb,dif_neg ht,he]

/-- The full physical annular trial from the common axis on the six-layer side
of each coarse hole and the exterior axis on the infinite component. -/
theorem coarse_component_collar_surgery (d : ℕ) :
    ∃ K : ℝ, 0<K ∧ ∀ {N w : ℕ} (hw : 2≤w) (hN : w≤N) (a : Config d N)
      (P : Finset (Cell d)) (hP : P.Nonempty) (hp : P ⊆ rectIndex d N w) (j : ℕ),
    let o := rectOwner (d:=d) (by omega : 0<w) hN
    let I := rectIndex d N w
    let A := tube I P (j+8)
    let U := tube I P (j+20)
    let η := collarWeight (ownedSites o A) w
    let D := fun z : Config d N => labelCost z w o (fun e => o e.1)
    ∃ axes : Wall.Cell d N w → Real.Angle, (∀ t, axes t ∈ fourWells) ∧
      (∀ t, (w:ℝ)⁻¹^2*(∑ k : Wall.Shape t, dist (a (Wall.embed t k)) (axes t)^2) ≤
        (32*(d:ℝ)+2)*D a (blockIndex t)) ∧
      ∀ (p : Real.Angle) (axis : (CoarseComplement A).ConnectedComponent → Real.Angle),
      p ∈ fourWells → (∀ c, axis c ∈ fourWells) →
      (∀ c : (CoarseComplement A).ConnectedComponent, c.supp.Infinite → axis c=p) →
      (∀ (v : Cell d) (hv : v ∉ A), v ∉ I → (∃ a ∈ A, v ∈ cube a 6) →
        axis ((CoarseComplement A).connectedComponentMk ⟨v,hv⟩)=0) →
      (∀ (t : Wall.Cell d N w) (ht : blockIndex t ∉ A), blockIndex t ∈ tube I P (j+13) →
        axis ((CoarseComplement A).connectedComponentMk ⟨blockIndex t,ht⟩)=axes t) →
      ∃ b : Config d N,
        (∀ z, η z=0 → extendLabel b z=p) ∧
        (∀ z, η z=1 → extendLabel b z=extendLabel a z+componentRotation N w A p axis z) ∧
        (∑ c ∈ U, D b c) ≤ K*(1+Real.log w)*
          ((∑ c ∈ tube I P (j+30), D a c)-∑ c ∈ tube I P j, D a c) := by
  classical
  obtain ⟨K,hK,h⟩ := rectangular_collar_surgery d
  refine ⟨K,hK,?_⟩
  intro N w hw hN a P hP hp j o I A U η D
  have hw' : 0<w := by omega
  have hA : A⊆I := fun _ hv => (mem_tube.mp hv).1
  obtain ⟨axes,ha,hcost,htrial⟩ := h hw hN a P hP hp j
  refine ⟨axes,ha,hcost,?_⟩
  intro p axis hpa hca hinf hext hinter
  let r := componentRotation N w A p axis
  have hr (z) : r z ∈ fourWells := by
    change componentRotation N w A p axis z ∈ fourWells
    unfold componentRotation
    split
    · exact ⟨0,by simp⟩
    · exact difference_of_axes hpa (hca _)
  have hrout (z) (hz : z ∉ Set.range (gridSite (d:=d) (N:=N))) : r z=0 := by
    obtain ⟨hb,hi⟩ := exterior_owner_infinite A hA z hz
    simp [r,componentRotation,hb,hinf _ hi]
  have hn := rectCore_nonempty hw' hN hP hp (j+8)
  have hpin (z) (hz : z ∉ Set.range (gridSite (d:=d) (N:=N))) : η z=1 ∨ p=0 := by
    rcases (collarWeight_bounds (ownedSites o A) w z).2.lt_or_eq with hl|hl
    · obtain ⟨c,hc,v,hv,hvout,hnear,hvi⟩ := touched_pin_exterior_witness hw' hN A hA hn z hz hl
      have hnear' : v∈cube c 6 := (mem_cube ..).2 fun i => by have := (mem_cube ..).1 hnear i; omega
      exact Or.inr ((hinf _ hvi).symm.trans (hext v hv hvout ⟨c,hc,hnear'⟩))
    · exact Or.inl hl
  apply htrial p hpa r hr hrout hpin (fun e _ hm => rotation_bond hw hN A hA p axis e hm)
  intro t k hm
  have hshell := charged_site_owner_shell hw hN P hP hp j (ownedBonds o U) (ownedSites o U)
    (Wall.embed t k) hm
  have howner : o (Wall.embed t k)=blockIndex t := rectangularOwner_embed hw' hN t k
  change o (Wall.embed t k) ∈ tube I P (j+13) \ A at hshell
  rw [howner] at hshell
  obtain ⟨h13,hout⟩ := Finset.mem_sdiff.mp hshell
  have hz : globalOwner N w (gridSite (Wall.embed t k)) = blockIndex t :=
    (globalOwner_gridSite hw' hN _).trans howner
  have hnot : globalOwner N w (gridSite (Wall.embed t k)) ∉ A := fun h => hout (hz ▸ h)
  have he := congrArg (CoarseComplement A).connectedComponentMk
    (show (⟨globalOwner N w (gridSite (Wall.embed t k)),hnot⟩ : {v : Cell d // v ∉ A})=⟨blockIndex t,hout⟩
      from Subtype.ext hz)
  simp [r,componentRotation,hnot,he,hinter t hout h13]

end
end RFHeisenberg.Collar
