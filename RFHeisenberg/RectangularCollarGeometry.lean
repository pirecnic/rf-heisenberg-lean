import RFHeisenberg.PhysicalCollarOwnership
import RFHeisenberg.WallPartition

/-! Routing the physical rectangular collar to the selected coarse shell. -/

namespace RFHeisenberg.Collar
open KilledWalk Seed
noncomputable section
variable {d N w : ℕ}

/-- Coarse owner in the physical rectangle partition. On each coordinate the
last interval absorbs the remainder of the division of the box by the width. -/
def rectOwner (hw : 0<w) (hN : w≤N) (x : Site d N) : Seed.Cell d :=
  fun i => (Wall.owner hw hN (x i)).val

/-- All coarse cells meeting the physical box. -/
def rectIndex (d N w : ℕ) : Finset (Seed.Cell d) :=
  (Finset.univ : Finset (Wall.Cell d N w)).image fun b i => ((b i).val:ℤ)

theorem rectOwner_mem (hw : 0<w) (hN : w≤N) (x : Site d N) : rectOwner hw hN x ∈ rectIndex d N w :=
  Finset.mem_image.mpr ⟨fun i => Wall.owner hw hN (x i),Finset.mem_univ _,rfl⟩

private theorem owner_gap (hw : 0<w) (hN : w≤N) (x y : Fin N)
    (h : (Wall.owner hw hN x).val < (Wall.owner hw hN y).val) :
    ((Wall.owner hw hN y).val : ℤ)*(w:ℤ) ≤ (y.val:ℤ) ∧
    (x.val:ℤ) < ((Wall.owner hw hN x).val+1:ℤ)*(w:ℤ) := by
  have hy := Wall.owner_start_le hw hN y
  have hx := Wall.lt_owner_end hw hN x
  have hn : (Wall.owner hw hN x).val+1 ≠ N/w := by
    have := (Wall.owner hw hN y).isLt; omega
  rw [Wall.width,if_neg hn,← Nat.succ_mul] at hx
  exact ⟨by exact_mod_cast hy,by exact_mod_cast hx⟩

private theorem owner_axis_upper (hw : 0<w) (hN : w≤N) (x y : Fin N) {r : ℕ}
    (hr : (y.val:ℤ)-x.val ≤ (r:ℤ)*w) :
    ((Wall.owner hw hN y).val : ℤ) ≤ (Wall.owner hw hN x).val+r := by
  by_contra! hh
  have hxy : (Wall.owner hw hN x).val < (Wall.owner hw hN y).val := by omega
  obtain ⟨hy,hx⟩ := owner_gap hw hN x y hxy
  have he : ((Wall.owner hw hN x).val : ℤ)+1+r ≤ (Wall.owner hw hN y).val := by omega
  have hmul := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg w : 0≤(w:ℤ))
  nlinarith only [hmul,hx,hy,hr]

/-- A fine displacement of at most `r*w` stays within `r` coarse layers
in the actual partition, even when an endpoint belongs to the enlarged last cell. -/
theorem rectOwner_near (hw : 0<w) (hN : w≤N) (x y : Site d N) (r : ℕ)
    (h : ∀ i, |gridSite x i-gridSite y i| ≤ (r:ℤ)*w) :
    rectOwner hw hN x ∈ cube (rectOwner hw hN y) r := by
  apply (mem_cube ..).2
  intro i
  have hv := abs_le.mp (h i)
  change -(↑r*↑w) ≤ ((x i).val:ℤ)-(y i).val ∧ ((x i).val:ℤ)-(y i).val ≤ ↑r*↑w at hv
  have hup := owner_axis_upper hw hN (y i) (x i) hv.2
  have hlo := owner_axis_upper hw hN (x i) (y i) (r:=r) (by omega)
  change ((Wall.owner hw hN (y i)).val:ℤ)-r ≤ (Wall.owner hw hN (x i)).val ∧ _
  exact ⟨by omega,hup⟩

private abbrev coords (x : Block.LatticePoint d) := fun i => (x i:ℝ)

theorem coreDistance_attained (A : Finset (Block.LatticePoint d)) (hA : A.Nonempty)
    (x : Block.LatticePoint d) :
    ∃ y ∈ A, coreDistance A x = dist (coords x) (coords y) := by
  have hc := ((A.finite_toSet.image coords).isCompact).exists_infDist_eq_dist
    (hA.to_set.image coords) (coords x)
  obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := hc
  exact ⟨y,hy,h⟩

theorem rectCore_nonempty (hw : 0<w) (hN : w≤N) {P : Finset (Seed.Cell d)}
    (hP : P.Nonempty) (hp : P ⊆ rectIndex d N w) (j : ℕ) :
    (ownedSites (rectOwner hw hN) (tube (rectIndex d N w) P j)).Nonempty := by
  obtain ⟨p,hpP⟩ := hP
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp (hp hpP)
  let x : Site d N := Wall.embed b (fun i => ⟨0,(Nat.lt_of_lt_of_le hw (Wall.width_bounds hw (b i)).1)⟩)
  have hx : rectOwner hw hN x = fun i => ((b i).val:ℤ) := by
    funext i; simp [rectOwner,x,Wall.embed,Wall.owner_vertex]
  refine ⟨gridSite x,Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩⟩
  rw [hx]
  exact mem_tube.mpr ⟨hp hpP,_,hpP,(mem_cube ..).mpr (fun i => by omega)⟩

private theorem owner_outside_of_pos (D : Site d N → Seed.Cell d) (A : Finset (Seed.Cell d))
    (x : Site d N) (hx : 0 < coreDistance (ownedSites D A) (gridSite x)) : D x ∉ A := by
  intro ha
  have hm : gridSite x ∈ ownedSites D A :=
    Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩
  rw [coreDistance_zero _ hm] at hx
  exact (lt_irrefl _ hx)

private theorem rectOwner_near_core (hw : 0<w) (hN : w≤N) (P : Finset (Seed.Cell d)) (j r : ℕ)
    (hA : (ownedSites (rectOwner hw hN) (tube (rectIndex d N w) P j)).Nonempty)
    (x : Site d N) (hx : coreDistance (ownedSites (rectOwner hw hN) (tube (rectIndex d N w) P j)) (gridSite x) ≤ (r:ℝ)*w) :
    rectOwner hw hN x ∈ tube (rectIndex d N w) P (j+r) := by
  obtain ⟨z,hz,he⟩ := coreDistance_attained _ hA (gridSite x)
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  have hcoord (i : Fin d) : |gridSite x i-gridSite y i| ≤ (r:ℤ)*w := by
    have hi : dist (coords (gridSite x) i) (coords (gridSite y) i) ≤
      dist (coords (gridSite x)) (coords (gridSite y)) := dist_le_pi_dist _ _ i
    rw [← he,Real.dist_eq] at hi
    have h' := hi.trans hx
    dsimp only [coords] at h'
    exact_mod_cast h'
  exact tube_near (Finset.mem_filter.mp hy).2 (rectOwner_mem hw hN x) (rectOwner_near hw hN x y r hcoord)

private theorem coreDistance_tip (A : Finset (Block.LatticePoint d)) (e : Block.LatticeBond d) :
    |coreDistance A e.1-coreDistance A (Block.bondTip e)| ≤ 1 := by
  have h : dist (coords e.1) (coords (Block.bondTip e)) ≤ 1 := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    by_cases he : i=e.2 <;> simp [coords,Block.bondTip_apply,he]
  change |Metric.infDist (coords e.1) (coords '' (A : Set (Block.LatticePoint d))) -
    Metric.infDist (coords (Block.bondTip e)) (coords '' (A : Set (Block.LatticePoint d)))| ≤ 1
  rw [abs_le]
  have h₁ := Metric.infDist_le_infDist_add_dist (x:=coords e.1) (y:=coords (Block.bondTip e))
    (s:=coords '' (A : Set (Block.LatticePoint d)))
  have h₂ := Metric.infDist_le_infDist_add_dist (x:=coords (Block.bondTip e)) (y:=coords e.1)
    (s:=coords '' (A : Set (Block.LatticePoint d)))
  rw [dist_comm] at h₂
  constructor <;> linarith

private theorem transition_distance (A : Finset (Block.LatticePoint d)) (L : ℝ) (hL : 2≤L)
    (B : Finset (Block.LatticeBond d)) (e : Block.LatticeBond d)
    (he : e ∈ collarTransitionEdges B (collarWeight A L)) (x : Block.LatticePoint d)
    (hx : Block.Incident x e) : 0<coreDistance A x ∧ coreDistance A x ≤ 3*L+1 := by
  have hp : 0<L := by linarith
  have htrans := (Finset.mem_filter.mp he).2
  rcases min_lt_iff.mp htrans.1 with h₁ | h₁ <;> rcases lt_max_iff.mp htrans.2 with h₂ | h₂
  all_goals
    have hn := mt (collarWeight_one A hp) h₁.ne
    have hm := mt (collarWeight_zero A hp) h₂.ne'
    have hed := abs_le.mp (coreDistance_tip A e)
    rcases hx with rfl | rfl <;> constructor <;> linarith

/-- Both interior endpoints of every transition edge lie in the charged shell. -/
theorem transition_owner_shell (hw : 2≤w) (hN : w≤N) (P : Finset (Seed.Cell d))
    (hP : P.Nonempty) (hp : P ⊆ rectIndex d N w) (j : ℕ)
    (B : Finset (Block.LatticeBond d)) (e : Block.LatticeBond d) (x : Site d N)
    (he : e ∈ collarTransitionEdges B (collarWeight
      (ownedSites (rectOwner (by omega : 0<w) hN) (tube (rectIndex d N w) P (j+8))) w))
    (hx : Block.Incident (gridSite x) e) :
    rectOwner (by omega : 0<w) hN x ∈ tube (rectIndex d N w) P (j+13) \ tube (rectIndex d N w) P (j+8) := by
  have hw' : 0<w := by omega
  have h := transition_distance _ w (by exact_mod_cast hw) B e he _ hx
  have hwR : (2:ℝ)≤w := by exact_mod_cast hw
  have hr := rectOwner_near_core hw' hN P (j+8) 5 (rectCore_nonempty hw' hN hP hp _) x
    (by push_cast; linarith only [h.2,hwR])
  exact Finset.mem_sdiff.mpr ⟨by simpa only [Nat.add_assoc] using hr,owner_outside_of_pos _ _ _ h.1⟩

/-- A site with strictly intermediate weight belongs to the same paid shell,
even when the chosen list of bonds contains no bond at that site. -/
theorem intermediate_owner_shell (hw : 2≤w) (hN : w≤N) (P : Finset (Seed.Cell d))
    (hP : P.Nonempty) (hp : P ⊆ rectIndex d N w) (j : ℕ) (x : Site d N) :
    let A := ownedSites (rectOwner (by omega : 0<w) hN) (tube (rectIndex d N w) P (j+8))
    0 < collarWeight A w (gridSite x) → collarWeight A w (gridSite x) < 1 →
    rectOwner (by omega : 0<w) hN x ∈ tube (rectIndex d N w) P (j+13) \ tube (rectIndex d N w) P (j+8) := by
  intro A h₀ h₁
  have hw' : 0<w := by omega
  have hwR : (0:ℝ)<w := Nat.cast_pos.mpr hw'
  have hl := lt_of_not_ge (mt (collarWeight_zero A hwR) h₀.ne')
  have hu := le_of_lt (lt_of_not_ge (mt (collarWeight_one A hwR) h₁.ne))
  have hr := rectOwner_near_core hw' hN P (j+8) 5 (rectCore_nonempty hw' hN hP hp _) x
    (by change coreDistance A _ ≤ (5:ℝ)*w; linarith)
  exact Finset.mem_sdiff.mpr ⟨by simpa only [Nat.add_assoc] using hr,owner_outside_of_pos _ _ _ (by linarith)⟩

/-- Everything with positive collar weight is outside the coarse core. In
particular an unchanged site or an interior endpoint of a retained bond in
the comparison region is paid by the outer layers. -/
theorem positive_owner_shell (hw : 0<w) (hN : w≤N) (P : Finset (Seed.Cell d))
    (j : ℕ) (x : Site d N) (hx : rectOwner hw hN x ∈ tube (rectIndex d N w) P (j+20)) :
    let A := ownedSites (rectOwner hw hN) (tube (rectIndex d N w) P (j+8))
    0 < collarWeight A w (gridSite x) →
    rectOwner hw hN x ∈ tube (rectIndex d N w) P (j+20) \ tube (rectIndex d N w) P j := by
  intro A h
  have hwR : (0:ℝ)<w := Nat.cast_pos.mpr hw
  have hl := lt_of_not_ge (mt (collarWeight_zero A hwR) h.ne')
  have ho := owner_outside_of_pos (rectOwner hw hN) (tube (rectIndex d N w) P (j+8)) x
    (show 0 < coreDistance A (gridSite x) by linarith)
  exact Finset.mem_sdiff.mpr ⟨hx,fun hm => ho (tube_mono _ _ (show j ≤ j+8 by omega) hm)⟩

/-- Both retained parts of the full collar profile are contained in the paid
shell, with the lower pin bond tested at its interior tip. -/
theorem retained_owned_shell (hw : 0<w) (hN : w≤N) (P : Finset (Seed.Cell d)) (j : ℕ) :
    let D := rectOwner (d:=d) hw hN
    let I := rectIndex d N w
    let A := ownedSites D (tube I P (j+8))
    let η := collarWeight A w
    let U := tube I P (j+20)
    let S := U \ tube I P j
    ((ownedSites D U).filter (fun z => η z=1) ⊆ ownedSites D S) ∧
    ((ownedBonds D U).filter (fun e => η e.1=1 ∧ η (Block.bondTip e)=1) ⊆ ownedBonds D S) := by
  intro D I A η U S
  constructor
  · intro z hz
    obtain ⟨hu,hη⟩ := Finset.mem_filter.mp hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    have hs := positive_owner_shell hw hN P j x (Finset.mem_filter.mp hx).2
      (by change 0 < η (gridSite x); rw [hη]; norm_num)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩
  · intro e he
    obtain ⟨hu,hη⟩ := Finset.mem_filter.mp he
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨ha,hm⟩ := (Finset.mem_filter.mp hs).2
    have howner : η (gridSite s.1)=1 := by
      rcases physicalBond_incident s with h | h
      · rw [h]; exact hη.1
      · rw [h]; exact hη.2
    have hr := positive_owner_shell hw hN P j s.1 hm
      (by change 0 < η (gridSite s.1); rw [howner]; norm_num)
    exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hr⟩,rfl⟩

/-- The physical sites charged by the projection (two endpoint images plus
the intermediate sites) all have owners in the collar-payment shell. -/
theorem charged_site_owner_shell (hw : 2≤w) (hN : w≤N) (P : Finset (Seed.Cell d))
    (hP : P.Nonempty) (hp : P ⊆ rectIndex d N w) (j : ℕ)
    (B : Finset (Block.LatticeBond d)) (V : Finset (Block.LatticePoint d)) (x : Site d N) :
    let D := rectOwner (d:=d) (by omega : 0<w) hN
    let I := rectIndex d N w
    let η := collarWeight (ownedSites D (tube I P (j+8))) w
    let E := collarTransitionEdges B η
    let T := V.filter fun z => 0<η z ∧ η z<1
    gridSite x ∈ (E.image Prod.fst ∪ E.image Block.bondTip) ∪ T →
      D x ∈ tube I P (j+13) \ tube I P (j+8) := by
  intro D I η E T hx
  rcases Finset.mem_union.mp hx with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨e,he,hee⟩ := Finset.mem_image.mp h
      exact transition_owner_shell hw hN P hP hp j B e x he (Or.inl hee.symm)
    · obtain ⟨e,he,hee⟩ := Finset.mem_image.mp h
      exact transition_owner_shell hw hN P hP hp j B e x he (Or.inr hee.symm)
  · obtain ⟨h₀,h₁⟩ := (Finset.mem_filter.mp h).2
    exact intermediate_owner_shell hw hN P hP hp j x h₀ h₁

/-- Each comparison-region transition bond, including a bond crossing a pin,
is owned in the thinner shell used to charge the old exchange energy. -/
theorem transition_bonds_subset_shell (hw : 2≤w) (hN : w≤N) (P : Finset (Seed.Cell d))
    (hP : P.Nonempty) (hp : P ⊆ rectIndex d N w) (j : ℕ) (U : Finset (Seed.Cell d)) :
    let D := rectOwner (d:=d) (by omega : 0<w) hN
    let I := rectIndex d N w
    let η := collarWeight (ownedSites D (tube I P (j+8))) w
    collarTransitionEdges (ownedBonds D U) η ⊆ ownedBonds D (tube I P (j+13) \ tube I P (j+8)) := by
  intro D I η e he
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
  have hr := transition_owner_shell hw hN P hP hp j (ownedBonds D U) (physicalBond s) s.1 he (physicalBond_incident s)
  exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hs).2.1,hr⟩,rfl⟩

end
end RFHeisenberg.Collar
