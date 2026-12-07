import RFHeisenberg.RectangularCollarGeometry

/-! An exterior pin touched by the collar forces the exterior-shell axis to be zero. -/
namespace RFHeisenberg.Collar
open Seed KilledWalk
noncomputable section
variable {d N w : ℕ}

private theorem rectIndex_coord (b : Seed.Cell d) (hb : b∈rectIndex d N w) (i : Fin d) :
    0≤b i ∧ b i<(N/w:ℕ) := by
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hb
  change 0≤((q i).val:ℤ) ∧ ((q i).val:ℤ)<((N/w:ℕ):ℤ)
  exact ⟨Int.natCast_nonneg _,by exact_mod_cast (q i).isLt⟩

private theorem exterior_coordinate (z : Block.LatticePoint d)
    (hz : z ∉ Set.range (gridSite (d:=d) (N:=N))) : ∃ i, z i<0 ∨ (N:ℤ)≤z i := by
  by_contra! h
  apply hz
  let x : Site d N := fun i => ⟨(z i).toNat,by have := h i; omega⟩
  exact ⟨x,by funext i; simp [x,gridSite,(h i).1]⟩

private theorem upper_face_close (hw : 0<w) (hN : w≤N) (x : Fin N)
    (hx : (N:ℤ)-x.val < 3*(w:ℤ)) :
    ((N/w:ℕ):ℤ) ≤ ((Wall.owner hw hN x).val:ℤ)+4 := by
  let a := Wall.owner hw hN x
  change _ ≤ (a.val:ℤ)+4
  by_cases he : a.val+1=N/w
  · omega
  have hx' := Wall.lt_owner_end hw hN x
  change x.val < a.val*w + Wall.width N w a at hx'
  rw [Wall.width,if_neg he] at hx'
  have hxb : (x.val:ℤ) < (a.val:ℤ)*w+w := by exact_mod_cast hx'
  have hm : ((N/w:ℕ):ℤ)*w ≤ (N:ℤ) := by exact_mod_cast Nat.div_mul_le_self N w
  by_contra! hn
  have hg := mul_le_mul_of_nonneg_right hn.le (Nat.cast_nonneg w : (0:ℤ)≤w)
  nlinarith only [hg,hxb,hm,hx]

private theorem lower_face_close (hw : 0<w) (hN : w≤N) (x : Fin N)
    (hx : (x.val:ℤ)<3*(w:ℤ)) : ((Wall.owner hw hN x).val:ℤ) ≤ 2 := by
  have hl : ((Wall.owner hw hN x).val:ℤ)*w ≤ (x.val:ℤ) := by exact_mod_cast Wall.owner_start_le hw hN x
  by_contra! hn
  have hm := mul_le_mul_of_nonneg_right (show (3:ℤ)≤(Wall.owner hw hN x).val by omega)
    (Nat.cast_nonneg w : (0:ℤ)≤w)
  omega

/-- Given an exterior fine site less than three physical widths from the core,
there is a coarse exterior point in the four-layer shell, on a coordinate ray
in an infinite complementary component. This includes cores meeting a box face. -/
theorem touched_pin_exterior_witness (hw : 0<w) (hN : w≤N) (A : Finset (Seed.Cell d))
    (hA : A ⊆ rectIndex d N w) (hn : (ownedSites (rectOwner hw hN) A).Nonempty)
    (z : Block.LatticePoint d) (hz : z ∉ Set.range (gridSite (d:=d) (N:=N)))
    (hη : collarWeight (ownedSites (rectOwner hw hN) A) w z < 1) :
    ∃ a ∈ A, ∃ b : Seed.Cell d, ∃ hb : b∉A, b∉rectIndex d N w ∧ b∈cube a 4 ∧
      ((((Chaining.latticeGraph d).induce (A : Set (Seed.Cell d))ᶜ).connectedComponentMk
        ⟨b,hb⟩).supp).Infinite := by
  have hwR : (0:ℝ)<w := Nat.cast_pos.mpr hw
  have hdist := lt_of_not_ge (mt (collarWeight_one (ownedSites (rectOwner hw hN) A) hwR) hη.ne)
  obtain ⟨v,hv,he⟩ := coreDistance_attained _ hn z
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  let a := rectOwner hw hN x
  have ha : a∈A := (Finset.mem_filter.mp hx).2
  have hidx := rectOwner_mem hw hN x
  obtain ⟨i,hi⟩ := exterior_coordinate z hz
  have hc : |z i-gridSite x i| < (3:ℤ)*w := by
    rw [he] at hdist
    let Y (v : Block.LatticePoint d) := fun k => (v k:ℝ)
    change dist (Y z) (Y (gridSite x)) < _ at hdist
    have h := (dist_le_pi_dist (Y z) (Y (gridSite x)) i).trans_lt hdist
    rw [Real.dist_eq] at h
    dsimp only [Y] at h
    exact_mod_cast h
  have hc' := abs_lt.mp hc
  have ha' := rectIndex_coord a hidx i
  obtain ⟨v,hv,hnear,hout⟩ : ∃ v : ℤ, (v = -1 ∨ v=(N/w:ℕ)) ∧
      a i-4 ≤ v ∧ v ≤ a i+4 := by
    rcases hi with hi | hi
    · have hp := lower_face_close hw hN (x i) (by change gridSite x i < _; omega)
      change a i ≤ 2 at hp
      refine ⟨-1,Or.inl rfl,?_,?_⟩ <;> omega
    · have hp := upper_face_close hw hN (x i) (by change (N:ℤ)-gridSite x i < _; omega)
      change ((N/w:ℕ):ℤ) ≤ a i+4 at hp
      refine ⟨(N/w:ℕ),Or.inr rfl,?_,?_⟩ <;> omega
  let b := Function.update a i v
  have hbi : b i=v := Function.update_self ..
  have hb : b∉rectIndex d N w := by
    intro hh
    have := rectIndex_coord b hh i
    rcases hv with e|e <;> omega
  have hcub : b∈cube a 4 := by
    apply (mem_cube ..).2
    intro k
    by_cases hk : k=i
    · subst k; exact ⟨by simpa [hbi] using hnear,by simpa [hbi] using hout⟩
    · simp [b,hk]
  have hbA : b∉A := fun h => hb (hA h)
  refine ⟨a,ha,b,hbA,hb,hcub,boundary_block_in_infinite_component A b hbA i ?_⟩
  rcases hv with e|e
  · right; intro q hq; have := rectIndex_coord q (hA hq) i; omega
  · left; intro q hq; have := rectIndex_coord q (hA hq) i; omega

/-- A common axis on the six-layer boundary of the infinite complementary
components agrees with the prescribed zero axis if the collar touches a pin. -/
theorem touched_pin_axis_zero (hw : 0<w) (hN : w≤N) (A : Finset (Seed.Cell d))
    (hA : A ⊆ rectIndex d N w) (hn : (ownedSites (rectOwner hw hN) A).Nonempty)
    (axis : Seed.Cell d → Real.Angle) (p : Real.Angle)
    (hext : ∀ b ∉ rectIndex d N w, axis b=0)
    (hcoh : ∀ (b : Seed.Cell d) (hb : b∉A), (∃ a∈A, b∈cube a 6) →
      ((((Chaining.latticeGraph d).induce (A : Set (Seed.Cell d))ᶜ).connectedComponentMk
        ⟨b,hb⟩).supp).Infinite → axis b=p)
    (z : Block.LatticePoint d) (hz : z ∉ Set.range (gridSite (d:=d) (N:=N)))
    (hη : collarWeight (ownedSites (rectOwner hw hN) A) w z < 1) : p=0 := by
  obtain ⟨a,ha,b,hb,hout,h4,hinf⟩ := touched_pin_exterior_witness hw hN A hA hn z hz hη
  have h6 : b∈cube a 6 := (mem_cube ..).2 fun i => by have := (mem_cube ..).1 h4 i; omega
  exact (hcoh b hb ⟨a,ha,h6⟩ hinf).symm.trans (hext b hout)

/-- The exact trace disjunction used in the finite-volume circle collar trial. -/
theorem exterior_trace_or_zero_axis (hw : 0<w) (hN : w≤N) (A : Finset (Seed.Cell d))
    (hA : A ⊆ rectIndex d N w) (hn : (ownedSites (rectOwner hw hN) A).Nonempty)
    (axis : Seed.Cell d → Real.Angle) (p : Real.Angle)
    (hext : ∀ b ∉ rectIndex d N w, axis b=0)
    (hcoh : ∀ (b : Seed.Cell d) (hb : b∉A), (∃ a∈A, b∈cube a 6) →
      ((((Chaining.latticeGraph d).induce (A : Set (Seed.Cell d))ᶜ).connectedComponentMk
        ⟨b,hb⟩).supp).Infinite → axis b=p) :
    ∀ z ∉ Set.range (gridSite (d:=d) (N:=N)), collarWeight (ownedSites (rectOwner hw hN) A) w z=1 ∨ p=0 := by
  intro z hz
  rcases (collarWeight_bounds (ownedSites (rectOwner hw hN) A) w z).2.lt_or_eq with h | h
  · exact Or.inr (touched_pin_axis_zero hw hN A hA hn axis p hext hcoh z hz h)
  · exact Or.inl h

end
end RFHeisenberg.Collar
