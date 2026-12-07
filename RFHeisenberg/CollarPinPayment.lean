import RFHeisenberg.PhysicalCollarOwnership

/-! Charging exterior collar endpoints to the physical bond and its interior endpoint. -/
namespace RFHeisenberg.Collar
open KilledWalk
open scoped BigOperators
noncomputable section
variable {d N : ℕ}

private theorem chord_le_dist_sq (a b : Real.Angle) : chordSquared a b ≤ dist a b^2 :=
  (chord_le_principalBond_sq a b).trans_eq (principalBond_sq_dist a b)

private theorem chord_via_endpoint (a b p : Real.Angle) :
    chordSquared a p ≤ 2*(principalBond a b)^2+2*dist b p^2 := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle a b p) 2
  rw [principalBond_sq_dist]
  nlinarith only [chord_le_dist_sq a p,h,sq_nonneg (dist a b-dist b p)]

/-- For a physical bond the exterior endpoint is paid for by the interior endpoint
and the bond difference. The number of bonds charged to a single site is at most `2d`.
The input values on the exterior are arbitrary. -/
theorem collar_pin_payment (E : Finset (Block.LatticeBond d)) (T Q : Finset (Block.LatticePoint d))
    (u : Block.LatticePoint d → Real.Angle) (p : Real.Angle) (hT : T ⊆ Q)
    (hE : ∀ e ∈ E, e.1 ∈ Q ∨ Block.bondTip e ∈ Q) :
    let S := (E.image Prod.fst ∪ E.image Block.bondTip) ∪ T
    (∑ z ∈ S, chordSquared (u z) p) ≤ (1+4*(d:ℝ))*(∑ z ∈ S ∩ Q, dist (u z) p^2) +
      2*∑ e ∈ E, (principalBond (u e.1) (u (Block.bondTip e)))^2 := by
  classical
  intro S
  let c (z : Block.LatticePoint d) := chordSquared (u z) p
  let f (z : Block.LatticePoint d) := dist (u z) p^2
  let g (e : Block.LatticeBond d) := (principalBond (u e.1) (u (Block.bondTip e)))^2
  let pin (e : Block.LatticeBond d) := if e.1∈Q then Block.bondTip e else e.1
  let anchor (e : Block.LatticeBond d) := if e.1∈Q then e.1 else Block.bondTip e
  have hc (z) : 0≤c z := by dsimp [c,chordSquared]; positivity
  have hf (z) : 0≤f z := sq_nonneg _
  have hanchor (e) (he : e∈E) : anchor e ∈ S ∩ Q := by
    by_cases ha : e.1∈Q
    · rw [show anchor e=e.1 from if_pos ha]
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left T
        (Finset.mem_union_left (E.image Block.bondTip) (Finset.mem_image_of_mem Prod.fst he)),ha⟩
    · rw [show anchor e=Block.bondTip e from if_neg ha]
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left T
        (Finset.mem_union_right (E.image Prod.fst) (Finset.mem_image_of_mem Block.bondTip he)),
        (hE e he).resolve_left ha⟩
  have hinc (e) : Block.Incident (anchor e) e := by
    by_cases ha : e.1∈Q <;> simp [anchor,ha,Block.Incident]
  have hcovered : S \ Q ⊆ E.image pin := by
    intro z hz
    obtain ⟨hs,hq⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_union.mp hs with hend | ht
    · rcases Finset.mem_union.mp hend with hb | ht
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hb
        exact Finset.mem_image.mpr ⟨e,he,if_neg hq⟩
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_image.mpr ⟨e,he,if_pos ((hE e he).resolve_right hq)⟩
    · exact False.elim (hq (hT ht))
  have hb (e : Block.LatticeBond d) : c (pin e) ≤ 2*g e+2*f (anchor e) := by
    by_cases h : e.1∈Q
    · simpa only [c,f,g,pin,anchor,if_pos h,principalBond_sq_dist,dist_comm (u (Block.bondTip e)) (u e.1)]
        using chord_via_endpoint (u (Block.bondTip e)) (u e.1) p
    · simpa only [c,f,g,pin,anchor,if_neg h] using chord_via_endpoint (u e.1) (u (Block.bondTip e)) p
  have multiplicity := Block.sum_face_charges_le E (S∩Q) (fun e => {anchor e}) id f
    (fun z _ => hf z) (fun e he => Finset.singleton_subset_iff.mpr (hanchor e he)) (by
      intro e _ z hz
      obtain rfl := Finset.mem_singleton.mp hz
      exact hinc e)
  simp only [Finset.sum_singleton] at multiplicity
  have houter : (∑ z ∈ S \ Q, c z) ≤ 2*∑ e ∈ E, g e + 2*(2*(d:ℝ)) * ∑ z ∈ S∩Q, f z := by
    calc
      _ ≤ ∑ z ∈ E.image pin, c z := Finset.sum_le_sum_of_subset_of_nonneg hcovered (fun i _ _ => hc i)
      _ ≤ ∑ e ∈ E, c (pin e) := Finset.sum_image_le_of_nonneg (fun z _ => hc z)
      _ ≤ ∑ e ∈ E, (2*g e+2*f (anchor e)) := Finset.sum_le_sum fun e _ => hb e
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        linarith
  have hinner : (∑ z ∈ S∩Q, c z) ≤ ∑ z ∈ S∩Q, f z :=
    Finset.sum_le_sum fun z _ => chord_le_dist_sq (u z) p
  change (∑ z ∈ S, c z) ≤ (1+4*(d:ℝ))*(∑ z ∈ S∩Q, f z)+2*∑ e ∈ E, g e
  have hsplit := Finset.sum_inter_add_sum_diff S Q c
  linarith only [hsplit,houter,hinner]

/-- Exterior point payment for the actual pinned bonds and any subset of
the owned interior sites. This includes pins having unchanged outer trace. -/
theorem physical_collar_pin_payment (D : Site d N → Seed.Cell d) (U : Finset (Seed.Cell d))
    (E : Finset (Block.LatticeBond d)) (T : Finset (Block.LatticePoint d))
    (hE : E ⊆ ownedBonds D U) (hT : T ⊆ ownedSites D U)
    (u : Block.LatticePoint d → Real.Angle) (p : Real.Angle) :
    let S := (E.image Prod.fst ∪ E.image Block.bondTip) ∪ T
    let Q := (Finset.univ : Finset (Site d N)).image gridSite
    (∑ z ∈ S, chordSquared (u z) p) ≤ (1+4*(d:ℝ))*(∑ z ∈ S∩Q, dist (u z) p^2) +
      2*∑ e ∈ E, (principalBond (u e.1) (u (Block.bondTip e)))^2 := by
  let Q := (Finset.univ : Finset (Site d N)).image gridSite
  apply collar_pin_payment E T Q u p
  · intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (hT hz)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro e he
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp (hE he)
    have hm : gridSite s.1 ∈ Q := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rcases physicalBond_incident s with h | h
    · exact Or.inl (h ▸ hm)
    · exact Or.inr (h ▸ hm)

end
end RFHeisenberg.Collar
