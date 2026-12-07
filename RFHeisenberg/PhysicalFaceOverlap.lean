import RFHeisenberg.PhysicalFaceWinding
import RFHeisenberg.PinnedNeighbors

/-! Summing the physical face curl estimate over the entire relative
complex, including the faces at the lower and upper pins. -/
namespace RFHeisenberg.Wall
open Matrix
noncomputable section
variable {d N : ℕ}

private abbrev Dir (d : ℕ) := Fin d × Bool

private theorem next_square_sum (i : Fin d) (f : Site d N → ℝ) :
    (∑ x, ((nextSite x i).elim 0 f)^2) ≤ ∑ y, (f y)^2 := by
  classical
  have hrow (x : Site d N) : ((nextSite x i).elim 0 f)^2 =
      ∑ y, if nextSite x i = some y then f y ^ 2 else 0 := by
    cases h : nextSite x i <;> simp
  simp_rw [hrow, nextSite_inverse]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  cases h : prevSite y i <;> simp [sq_nonneg]

private theorem side_square_sum (u : PinnedEdgeSlot d N → ℝ) (i j : Dir d) :
    (∑ x, (sideRead u (sideEnd x i) j)^2) ≤ ∑ x, u (x,j)^2 := by
  obtain ⟨i,b⟩ := i
  cases b
  · simp [sideEnd,sideRead,Finset.sum_nonneg (f := fun x => (u (x,j))^2) (fun _ _ => sq_nonneg _)]
  · exact next_square_sum i (fun y => u (y,j))

private def rawFaceCost (u : PinnedEdgeSlot d N → ℝ) (v : Site d N × Dir d × Dir d) :=
  let x := v.1
  let i := v.2.1
  let j := v.2.2
  u (x,i)^2 + (sideRead u (sideEnd x i) j)^2 + (sideRead u (sideEnd x j) i)^2 + u (x,j)^2

theorem physical_face_overlap (u : PinnedEdgeSlot d N → ℝ) :
    (∑ F : RelativeFace d N, ∑ i, (faceEdges u F i)^2) ≤
      (8*(d:ℝ))*∑ e, (u e)^2 := by
  classical
  let E (i : Dir d) := ∑ x, u (x,i)^2
  have hcost (F : RelativeFace d N) : (∑ i, (faceEdges u F i)^2) = rawFaceCost u F.val := by
    simp [Fin.sum_univ_four,faceEdges,rawFaceCost]
  let inc : RelativeFace d N ↪ (Site d N × Dir d × Dir d) := ⟨Subtype.val,Subtype.val_injective⟩
  have hExtend : (∑ F : RelativeFace d N, rawFaceCost u F.val) ≤ ∑ v, rawFaceCost u v := by
    calc
      _ = ∑ v ∈ Finset.univ.map inc, rawFaceCost u v := (Finset.sum_map ..).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by dsimp [rawFaceCost]; positivity)
  have hpair (i j : Dir d) : (∑ x, rawFaceCost u (x,i,j)) ≤ 2*E i + 2*E j := by
    simp only [rawFaceCost,Finset.sum_add_distrib,E]
    linarith only [side_square_sum u i j,side_square_sum u j i]
  have hdir : (∑ i : Dir d, E i) = ∑ e, u e^2 := by
    simp only [E, Fintype.sum_prod_type (f := fun e : PinnedEdgeSlot d N => u e^2)]
    rw [Finset.sum_comm]
  calc
    _ = ∑ F : RelativeFace d N, rawFaceCost u F.val := Finset.sum_congr rfl (fun F _ => hcost F)
    _ ≤ _ := hExtend
    _ = ∑ i : Dir d, ∑ j : Dir d, ∑ x, rawFaceCost u (x,i,j) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type (f := fun v : Dir d × Dir d => rawFaceCost u (_,v))]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ ≤ ∑ i : Dir d, ∑ j : Dir d, (2*E i + 2*E j) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpair i j))
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum,Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,Nat.cast_mul,
        Nat.cast_ofNat,hdir]
      ring

/-- Common samplewise charge for the actual face-current term in (T.5).
The coefficient of the extensive gradient is uniform in the box side. -/
theorem winding_payment_all_faces (a : Config d N) (k : RelativeFace d N → ℝ) (t : ℝ)
    {η : ℝ} (hη : 0 < η) :
    (∑ F : RelativeFace d N, |t^2*k F*((relativeCurlMatrix d N *ᵥ Seed.labelBond a) F)|) ≤
      ((2/Real.pi)*η*(8*(d:ℝ)))*(∑ i, ∑ x, bondCost a i x) +
        (4*Real.pi/η^2)*t^6*(∑ F, |k F|^3) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun F _ => physical_face_winding_payment a F t (k F) hη)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  apply h.trans
  apply add_le_add_right
  rw [← labelBond_square_sum]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (physical_face_overlap (Seed.labelBond a))
      (show 0 ≤ (2/Real.pi)*η by positivity)

end
end RFHeisenberg.Wall
