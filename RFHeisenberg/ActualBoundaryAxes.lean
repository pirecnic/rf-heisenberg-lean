import RFHeisenberg.ActualTouchingAxes

/-! The pinned physical bonds force the axis on a good boundary block to be zero. -/

namespace RFHeisenberg.Collar
open scoped BigOperators
noncomputable section
variable {d N w : ℕ}

private theorem face_pin (a : Config d N) (x : Site d N) (i : Fin d)
    (h : (x i).val=0 ∨ (x i).val+1=N) : dist (a x) 0^2 ≤ Wall.bondCost a i x := by
  rcases h with h|h
  · simp only [Wall.bondCost,h,if_true]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · simp only [Wall.bondCost,nextSite,dif_neg (show ¬(x i).val+1<N by omega),pinnedValue]
    exact le_add_of_nonneg_right (ite_nonneg (sq_nonneg _) le_rfl)

private theorem boundary_coord (hw : 0<w) (j : Wall.Cell d N w) (i : Fin d)
    (h : (j i).val=0 ∨ (j i).val+1=N/w) :
    ∃ b : Fin (Wall.width N w (j i)), ∀ x : Wall.Shape j,
      ((Wall.embed j (Function.update x i b)) i).val=0 ∨
      ((Wall.embed j (Function.update x i b)) i).val+1=N := by
  have hl := hw.trans_le (Wall.width_bounds hw (j i)).1
  rcases h with h|h
  · refine ⟨⟨0,hl⟩,fun x => Or.inl ?_⟩
    simp [Wall.embed,Wall.vertex,h]
  · refine ⟨⟨Wall.width N w (j i)-1,by omega⟩,fun x => Or.inr ?_⟩
    have hs := Nat.mod_add_div N w
    rw [Nat.mul_comm w (N/w),← h,Nat.add_one_mul] at hs
    simp only [Wall.embed,Wall.vertex,Function.update_self]
    rw [Wall.width,if_pos h] at hl ⊢
    omega

/-- The sum of squared geodesic deviations to the pin on a physical boundary
block costs at most sixteen times its own block energy after normalization. -/
theorem boundary_zero_payment (a : Config d N) (hw : 0<w) (hN : w≤N) (j : Wall.Cell d N w)
    (i : Fin d) (hface : (j i).val=0 ∨ (j i).val+1=N/w) :
    (w:ℝ)⁻¹^2*(∑ x : Wall.Shape j, dist (a (Wall.embed j x)) 0^2) ≤
      16*rectCost a hw hN (blockIndex j) := by
  classical
  obtain ⟨b,hb⟩ := boundary_coord hw j i hface
  let u := fun x : Wall.Shape j => a (Wall.embed j x)
  let g := fun x : Wall.Shape j => Wall.bondCost a i (Wall.embed j x)
  let n : ℝ := Wall.width N w (j i)
  have hg (x) : 0≤g x := add_nonneg (sq_nonneg _) (ite_nonneg (sq_nonneg _) le_rfl)
  have hn : 0≤n := Nat.cast_nonneg _
  have hn₁ : 1≤n := by
    dsimp only [n]
    exact_mod_cast (show 1≤Wall.width N w (j i) from hw.trans_le (Wall.width_bounds hw (j i)).1)
  have hs (x : Wall.Shape j) : dist (u x) 0^2 ≤
      (2*n+2)*∑ b', g (Function.update x i b') := by
    let y := Function.update x i b
    have hd := Block.coordinate_dist_sq u i x b
    have he := Finset.sum_le_sum (s:=Finset.univ) (fun c _ =>
      Wall.internal_edge_le a j i (Function.update x i c))
    have hd' : dist (u x) (u y)^2 ≤ n*∑ c, g (Function.update x i c) :=
      hd.trans (mul_le_mul_of_nonneg_left he hn)
    have hp := face_pin a (Wall.embed j y) i (hb x)
    have hp' : dist (u y) 0^2 ≤ ∑ c, g (Function.update x i c) :=
      hp.trans (Finset.single_le_sum (fun c _ => hg (Function.update x i c)) (Finset.mem_univ b))
    have ht := pow_le_pow_left₀ dist_nonneg (dist_triangle (u x) (u y) 0) 2
    nlinarith only [ht,sq_nonneg (dist (u x) (u y)-dist (u y) 0),hd',hp']
  have hs' := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => hs x)
  rw [← Finset.mul_sum,Block.sum_lines] at hs'
  have hwR := (Nat.cast_pos (α:=ℝ)).mpr hw
  have hn₂ : n ≤ 2*(w:ℝ) := by
    dsimp only [n]
    exact_mod_cast (Wall.width_bounds hw (j i)).2.le
  have hnSq := pow_le_pow_left₀ hn hn₂ 2
  have hcoeff : (2*n+2)*n ≤ 16*(w:ℝ)^2 := by
    nlinarith only [hnSq,mul_nonneg hn (sub_nonneg.mpr hn₁)]
  have hg' : 0≤∑ x, g x := Finset.sum_nonneg fun x _ => hg x
  have hraw : (∑ x, dist (u x) 0^2) ≤ (16*(w:ℝ)^2)*(∑ x, g x) := by
    rw [← mul_assoc] at hs'
    exact hs'.trans (mul_le_mul_of_nonneg_right hcoeff hg')
  have hscaled := mul_le_mul_of_nonneg_left hraw (sq_nonneg ((w:ℝ)⁻¹))
  change _ ≤ 16*rectCost a hw hN (blockIndex j)
  apply hscaled.trans
  rw [show (w:ℝ)⁻¹^2*((16*(w:ℝ)^2)*∑ x, g x)=16*∑ x, g x by field_simp]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [rectCost,rectangular_labelCost_eq]
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  exact Finset.single_le_sum (f:=fun c => ∑ x : Wall.Shape j, Wall.bondCost a c (Wall.embed j x))
    (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    add_nonneg (sq_nonneg _) (ite_nonneg (sq_nonneg _) le_rfl))) (Finset.mem_univ i)

/-- The same threshold as for touching blocks forces the selected axis to zero
when the block meets either pinned physical face in at least one coordinate. -/
theorem actual_boundary_axis_zero (hd : 2≤d) (a : Config d N) (hw : 0<w) (hN : w≤N)
    (j : Wall.Cell d N w) (i : Fin d) (hface : (j i).val=0 ∨ (j i).val+1=N/w)
    {p : Real.Angle} (hp : p∈fourWells)
    (hcost : (w:ℝ)⁻¹^2*(∑ x : Wall.Shape j, dist (a (Wall.embed j x)) p^2) ≤
      (32*(d:ℝ)+2)*rectCost a hw hN (blockIndex j))
    (hsmall : Seed.seedCost (rectIndex d N w) (rectCost a hw hN) (blockIndex j) <
      axisThreshold d*(w:ℝ)^(d-2)) : p=0 := by
  obtain ⟨hδ,sep⟩ := Classical.choose_spec Seed.fourWells_separated
  have h₀ : (0:Real.Angle)∈fourWells := ⟨(0:Fin 4),by simp⟩
  have hbound := Touching.block_cost_le a hw hN j j ((Seed.mem_cube ..).2 (fun _ => by omega))
  apply Touching.agree_of_small hd hw j a hp h₀ hδ sep hsmall
  · exact hcost.trans (mul_le_mul_of_nonneg_left hbound (by positivity))
  · have hD : 0≤rectCost a hw hN (blockIndex j) := Seed.labelCost_nonneg ..
    have hdR : (2:ℝ)≤d := by exact_mod_cast hd
    apply (boundary_zero_payment a hw hN j i hface).trans
    exact (mul_le_mul_of_nonneg_right (by linarith only [hdR]) hD).trans
      (mul_le_mul_of_nonneg_left hbound (by positivity))

/-- A touching coarse point outside the rectangular index detects a physical face,
including diagonal contacts across edges and corners. -/
theorem boundary_face_of_exterior_contact (j : Wall.Cell d N w) (v : Seed.Cell d)
    (hv : v∉rectIndex d N w) (h : v∈Seed.cube (blockIndex j) 1) :
    ∃ i, (j i).val=0 ∨ (j i).val+1=N/w := by
  classical
  by_contra! hn
  have hr (i : Fin d) : 0≤v i ∧ v i<(N/w:ℕ) := by
    have hi := (Seed.mem_cube ..).1 h i
    change ((j i).val:ℤ)-1 ≤ v i ∧ v i ≤ ((j i).val:ℤ)+1 at hi
    have hj := (j i).isLt
    have hf := hn i
    omega
  let b : Wall.Cell d N w := fun i => ⟨(v i).toNat,by have := hr i; omega⟩
  apply hv
  apply Finset.mem_image.mpr
  refine ⟨b,Finset.mem_univ _,?_⟩
  funext i
  exact Int.toNat_of_nonneg (hr i).1

theorem actual_exterior_contact_axis_zero (hd : 2≤d) (a : Config d N) (hw : 0<w) (hN : w≤N)
    (j : Wall.Cell d N w) (v : Seed.Cell d) (hv : v∉rectIndex d N w)
    (h : v∈Seed.cube (blockIndex j) 1) {p : Real.Angle} (hp : p∈fourWells)
    (hcost : (w:ℝ)⁻¹^2*(∑ x : Wall.Shape j, dist (a (Wall.embed j x)) p^2) ≤
      (32*(d:ℝ)+2)*rectCost a hw hN (blockIndex j))
    (hsmall : Seed.seedCost (rectIndex d N w) (rectCost a hw hN) (blockIndex j) <
      axisThreshold d*(w:ℝ)^(d-2)) : p=0 := by
  obtain ⟨i,hi⟩ := boundary_face_of_exterior_contact j v hv h
  exact actual_boundary_axis_zero hd a hw hN j i hi hp hcost hsmall

end
end RFHeisenberg.Collar
