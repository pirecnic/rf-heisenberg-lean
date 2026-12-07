import RFHeisenberg.PhysicalCollarOwnership
import RFHeisenberg.WallPartition

/-! Single-axis selection and its exact payment on each cell of the physical partition. -/

namespace RFHeisenberg.Collar
open scoped BigOperators
noncomputable section
variable {d N w : ℕ}

def blockIndex (j : Wall.Cell d N w) : Seed.Cell d := fun i => (j i).val

def rectangularOwner (hw : 0<w) (hN : w≤N) (x : Site d N) : Seed.Cell d :=
  blockIndex (fun i => Wall.owner hw hN (x i))

theorem blockIndex_inj : Function.Injective (blockIndex (d:=d) (N:=N) (w:=w)) := by
  intro i j h
  funext t
  apply Fin.ext
  simpa [blockIndex] using congrFun h t

@[simp] theorem rectangularOwner_embed (hw : 0<w) (hN : w≤N)
    (j : Wall.Cell d N w) (k : Wall.Shape j) :
    rectangularOwner hw hN (Wall.embed j k)=blockIndex j := by
  funext i
  simp [rectangularOwner,blockIndex,Wall.embed,Wall.owner_vertex]

theorem sum_rectangular_block (hw : 0<w) (hN : w≤N) (j : Wall.Cell d N w)
    (v : Site d N → ℝ) :
    (∑ x : Site d N, if rectangularOwner hw hN x=blockIndex j then v x else 0)=
      ∑ k : Wall.Shape j, v (Wall.embed j k) := by
  classical
  rw [← Wall.sum_blocks hw hN]
  simp only [rectangularOwner_embed,blockIndex_inj.eq_iff]
  have hv (i : Wall.Cell d N w) : (∑ k : Wall.Shape i,
      if i=j then v (Wall.embed i k) else 0)=
      (if i=j then ∑ k : Wall.Shape i, v (Wall.embed i k) else 0) := by
    by_cases h : i=j <;> simp [h]
  simp_rw [hv]
  simp

private theorem slot_pair_sum (a : Config d N) (x : Site d N) (i : Fin d) :
    (∑ b : Bool, (Seed.labelBond a (x,i,b))^2) = Wall.bondCost a i x := by
  classical
  rw [Fintype.sum_bool]
  by_cases h : (x i).val=0 <;>
    simp [h,Seed.labelBond,Wall.bondCost,principalBond_sq_dist,add_comm]

/-- The actual owned exchange includes every internal edge of the rectangle and
the incident upper or lower pin whenever that endpoint lies on the physical face. -/
theorem rectangular_labelCost_eq (a : Config d N) (hw : 0<w) (hN : w≤N)
    (j : Wall.Cell d N w) :
    Seed.labelCost a w (rectangularOwner hw hN) (fun e => rectangularOwner hw hN e.1)
      (blockIndex j) =
      (∑ i, ∑ k : Wall.Shape j, Wall.bondCost a i (Wall.embed j k)) +
      (w:ℝ)⁻¹^2*∑ k : Wall.Shape j, (Metric.infDist (a (Wall.embed j k)) fourWells)^2 := by
  classical
  unfold Seed.labelCost
  rw [sum_rectangular_block hw hN j,Finset.sum_comm (s:=Finset.univ (α:=Fin d))
    (t:=Finset.univ (α:=Wall.Shape j))]
  congr 1
  rw [Fintype.sum_prod_type]
  have hx (x : Site d N) :
      (∑ s : Fin d × Bool, if rectangularOwner hw hN x=blockIndex j then
        (Seed.labelBond a (x,s))^2 else 0) =
      (if rectangularOwner hw hN x=blockIndex j then ∑ i, Wall.bondCost a i x else 0) := by
    by_cases h : rectangularOwner hw hN x=blockIndex j
    · simp only [h,if_true,Fintype.sum_prod_type,slot_pair_sum]
    · simp [h]
  simp_rw [hx]
  exact sum_rectangular_block hw hN j _

/-- The four-well axis from the Poincaré estimate pays for all the selected-axis
deviations on its physical rectangle, through its actual block energy. -/
theorem exists_rectangular_block_axis (a : Config d N) (hw : 0<w) (hN : w≤N)
    (j : Wall.Cell d N w) :
    ∃ p ∈ fourWells, (w:ℝ)⁻¹^2*∑ k : Wall.Shape j, dist (a (Wall.embed j k)) p ^ 2 ≤
      (32*(d:ℝ)+2)*Seed.labelCost a w (rectangularOwner hw hN)
        (fun e => rectangularOwner hw hN e.1) (blockIndex j) := by
  classical
  letI : Nonempty (Wall.Shape j) := ⟨fun i => ⟨0,hw.trans_le (Wall.width_bounds hw (j i)).1⟩⟩
  obtain ⟨p,hp,h⟩ := Seed.exists_block_axis (fun z : Wall.Shape j => a (Wall.embed j z))
    (2*w) (fun i => (Wall.width_bounds hw (j i)).2.le)
  refine ⟨p,hp,?_⟩
  rw [rectangular_labelCost_eq a hw hN j]
  let E := ∑ i, ∑ k : Wall.Shape j, Wall.bondCost a i (Wall.embed j k)
  let V := ∑ k : Wall.Shape j, (Metric.infDist (a (Wall.embed j k)) fourWells)^2
  have hEi := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun k _ => Wall.internal_edge_le a j i k))
  have hE : 0≤E := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    add_nonneg (sq_nonneg _) (ite_nonneg (sq_nonneg _) le_rfl)
  have hV : 0≤V := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hd : 0≤(d:ℝ) := Nat.cast_nonneg _
  have hw' : 0<(w:ℝ) := by exact_mod_cast hw
  have hpay := h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hEi
    (by positivity)) _)
  have hscaled := mul_le_mul_of_nonneg_left hpay (sq_nonneg ((w:ℝ)⁻¹))
  change _ ≤ (w:ℝ)⁻¹^2*(8*(d:ℝ)*((2*w:ℕ):ℝ)^2*E+2*V) at hscaled
  refine hscaled.trans ?_
  change _ ≤ (32*(d:ℝ)+2)*(E+(w:ℝ)⁻¹^2*V)
  push_cast
  field_simp [hw'.ne']
  nlinarith only [mul_nonneg hd hV,mul_nonneg hE (sq_nonneg (w:ℝ))]

/-- Translating the spin by a quarter turn preserves its exact four-well cost. -/
theorem infDist_add_axis (a p : Real.Angle) (hp : p ∈ fourWells) :
    Metric.infDist (a+p) fourWells=Metric.infDist a fourWells := by
  obtain ⟨i,rfl⟩ := hp
  induction a using Real.Angle.induction_on with
  | h x =>
    rw [← Real.Angle.coe_add,infDist_fourWells,infDist_fourWells]
    apply congrArg abs
    have hπ := Real.pi_div_two_pos
    have hdiv : (x+(i.val:ℝ)*(Real.pi/2))/(Real.pi/2)=x/(Real.pi/2)+(i.val:ℤ) := by
      push_cast
      field_simp [hπ.ne']
    unfold quarterResidual
    rw [hdiv,round_add_intCast]
    push_cast
    ring

theorem infDist_rotate_between_axes (a p q : Real.Angle) (hp : p ∈ fourWells)
    (hq : q ∈ fourWells) :
    Metric.infDist (a-q+p) fourWells=Metric.infDist a fourWells := by
  rw [infDist_add_axis _ _ hp]
  simpa using (infDist_add_axis (a-q) q hq).symm

theorem principalBond_rotate (a b p q : Real.Angle) :
    principalBond (a-q+p) (b-q+p)=principalBond a b := by
  unfold principalBond
  rw [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]

/-- The rotated selected-axis errors in any family of physical rectangles are paid
by the owned energies of precisely those rectangles. -/
theorem selected_axes_payment (a : Config d N) (hw : 0<w) (hN : w≤N) :
    ∃ axes : Wall.Cell d N w → Real.Angle, (∀ j, axes j ∈ fourWells) ∧
      ∀ (J : Finset (Wall.Cell d N w)) (p : Real.Angle),
      (w:ℝ)⁻¹^2 * (∑ j ∈ J, ∑ k : Wall.Shape j,
        chordSquared (a (Wall.embed j k)-axes j+p) p) ≤
      (32*(d:ℝ)+2)*∑ c ∈ J.image blockIndex, Seed.labelCost a w (rectangularOwner hw hN)
        (fun e => rectangularOwner hw hN e.1) c := by
  classical
  choose axes haxis hbound using exists_rectangular_block_axis a hw hN
  refine ⟨axes,haxis,?_⟩
  intro J p
  rw [Finset.sum_image (fun _ _ _ _ h => blockIndex_inj h),Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  apply le_trans _ (hbound j)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro k _
  have h := chord_le_principalBond_sq (a (Wall.embed j k)-axes j+p) p
  rw [principalBond_sq_dist] at h
  simpa [dist_eq_norm] using h

end
end RFHeisenberg.Collar
