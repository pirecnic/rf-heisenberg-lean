import RFHeisenberg.PinnedNeighbors

/-! Uniform absolute row and column sums of the physical incidence matrix. -/
namespace RFHeisenberg
noncomputable section
variable {d N : ℕ}

theorem pinnedIncidence_forward (x y : Site d N) (i : Fin d) :
    pinnedIncidence d N (y,i,true) x = (if y=x then (1:ℝ) else 0) -
      (if nextSite y i=some x then 1 else 0) := by
  change (if y=x then (1:ℝ) else 0) - (nextSite y i).elim 0 (fun z => if z=x then (1:ℝ) else 0) = _
  cases nextSite y i <;> simp

theorem pinnedIncidence_lower (x y : Site d N) (i : Fin d) :
    pinnedIncidence d N (y,i,false) x =
      (if (y i).val=0 then (if y=x then (1:ℝ) else 0) else 0) := rfl

private theorem forward_abs (x y : Site d N) (i : Fin d) :
    |pinnedIncidence d N (y,i,true) x| ≤ (if y=x then (1:ℝ) else 0) +
      (if nextSite y i=some x then 1 else 0) := by
  rw [pinnedIncidence_forward]
  split_ifs <;> norm_num

private theorem lower_abs (x y : Site d N) (i : Fin d) :
    |pinnedIncidence d N (y,i,false) x| ≤ (if y=x then (1:ℝ) else 0) := by
  rw [pinnedIncidence_lower]
  split_ifs <;> norm_num

theorem pinnedIncidence_row_mass (e : PinnedEdgeSlot d N) :
    ∑ x, |pinnedIncidence d N e x| ≤ 2 := by
  rcases e with ⟨y,i,b⟩
  cases b
  · apply (Finset.sum_le_sum (s:=Finset.univ) fun x _ => lower_abs x y i).trans
    simp
  · apply (Finset.sum_le_sum (s:=Finset.univ) fun x _ => forward_abs x y i).trans
    rw [Finset.sum_add_distrib]
    cases nextSite y i <;> simp <;> norm_num

theorem pinnedIncidence_column_mass (x : Site d N) :
    ∑ e, |pinnedIncidence d N e x| ≤ 3*(d:ℝ) := by
  have h (i : Fin d) : ∑ y, ∑ b : Bool, |pinnedIncidence d N (y,i,b) x| ≤ 3 := by
    simp only [Fintype.sum_bool,Finset.sum_add_distrib]
    have hp := Finset.sum_le_sum (s:=Finset.univ) fun y _ => forward_abs x y i
    have hm := Finset.sum_le_sum (s:=Finset.univ) fun y _ => lower_abs x y i
    simp only [Finset.sum_add_distrib,nextSite_inverse] at hp
    cases hprev : prevSite x i <;> simp [hprev] at hp hm <;> linarith
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

def incidentNeighborWeight (x y : Site d N) : ℝ :=
  ∑ e, |pinnedIncidence d N e x| * |pinnedIncidence d N e y|

theorem incidentNeighborWeight_nonneg (x y : Site d N) : 0 ≤ incidentNeighborWeight x y :=
  Finset.sum_nonneg (s:=Finset.univ) (fun (e : PinnedEdgeSlot d N) _ =>
    mul_nonneg (abs_nonneg (pinnedIncidence d N e x)) (abs_nonneg (pinnedIncidence d N e y)))

theorem incidentNeighborWeight_mass (x : Site d N) : ∑ y, incidentNeighborWeight x y ≤ 6*(d:ℝ) := by
  unfold incidentNeighborWeight
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum]
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun e _ =>
    mul_le_mul_of_nonneg_left (pinnedIncidence_row_mass e) (abs_nonneg (pinnedIncidence d N e x)))
  rw [←Finset.sum_mul] at H
  linarith only [H,pinnedIncidence_column_mass x]

theorem pinnedIncidence_unit_of_ne {e : PinnedEdgeSlot d N} {x : Site d N}
    (he : pinnedIncidence d N e x ≠ 0) : |pinnedIncidence d N e x| = 1 := by
  rcases e with ⟨y,i,b⟩
  cases b
  · simp only [pinnedIncidence_lower] at he ⊢
    split_ifs at * <;> norm_num at *
  · simp only [pinnedIncidence_forward] at he ⊢
    split_ifs at * <;> norm_num at *

end
end RFHeisenberg
