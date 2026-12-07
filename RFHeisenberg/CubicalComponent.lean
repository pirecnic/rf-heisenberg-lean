import RFHeisenberg.RelativeGreen
import RFHeisenberg.PinnedNeighbors

/-! Coordinate factorization of the relative edge complex in the pinned box. -/

namespace RFHeisenberg
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {d N : ℕ}

/-- A one-dimensional matrix acting in just one coordinate. -/
def axisMatrix (i : Fin d) (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Site d N) (Site d N) ℝ :=
  fun x y => if Function.update x i (y i) = y then A (x i) (y i) else 0

private theorem same_line_symm (i : Fin d) (x y : Site d N) :
    Function.update x i (y i) = y ↔ Function.update y i (x i) = x := by
  constructor <;> intro h <;> rw [← h] <;> simp [Function.update_idem,Function.update_eq_self]

theorem axisMatrix_transpose (i : Fin d) (A : Matrix (Fin N) (Fin N) ℝ) :
    (axisMatrix i A)ᵀ = axisMatrix i Aᵀ := by
  ext x y
  simp only [Matrix.transpose_apply,axisMatrix,same_line_symm i y x]

theorem axisMatrix_mulVec (i : Fin d) (A : Matrix (Fin N) (Fin N) ℝ) (v : Site d N → ℝ) (x : Site d N) :
    (axisMatrix i A *ᵥ v) x = ∑ z, A (x i) z * v (Function.update x i z) := by
  classical
  have hw (y : Site d N) : axisMatrix i A x y * v y =
      ∑ z : Fin N, if z=y i then (if Function.update x i z=y then A (x i) z * v y else 0) else 0 := by
    simp [axisMatrix,ite_mul]
  change (∑ y, axisMatrix i A x y * v y) = _
  simp_rw [hw]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  have hinner (y : Site d N) :
      (if z=y i then (if Function.update x i z=y then A (x i) z * v y else 0) else 0) =
      if Function.update x i z=y then A (x i) z * v y else 0 := by
    by_cases he : Function.update x i z = y
    · subst y; simp
    · simp [he]
  simp_rw [hinner]
  simp

/-- Coordinate operators in distinct directions commute, including when either is
transposed. The one-dimensional matrices may have arbitrary boundary entries. -/
theorem axisMatrix_commute {i j : Fin d} (hij : i ≠ j) (A B : Matrix (Fin N) (Fin N) ℝ) :
    axisMatrix i A * axisMatrix j B = axisMatrix j B * axisMatrix i A := by
  ext x y
  have h (X : Matrix (Site d N) (Site d N) ℝ) : X x y = (X *ᵥ Pi.single y 1) x := by
    rw [Matrix.mulVec_single_one]; rfl
  rw [h (axisMatrix i A * _), h (axisMatrix j B * _)]
  simp only [← Matrix.mulVec_mulVec,axisMatrix_mulVec,Function.update_of_ne hij,
    Function.update_of_ne hij.symm,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [Function.update_comm hij.symm]
  ring

/-- The one-axis factor of the pinned incidence matrix in the existing edge orientation. -/
def axisIncidence (N : ℕ) (b : Bool) (x y : Fin N) : ℝ :=
  if b then (if x=y then 1 else 0) - (if x.val+1=y.val then 1 else 0)
  else if x.val=0 ∧ x=y then 1 else 0

def directionalIncidence (s : Fin d × Bool) : Matrix (Site d N) (Site d N) ℝ :=
  fun x y => pinnedIncidence d N (x,s) y

private theorem axis_incidence_entry (s : Fin d × Bool) (x y : Site d N) :
    directionalIncidence s x y = axisMatrix s.1 (axisIncidence N s.2) x y := by
  rcases s with ⟨i,b⟩
  change pinnedGradient (fun z => if z=y then 1 else 0) (x,i,b) = _
  by_cases he : Function.update x i (y i) = y
  · have hxy : x=y ↔ x i = y i := by
      constructor
      · rintro rfl; rfl
      · intro h
        simpa only [← h,Function.update_eq_self] using he
    have hnext {v : Fin N} : Function.update x i v = y ↔ v = y i := by
      constructor
      · intro h; simpa using congrFun h i
      · rintro rfl; exact he
    cases b
    · simp [pinnedGradient,axisMatrix,axisIncidence,he,hxy,ite_and]
    · simp only [pinnedGradient,axisMatrix,axisIncidence,he,if_true,hxy]
      by_cases h : (x i).val+1 < N
      · simp [nextSite,h,hnext,Fin.ext_iff]
      ·
        have hn : (x i).val+1 ≠ (y i).val := by have := (y i).isLt; omega
        simp [nextSite,h,hn]
  · have hxy : x ≠ y := by rintro rfl; exact he (Function.update_eq_self i x)
    have hnext (v : Fin N) : Function.update x i v ≠ y := by
      rintro rfl
      exact he (by simp)
    cases b <;> simp [pinnedGradient,axisMatrix,he,hxy,nextSite]
    split <;> simp [hnext]

theorem directionalIncidence_eq_axisMatrix (s : Fin d × Bool) :
    directionalIncidence (N:=N) s = axisMatrix s.1 (axisIncidence N s.2) := by
  ext x y
  exact axis_incidence_entry s x y

theorem directionalIncidence_transpose_commute (s t : Fin d × Bool) (hst : s.1 ≠ t.1) :
    directionalIncidence (N:=N) s * (directionalIncidence t)ᵀ =
      (directionalIncidence t)ᵀ * directionalIncidence s := by
  rw [directionalIncidence_eq_axisMatrix s,directionalIncidence_eq_axisMatrix t,axisMatrix_transpose]
  exact axisMatrix_commute hst _ _

end
end RFHeisenberg
