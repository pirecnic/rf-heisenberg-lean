import RFHeisenberg.GroundComparison
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # The finite-box Dirichlet Green matrix of the physical model

The incidence matrix uses exactly the edges of `pinnedGradient`. Following any
fixed coordinate to the upper boundary shows its kernel is zero. Its Gram
matrix is thus positive definite and has a unique weak Green inverse.
-/

noncomputable section

namespace RFHeisenberg

open Matrix
open scoped Matrix

variable {d N : ℕ}

private def pointMass {X : Type*} [DecidableEq X] (x y : X) : ℝ := if y = x then 1 else 0

private theorem mass_dot [Fintype X] [DecidableEq X] (x : X) (f : X → ℝ) :
    pointMass x ⬝ᵥ f = f x := by simp [dotProduct, pointMass, ite_mul]

/-- Physical signed incidence matrix with zero exterior values. -/
def pinnedIncidence (d N : ℕ) : Matrix (PinnedEdgeSlot d N) (Site d N) ℝ :=
  fun e x => pinnedGradient (pointMass x) e

theorem pinnedIncidence_mulVec (f : Site d N → ℝ) :
    pinnedIncidence d N *ᵥ f = pinnedGradient f := by
  classical
  funext e
  obtain ⟨x,i,b⟩ := e
  cases b <;> cases h : nextSite x i <;> by_cases hl : (x i).val = 0 <;>
    simp [Matrix.mulVec, dotProduct, pinnedIncidence, pinnedGradient, pointMass, h, hl,
      sub_mul, Finset.sum_sub_distrib, ite_mul]

private theorem pinnedGradient_sub (f g : Site d N → ℝ) :
    pinnedGradient (f-g) = pinnedGradient f - pinnedGradient g := by
  rw [← pinnedIncidence_mulVec, Matrix.mulVec_sub, pinnedIncidence_mulVec, pinnedIncidence_mulVec]

private theorem pinnedGradient_kernel (hd : 0 < d) (f : Site d N → ℝ) (hf : pinnedGradient f = 0) :
    f = 0 := by
  classical
  let i : Fin d := ⟨0,hd⟩
  have propagate (k : ℕ) : ∀ x : Site d N, N - (x i).val = k → f x = 0 := by
    induction k with
    | zero => intro x hx; have h := (x i).isLt; omega
    | succ k ih =>
      intro x hx
      have he := congrFun hf (x,i,true)
      by_cases h : (x i).val + 1 < N
      · let y : Site d N := Function.update x i ⟨(x i).val+1,h⟩
        have hy : N - (y i).val = k := by simp [y]; omega
        have heq : f x - f y = 0 := by simpa [pinnedGradient, nextSite, h, y] using he
        exact (sub_eq_zero.mp heq).trans (ih y hy)
      · simpa [pinnedGradient, nextSite, h] using he
  funext x
  exact propagate _ x rfl

theorem pinnedIncidence_injective (hd : 0 < d) : Function.Injective (pinnedIncidence d N).mulVec := by
  intro f g h
  apply sub_eq_zero.mp
  apply pinnedGradient_kernel hd
  rw [pinnedGradient_sub, ← pinnedIncidence_mulVec, ← pinnedIncidence_mulVec, h, sub_self]

/-- The discrete Dirichlet Laplacian for the pinned box. -/
def pinnedLaplacian (d N : ℕ) : Matrix (Site d N) (Site d N) ℝ :=
  (pinnedIncidence d N)ᵀ * pinnedIncidence d N

theorem pinnedLaplacian_posDef (hd : 0 < d) : (pinnedLaplacian d N).PosDef := by
  simpa [pinnedLaplacian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self (pinnedIncidence d N) (pinnedIncidence_injective hd)

/-- The matrix inverse, indexed by source first and evaluation site second. -/
def pinnedGreen (d N : ℕ) : Matrix (Site d N) (Site d N) ℝ := (pinnedLaplacian d N)⁻¹

theorem pinnedGreen_mul_laplacian (hd : 0 < d) : pinnedGreen d N * pinnedLaplacian d N = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (pinnedLaplacian_posDef hd).det_pos.ne')

theorem pinnedGradient_pairing (v f : Site d N → ℝ) :
    ∑ e, pinnedGradient v e * pinnedGradient f e = (v ᵥ* pinnedLaplacian d N) ⬝ᵥ f := by
  change pinnedGradient v ⬝ᵥ pinnedGradient f = _
  rw [← pinnedIncidence_mulVec, ← pinnedIncidence_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_mulVec]
  rfl

/-- Each actual Green row solves the weak point-source equation. -/
theorem pinnedGreen_weak (hd : 0 < d) (x : Site d N) (f : Site d N → ℝ) :
    ∑ e, pinnedGradient (pinnedGreen d N x) e * pinnedGradient f e = f x := by
  rw [pinnedGradient_pairing]
  have hrow : pinnedGreen d N x ᵥ* pinnedLaplacian d N = pointMass x := by
    funext y
    change (pinnedGreen d N * pinnedLaplacian d N) x y = _
    rw [pinnedGreen_mul_laplacian hd]
    simp [Matrix.one_apply, pointMass, eq_comm]
  rw [hrow, mass_dot]

/-- The diagonal of the physical inverse equals the squared energy of its
unit-source flow. -/
theorem pinnedGreen_column_energy (hd : 0 < d) (x : Site d N) :
    ∑ e, (pinnedGradient (pinnedGreen d N x) e)^2 = pinnedGreen d N x x := by
  simpa only [pow_two] using pinnedGreen_weak hd x (pinnedGreen d N x)

/-- The Green matrix is uniquely determined by all of its weak point-source equations. -/
theorem pinnedGreen_unique (hd : 0 < d) (G : Matrix (Site d N) (Site d N) ℝ)
    (hG : ∀ x f, ∑ e, pinnedGradient (G x) e * pinnedGradient f e = f x) :
    G = pinnedGreen d N := by
  funext x
  apply (Matrix.vecMul_injective_iff_isUnit.mpr (pinnedLaplacian_posDef hd).isUnit)
  funext y
  have h := (hG x (Pi.single y 1)).trans (pinnedGreen_weak hd x (Pi.single y 1)).symm
  simpa only [pinnedGradient_pairing, dotProduct_single_one] using h

end RFHeisenberg
