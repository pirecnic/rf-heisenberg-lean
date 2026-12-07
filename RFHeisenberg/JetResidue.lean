import RFHeisenberg.TruncatedAngularEquation
import Mathlib.RingTheory.Nilpotent.Basic

/-! # Invertibility of physical finite-volume matrices in the fourth jet

Evaluation at zero has nilpotent kernel. A matrix determinant whose
constant term is nonzero is therefore invertible over the truncated ring.
-/

namespace RFHeisenberg
open Polynomial Matrix
open scoped Matrix
noncomputable section

def jetResidue : FourthJetRing →+* ℝ :=
  AdjoinRoot.lift (RingHom.id ℝ) (0:ℝ) (f := (X:ℝ[X])^5) (by simp)

@[simp] theorem jetResidue_apply_jet4 (p : ℝ[X]) : jetResidue (jet4 p) = p.coeff 0 := by
  simp [jetResidue,jet4]

@[simp] theorem jetResidue_constant (r : ℝ) : jetResidue (algebraMap ℝ FourthJetRing r)=r := by
  rw [← jet4_const,jetResidue_apply_jet4,coeff_C_zero]

theorem jet_maximal_ideal (a : FourthJetRing) :
    jetResidue a=0 ↔ ∃ b : FourthJetRing, a=jet4 X*b := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective a
  change jetResidue (jet4 p) = 0 ↔ _
  rw [jetResidue_apply_jet4,← X_dvd_iff]
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨jet4 q, map_mul jet4 _ _⟩
  · rintro ⟨b,h⟩
    change jet4 p = jet4 X * b at h
    have hz := congrArg jetResidue h
    rw [map_mul,jetResidue_apply_jet4,jetResidue_apply_jet4,coeff_X_zero,zero_mul] at hz
    exact X_dvd_iff.mpr hz

theorem jet_isUnit_of_residue (a : FourthJetRing) (ha : jetResidue a ≠ 0) : IsUnit a := by
  let c : FourthJetRing := algebraMap ℝ FourthJetRing (jetResidue a)⁻¹
  have hzero : jetResidue (a*c-1)=0 := by
    rw [map_sub,map_mul,map_one,show jetResidue c = (jetResidue a)⁻¹ from jetResidue_constant _,
      mul_inv_cancel₀ ha,sub_self]
  obtain ⟨b,hb⟩ := (jet_maximal_ideal _).mp hzero
  have hn : IsNilpotent (a*c-1) := ⟨5,by rw [hb,mul_pow,jet4_X_nilpotent,zero_mul]⟩
  have hu := hn.isUnit_one_add
  rw [show 1+(a*c-1)=a*c by ring] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem jet_isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι FourthJetRing)
    (hA : (A.map jetResidue).det ≠ 0) : IsUnit A.det := by
  apply jet_isUnit_of_residue
  rwa [RingHom.map_det]

/-- The inverse commutes with passage to constant coefficients. -/
theorem jet_inverse_residue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι FourthJetRing) (hA : (A.map jetResidue).det ≠ 0) :
    A⁻¹.map jetResidue = (A.map jetResidue)⁻¹ := by
  have hI := congrArg (jetResidue.mapMatrix : Matrix ι ι FourthJetRing →+* Matrix ι ι ℝ)
    (Matrix.mul_nonsing_inv A (jet_isUnit_det A hA))
  rw [map_mul,map_one] at hI
  change A.map jetResidue * A⁻¹.map jetResidue=1 at hI
  calc
    _ = (A.map jetResidue)⁻¹ * (A.map jetResidue * A⁻¹.map jetResidue) := by
      rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),Matrix.one_mul]
    _ = _ := by rw [hI,Matrix.mul_one]

end
end RFHeisenberg
