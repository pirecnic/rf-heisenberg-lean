import RFHeisenberg.JetResidue
import RFHeisenberg.AngularInverseJet

/-! # Extracting the three actual matrix inverse coefficients

All identities follow from multiplication inside the truncated ring. They
apply to the physical transformed matrix with its finite-box determinant.
-/
namespace RFHeisenberg
open Polynomial Matrix
noncomputable section

def jetRepresentative := AdjoinRoot.modByMonicHom (monic_X_pow 5 : (X^5 : ℝ[X]).Monic)
def jetCoefficient (n : ℕ) (a : FourthJetRing) := (jetRepresentative a).coeff n

theorem jetRepresentative_spec (a : FourthJetRing) : jet4 (jetRepresentative a)=a :=
  AdjoinRoot.mk_leftInverse (monic_X_pow 5) a

theorem jetCoefficient_mk (p : ℝ[X]) {n : ℕ} (hn : n<5) :
    jetCoefficient n (jet4 p) = p.coeff n :=
  (jet4_ext ..).mp (jetRepresentative_spec (jet4 p)) n hn

theorem jetCoefficient_zero (a : FourthJetRing) : jetCoefficient 0 a=jetResidue a := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective a
  exact (jetCoefficient_mk p (by decide)).trans (jetResidue_apply_jet4 p).symm

theorem jetCoefficient_mul {n : ℕ} (hn : n<5) (a b : FourthJetRing) :
    jetCoefficient n (a*b)= ∑ k ∈ Finset.antidiagonal n, jetCoefficient k.1 a * jetCoefficient k.2 b := by
  rw [← jetRepresentative_spec a,← jetRepresentative_spec b,← map_mul,jetCoefficient_mk _ hn,coeff_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_antidiagonal.mp hk
  rw [jetCoefficient_mk _ (by omega : k.1<5),jetCoefficient_mk _ (by omega : k.2<5)]

def jetMatrixCoefficient {α β : Type*} (n : ℕ) (A : Matrix α β FourthJetRing) : Matrix α β ℝ :=
  A.map (jetCoefficient n)

theorem jetMatrixCoefficient_zero {α β : Type*} (A : Matrix α β FourthJetRing) :
    jetMatrixCoefficient 0 A=A.map jetResidue := by ext; exact jetCoefficient_zero _

theorem jetMatrixCoefficient_mul {α β γ : Type*} [Fintype β] {n : ℕ} (hn : n<5)
    (A : Matrix α β FourthJetRing) (B : Matrix β γ FourthJetRing) :
    jetMatrixCoefficient n (A*B)=∑ k ∈ Finset.antidiagonal n,
      jetMatrixCoefficient k.1 A * jetMatrixCoefficient k.2 B := by
  ext x y
  simp only [jetMatrixCoefficient,Matrix.map_apply,Matrix.mul_apply,Matrix.sum_apply]
  change ((jetRepresentative (∑ i, A x i*B i y)).coeff n) = _
  simp only [map_sum,finset_sum_coeff]
  change (∑ i, jetCoefficient n (A x i * B i y)) = _
  simp only [jetCoefficient_mul hn]
  rw [Finset.sum_comm]

theorem jetMatrixCoefficient_one {ι : Type*} [DecidableEq ι] {n : ℕ} (hn : n<5) :
    jetMatrixCoefficient n (1:Matrix ι ι FourthJetRing) = (if n=0 then 1 else 0) := by
  have h₁ : jetCoefficient n 1 = (1:ℝ[X]).coeff n := by
    rw [← map_one jet4,jetCoefficient_mk _ hn]
  have h₀ : jetCoefficient n 0 = 0 := by
    rw [← map_zero jet4,jetCoefficient_mk _ hn,coeff_zero]
  ext x y
  by_cases hx : x=y <;> by_cases he : n=0 <;>
    simp [jetMatrixCoefficient,Matrix.one_apply,hx,he,h₁,h₀,coeff_one]
  all_goals simp [jetCoefficient_zero]

theorem jet_inverse_coefficients {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι FourthJetRing)
    (hA : (A.map jetResidue).det≠0) :
    let G := (A.map jetResidue)⁻¹
    let P := jetMatrixCoefficient 1 A
    let Q := jetMatrixCoefficient 2 A
    let S := jetMatrixCoefficient 3 A
    jetMatrixCoefficient 1 A⁻¹ = inverseFirst G P ∧
      jetMatrixCoefficient 2 A⁻¹ = inverseSecond G P Q ∧
      jetMatrixCoefficient 3 A⁻¹ = inverseThird G P Q S := by
  dsimp only
  apply inverse_jet_unique (A.map jetResidue) _ _ _ _ _ _ _ (Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hA))
  all_goals
    have he (n : ℕ) (hn : n<5) (hpos : n≠0) := congrArg (jetMatrixCoefficient n (α:=ι) (β:=ι))
      (Matrix.mul_nonsing_inv A (jet_isUnit_det A hA))
    have hc (n : ℕ) (hn : n<5) (hpos : n≠0) :
        (∑ k ∈ Finset.antidiagonal n, jetMatrixCoefficient k.1 A * jetMatrixCoefficient k.2 A⁻¹)=0 := by
      simpa only [jetMatrixCoefficient_mul hn,jetMatrixCoefficient_one hn,if_neg hpos] using he n hn hpos
  · have h := hc 1 (by decide) (by decide)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => jetMatrixCoefficient i A * jetMatrixCoefficient j A⁻¹)] at h
    simpa [Finset.sum_range_succ,jetMatrixCoefficient_zero,jet_inverse_residue _ hA] using h
  · have h := hc 2 (by decide) (by decide)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => jetMatrixCoefficient i A * jetMatrixCoefficient j A⁻¹)] at h
    simpa [Finset.sum_range_succ,jetMatrixCoefficient_zero,jet_inverse_residue _ hA] using h
  · have h := hc 3 (by decide) (by decide)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => jetMatrixCoefficient i A * jetMatrixCoefficient j A⁻¹)] at h
    simpa [Finset.sum_range_succ,jetMatrixCoefficient_zero,jet_inverse_residue _ hA] using h

end
end RFHeisenberg
