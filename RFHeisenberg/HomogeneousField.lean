import RFHeisenberg.FourthMomentComparison
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Evaluating the fourth cumulant on coordinate fields

A homogeneous quartic in all physical field coordinates is integrated under
the product of uniform square laws. The difference from Wick contraction
is exactly the sum of its evaluations on individual coordinate fields,
multiplied by the fourth cumulant of a single uniform coordinate.
-/

namespace RFHeisenberg
open MeasureTheory MvPolynomial
noncomputable section
variable {ι : Type*} [Fintype ι]

def evalField (P : MvPolynomial (ι × Fin 2) ℝ) (g : ι → Fin 2 → ℝ) : ℝ :=
  eval (fun z : ι × Fin 2 => g z.1 z.2) P

def wickField (P : MvPolynomial (ι × Fin 2) ℝ) : ℝ :=
  ∑ e ∈ P.support, P.coeff e * ∏ i, wickMoment (e i)

def coordinateInput [DecidableEq ι] (i : ι × Fin 2) (y : ι) (k : Fin 2) : ℝ :=
  if (y,k) = i then 1 else 0

theorem evalField_expansion (P : MvPolynomial (ι × Fin 2) ℝ) (g : ι → Fin 2 → ℝ) :
    evalField P g = ∑ e ∈ P.support, P.coeff e * fieldMonomial e g := by
  classical
  simp only [evalField,eval_eq',fieldMonomial,Fintype.prod_prod_type]

private theorem prod_coordinateInput {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ → ℕ) (he : ∑ z, e z = 4) (i : κ) :
    (∏ z, (if z = i then (1:ℝ) else 0) ^ e z) =
      if e i = 4 then 1 else 0 := by
  classical
  by_cases h : e i = 4
  · have he' := Finset.sum_erase_add (Finset.univ : Finset κ) e (Finset.mem_univ i)
    rw [he,h] at he'
    have hz : ∑ z ∈ (Finset.univ.erase i), e z = 0 := by omega
    have hzero := Finset.sum_eq_zero_iff_of_nonneg (fun z _ => Nat.zero_le (e z)) |>.mp hz
    rw [if_pos h]
    apply Finset.prod_eq_one
    intro z _
    by_cases hzi : z = i
    · simp [hzi]
    · simp [hzero z (Finset.mem_erase.mpr ⟨hzi, Finset.mem_univ _⟩)]
  · obtain ⟨z,hzi,hz⟩ : ∃ z, z ≠ i ∧ e z ≠ 0 := by
      by_contra! hn
      apply h
      rw [← he]
      exact (Finset.sum_eq_single i (fun z _ hi => hn z hi) (by simp)).symm
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ z) (by simp [hzi,hz])

theorem homogeneous_fourth_square_integral [DecidableEq ι]
    (P : MvPolynomial (ι × Fin 2) ℝ) (hP : P.IsHomogeneous 4) :
    (∫ g, evalField P g ∂squareFieldLaw ι 1) - wickField P =
      -(2/15:ℝ) * ∑ i, evalField P (coordinateInput i) := by
  classical
  have hdeg (e) (he : e ∈ P.support) : ∑ z, e z = 4 := by
    rw [← Finsupp.degree_eq_sum]
    by_contra hn
    exact (Finsupp.mem_support_iff.mp he) (hP.coeff_eq_zero hn)
  have hint (e : ι × Fin 2 →₀ ℕ) : Integrable (fun g => P.coeff e * fieldMonomial e g)
      (squareFieldLaw ι 1) := by
    apply integrable_continuous_square (by norm_num)
    unfold fieldMonomial
    fun_prop
  have hsingle (e : ι × Fin 2 →₀ ℕ) (he : e ∈ P.support) (i : ι × Fin 2) :
      fieldMonomial e (coordinateInput i) = if e i = 4 then 1 else 0 := by
    simpa only [fieldMonomial,coordinateInput,Fintype.prod_prod_type] using
      prod_coordinateInput e (hdeg e he) i
  simp_rw [evalField_expansion]
  rw [integral_finset_sum _ (fun e _ => hint e), wickField, ← Finset.sum_sub_distrib,
    Finset.sum_comm (s := (Finset.univ : Finset (ι × Fin 2))), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [integral_const_mul, ← mul_sub, fourth_monomial_correction _ (hdeg e he),
    mul_left_comm,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by rw [hsingle e he i])

end
end RFHeisenberg
