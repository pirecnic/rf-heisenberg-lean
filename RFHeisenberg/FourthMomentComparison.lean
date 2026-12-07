import RFHeisenberg.FieldMoments
import RFHeisenberg.OptimizedEnergy
import Mathlib.MeasureTheory.Integral.Pi

/-! # Fourth-order moment comparison for the physical square disorder

Every monomial of degree four is indexed by the number of appearances of
each scalar input. Contracting with Gaussian moments through degree four
differs from physical square integration only for pure fourth powers.
-/

namespace RFHeisenberg
open MeasureTheory
noncomputable section
variable {ι : Type*} [Fintype ι]

def fieldMonomial (e : ι × Fin 2 → ℕ) (g : ι → Fin 2 → ℝ) : ℝ :=
  ∏ x, ∏ i, (g x i)^(e (x,i))

def scalarMoment (k : ℕ) : ℝ := ∫ a : ℝ, a^k ∂fieldCoordinateLaw 1

/-- Values of the Wick contractions up to total degree four at variance 1/3.
At degree four the three pairings each give 1/9. -/
def wickMoment (k : ℕ) : ℝ := if k = 4 then 3*(1/3:ℝ)^2 else scalarMoment k

theorem integral_fieldMonomial (e : ι × Fin 2 → ℕ) :
    (∫ g, fieldMonomial e g ∂squareFieldLaw ι 1) = ∏ z, scalarMoment (e z) := by
  letI := isProbabilityMeasure_fieldSiteLaw (by norm_num : (0:ℝ)<1)
  letI := isProbabilityMeasure_fieldCoordinateLaw (by norm_num : (0:ℝ)<1)
  unfold fieldMonomial squareFieldLaw
  rw [integral_fintype_prod_eq_prod (fun x (g : Fin 2 → ℝ) => ∏ i, g i ^ e (x,i)),
    Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro x _
  exact integral_fintype_prod_eq_prod (fun i a => a^(e (x,i)))

private theorem pure_four_others_zero {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ℕ)
    (hdeg : ∑ x, e x = 4) (i : κ) (hi : e i = 4) : ∀ z, z ≠ i → e z = 0 := by
  have hs := Finset.sum_erase_add (Finset.univ : Finset κ) e (Finset.mem_univ i)
  rw [hdeg,hi] at hs
  have he : ∑ z ∈ (Finset.univ.erase i), e z = 0 := by omega
  intro z hzi
  exact Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Nat.zero_le (e x)) |>.mp he z
    (Finset.mem_erase.mpr ⟨hzi,Finset.mem_univ _⟩)

/-- Square expectation minus the Wick contraction is the fourth cumulant
times the indicator that one scalar coordinate occurs four times. -/
theorem fourth_monomial_correction (e : ι × Fin 2 → ℕ) (hdeg : ∑ z, e z = 4) :
    (∫ g, fieldMonomial e g ∂squareFieldLaw ι 1) - ∏ z, wickMoment (e z) =
      -(2/15:ℝ)*(∑ i : ι × Fin 2, if e i = 4 then (1:ℝ) else 0) := by
  classical
  rw [integral_fieldMonomial]
  by_cases hp : ∃ i, e i = 4
  · obtain ⟨i,hi⟩ := hp
    have ho := pure_four_others_zero e hdeg i hi
    have h₀ : scalarMoment 0 = 1 := by
      letI := isProbabilityMeasure_fieldCoordinateLaw (by norm_num : (0:ℝ)<1)
      simp [scalarMoment]
    have hunif := integral_fourth_fieldCoordinateLaw (t := 1) (by norm_num)
    have hs : (∏ z, scalarMoment (e z)) = scalarMoment 4 :=
      (Finset.prod_eq_single i (fun z _ hz => by rw [ho z hz,h₀]) (by simp)).trans (by rw [hi])
    have hg : (∏ z, wickMoment (e z)) = wickMoment 4 :=
      (Finset.prod_eq_single i (fun z _ hz => by simp [ho z hz,wickMoment,h₀]) (by simp)).trans (by rw [hi])
    have hsum : (∑ z, if e z = 4 then (1:ℝ) else 0) = 1 :=
      (Finset.sum_eq_single i (fun z _ hz => by simp [ho z hz]) (by simp)).trans (by simp [hi])
    rw [hs,hg,hsum]
    norm_num [scalarMoment,wickMoment,hunif]
  · have hn (i) : e i ≠ 4 := fun he => hp ⟨i,he⟩
    simp [wickMoment,hn]

/-- Sum the corrections for an arbitrary finite presentation of a homogeneous
quartic. The coefficient can depend on the box, observation site and angle. -/
theorem fourth_polynomial_correction {α : Type*} [Fintype α]
    (a : α → ℝ) (e : α → ι × Fin 2 → ℕ) (hdeg : ∀ j, ∑ z, e j z = 4) :
    (∫ g, ∑ j, a j * fieldMonomial (e j) g ∂squareFieldLaw ι 1) -
        ∑ j, a j * ∏ z, wickMoment (e j z) =
      -(2/15:ℝ) * ∑ i : ι × Fin 2, ∑ j, if e j i = 4 then a j else 0 := by
  classical
  have hint (j) : Integrable (fun g => a j * fieldMonomial (e j) g) (squareFieldLaw ι 1) := by
    apply integrable_continuous_square (by norm_num)
    unfold fieldMonomial
    fun_prop
  rw [integral_finset_sum _ (fun j _ => hint j), ← Finset.sum_sub_distrib, Finset.sum_comm
    (s := (Finset.univ : Finset (ι × Fin 2))), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, ← mul_sub, fourth_monomial_correction _ (hdeg j), mul_left_comm,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

end
end RFHeisenberg
