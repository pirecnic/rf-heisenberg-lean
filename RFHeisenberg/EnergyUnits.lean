import RFHeisenberg.Statement
import RFHeisenberg.ModelLemmas
import RFHeisenberg.FieldSymmetry
import Mathlib.Tactic

/-! # Physical units in (T.2)

The normal-form calculation uses a unit-square input and energy units J.
Both the probability law and the maximization over the entire set of ground
states are transported here, with equality for each box size.
-/

open MeasureTheory ProbabilityTheory Set
namespace RFHeisenberg
noncomputable section

def multiplyField {ι : Type*} (r : ℝ) (g : ι → Fin 2 → ℝ) : ι → Fin 2 → ℝ :=
  fun x k => r * g x k

theorem measurePreserving_scale_coordinate {t : ℝ} (ht : 0 < t) :
    MeasurePreserving (fun x : ℝ => t*x) (fieldCoordinateLaw 1) (fieldCoordinateLaw t) := by
  let f (x : ℝ) := t*x
  have hpre : f ⁻¹' Icc (-t) t = Icc (-1) 1 := by
    ext x
    change (-t ≤ t*x ∧ t*x ≤ t) ↔ (-1 ≤ x ∧ x ≤ 1)
    simpa only [mul_neg, mul_one] using
      and_congr (mul_le_mul_iff_right₀ ht : t * (-1) ≤ t*x ↔ -1 ≤ x)
        (mul_le_mul_iff_right₀ ht : t*x ≤ t*1 ↔ x ≤ 1)
  refine ⟨measurable_const_mul t, Measure.ext (fun S hS => ?_)⟩
  rw [Measure.map_apply (measurable_const_mul t) hS, fieldCoordinateLaw, fieldCoordinateLaw,
    cond_apply measurableSet_Icc, cond_apply measurableSet_Icc]
  change _ * volume (Icc (-1:ℝ) 1 ∩ f ⁻¹' S) = _
  have hinter : Icc (-1:ℝ) 1 ∩ f ⁻¹' S = f ⁻¹' (Icc (-t) t ∩ S) := by
    rw [preimage_inter, hpre]
  rw [hinter]
  rw [Real.volume_preimage_mul_left ht.ne', Real.volume_Icc, Real.volume_Icc, ← mul_assoc]
  congr 1
  rw [abs_of_pos (inv_pos.mpr ht), ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<1- -1),
    ← ENNReal.ofReal_inv_of_pos (by linarith : 0<t- -t), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  field_simp

theorem measurePreserving_scale_field (ι : Type*) [Fintype ι] {t : ℝ} (ht : 0 < t) :
    MeasurePreserving (multiplyField t) (squareFieldLaw ι 1) (squareFieldLaw ι t) := by
  letI := isProbabilityMeasure_fieldCoordinateLaw (by norm_num : (0:ℝ)<1)
  letI := isProbabilityMeasure_fieldCoordinateLaw ht
  letI := isProbabilityMeasure_fieldSiteLaw (by norm_num : (0:ℝ)<1)
  letI := isProbabilityMeasure_fieldSiteLaw ht
  exact measurePreserving_pi _ _ (fun _ => measurePreserving_pi _ _
    (fun _ => measurePreserving_scale_coordinate ht))

theorem hamiltonian_in_units {d N : ℕ} {J : ℝ} (hJ : J ≠ 0) (t : ℝ) (ξ : Field d N)
    (U : Config d N) :
    hamiltonian J (multiplyField t ξ) U = J * hamiltonian 1 (multiplyField (t/J) ξ) U := by
  simp only [hamiltonian, cleanEnergy, fieldPairing, multiplyField, mul_sub, Finset.mul_sum]
  congr 1
  · field_simp
  · apply Finset.sum_congr rfl
    intro x _
    field_simp

theorem groundMax_in_units {d N : ℕ} {J : ℝ} (hJ : 0 < J) (t : ℝ) (ξ : Field d N) :
    groundMax J (multiplyField t ξ) = groundMax 1 (multiplyField (t/J) ξ) := by
  have he : {U | IsGroundState J (multiplyField t ξ) U} =
      {U | IsGroundState 1 (multiplyField (t/J) ξ) U} := by
    ext U
    simp only [mem_setOf_eq, IsGroundState, hamiltonian_in_units hJ.ne' t,
      mul_le_mul_iff_right₀ hJ]
  unfold groundMax
  rw [he]

/-- Exact finite-box relation with the unit-square disorder measure. -/
theorem integral_groundMax_in_units {d N : ℕ} {J t : ℝ} (hJ : 0 < J) (ht : 0 < t) :
    (∫ g : Field d N, groundMax J g ∂squareFieldLaw (Site d N) t) =
      ∫ ξ : Field d N, groundMax 1 (multiplyField (t/J) ξ) ∂squareFieldLaw (Site d N) 1 := by
  have hm := measurePreserving_scale_field (Site d N) ht
  rw [← hm.map_eq, integral_map hm.aemeasurable (measurable_groundMax J).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall (groundMax_in_units hJ t))

/-- A proof in normalized units suffices with precisely the same constants
and the same lower threshold on the box length. -/
theorem continuousT2_of_unit_fields
    (h : ∀ d : ℕ, 5 ≤ d → ∃ C : ℝ, 0 < C ∧ ∃ l₀ : ℝ, 0 < l₀ ∧
      ∀ l : ℝ, 0 < l → l ≤ l₀ → ∀ N : ℕ, wallWidth l ≤ N →
      (∫ ξ : Field d N, groundMax 1 (multiplyField l ξ) ∂squareFieldLaw (Site d N) 1) ≤ C*l^2) :
    ContinuousT2 := by
  intro d hd
  obtain ⟨C,hC,l₀,hl₀,est⟩ := h d hd
  refine ⟨C,hC,l₀,hl₀,?_⟩
  intro J t hJ ht hsmall N hN
  rw [integral_groundMax_in_units hJ ht]
  exact est _ (div_pos ht hJ) hsmall N hN

end
end RFHeisenberg
