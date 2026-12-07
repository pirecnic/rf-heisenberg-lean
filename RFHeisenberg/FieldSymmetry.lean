import RFHeisenberg.FieldLaw
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The square law is invariant under quarter-turns, reflections and their sitewise
products. The exterior conditioning in (F.6) later applies the same result to the
subset of sites on which two field maps differ. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace RFHeisenberg
noncomputable section

theorem measurePreserving_neg_fieldCoordinate (t : ℝ) :
    MeasurePreserving (fun a : ℝ => -a) (fieldCoordinateLaw t) (fieldCoordinateLaw t) := by
  have hvol : MeasurePreserving (fun a : ℝ => -a) (volume : Measure ℝ) volume := by
    have hm := Real.map_volume_mul_left (a := -1) (by norm_num : (-1 : ℝ) ≠ 0)
    have hmap : Measure.map (fun a : ℝ => -a) volume = volume := by
      simpa using hm
    exact ⟨measurable_neg, hmap⟩
  have h := hvol.restrict_preimage (measurableSet_Icc (a := -t) (b := t))
  have hset : (fun a : ℝ => -a) ⁻¹' Icc (-t) t = Icc (-t) t := by
    ext a
    change (-t ≤ -a ∧ -a ≤ t) ↔ (-t ≤ a ∧ a ≤ t)
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  change MeasurePreserving (fun a : ℝ => -a)
    (volume.restrict ((fun a : ℝ => -a) ⁻¹' Icc (-t) t)) (volume.restrict (Icc (-t) t)) at h
  rw [hset] at h
  exact h.smul_measure ((volume (Icc (-t) t))⁻¹)

/-- A signed permutation of the two Cartesian axes; the Boolean flag specifies
which output coordinates change sign. -/
def signedAxisMap (e : Equiv.Perm (Fin 2)) (flags : Fin 2 → Bool)
    (z : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if flags i then -(MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) e z i)
  else MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) e z i

theorem measurePreserving_signedAxisMap {t : ℝ} (ht : 0 < t)
    (e : Equiv.Perm (Fin 2)) (flags : Fin 2 → Bool) :
    MeasurePreserving (signedAxisMap e flags) (fieldSiteLaw t) (fieldSiteLaw t) := by
  letI := isProbabilityMeasure_fieldCoordinateLaw ht
  let σ : Fin 2 → ℝ → ℝ := fun i a => if flags i then -a else a
  have hσ (i : Fin 2) : MeasurePreserving (σ i) (fieldCoordinateLaw t) (fieldCoordinateLaw t) := by
    cases hb : flags i with
    | false => simpa [σ, hb] using (MeasurePreserving.id (fieldCoordinateLaw t))
    | true => simpa [σ, hb] using measurePreserving_neg_fieldCoordinate t
  exact (measurePreserving_pi _ _ hσ).comp
    (measurePreserving_piCongrLeft (fun _ : Fin 2 => fieldCoordinateLaw t) e)

theorem measurePreserving_fieldMap {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 < t)
    (e : ι → Equiv.Perm (Fin 2)) (flags : ι → Fin 2 → Bool) :
    MeasurePreserving (fun (g : ι → Fin 2 → ℝ) x => signedAxisMap (e x) (flags x) (g x))
      (squareFieldLaw ι t) (squareFieldLaw ι t) := by
  letI := isProbabilityMeasure_fieldSiteLaw ht
  exact measurePreserving_pi _ _ (fun x => measurePreserving_signedAxisMap ht (e x) (flags x))

/-- The two transformed minimum energies have identical expected value for any
measurable physical energy observable. Each transformation acts on all sites. -/
theorem integral_comp_fieldMap {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 < t)
    (e : ι → Equiv.Perm (Fin 2)) (flags : ι → Fin 2 → Bool)
    (F : (ι → Fin 2 → ℝ) → ℝ) (hF : Measurable F) :
    (∫ g, F (fun x => signedAxisMap (e x) (flags x) (g x)) ∂squareFieldLaw ι t) =
      ∫ g, F g ∂squareFieldLaw ι t := by
  have h := measurePreserving_fieldMap ht e flags
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.aemeasurable hF.aestronglyMeasurable).symm

end
end RFHeisenberg
