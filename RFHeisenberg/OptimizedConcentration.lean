import RFHeisenberg.BoundedDifferences
import RFHeisenberg.OptimizedEnergy

/-! # Exponential moment for the difference of two optimized energies (F.6)

The exterior field is fixed arbitrarily and is shared by both optimizations.
Only sites of the prescribed difference region are sampled in this integral.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators
noncomputable section

namespace RFHeisenberg

theorem continuous_siteSymmetries {ι : Type*}
    (e : ι → Equiv.Perm (Fin 2)) (b : ι → Fin 2 → Bool) :
    Continuous (fun (z : ι → Fin 2 → ℝ) x => signedAxisMap (e x) (b x) (z x)) := by
  apply continuous_pi
  intro x
  apply continuous_pi
  intro i
  obtain ⟨j, rfl⟩ := (e x).surjective i
  simp only [signedAxisMap, MeasurableEquiv.piCongrLeft_apply_apply]
  have hc : Continuous (fun z : ι → Fin 2 → ℝ => z x j) :=
    (continuous_apply j).comp (continuous_apply x)
  split
  · exact hc.neg
  · exact hc

/-- At any fixed exterior, the two transformed minima have a centered
increment with sub-Gaussian exponent proportional to the number of sites
where transformations may differ. The optimization class is deterministic. -/
theorem minimumEnergy_increment_exp_le {d N : ℕ} {C : Set (Config d N)}
    (hC : IsCompact C) (hne : C.Nonempty) (J : ℝ) {t : ℝ} (ht : 0 < t)
    (D : Finset (Site d N)) (exterior : Field d N)
    (e₁ e₂ : D → Equiv.Perm (Fin 2)) (b₁ b₂ : D → Fin 2 → Bool) (s : ℝ) :
    (∫ z, Real.exp (s *
      (minimumEnergy C J (fillField D exterior (fun x => signedAxisMap (e₁ x) (b₁ x) (z x))) -
       minimumEnergy C J (fillField D exterior (fun x => signedAxisMap (e₂ x) (b₂ x) (z x)))))
      ∂squareFieldLaw D t) ≤ Real.exp (32 * (D.card : ℝ) * t^2 * s^2) := by
  let G (e : D → Equiv.Perm (Fin 2)) (b : D → Fin 2 → Bool) (z : D → Fin 2 → ℝ) :=
    minimumEnergy C J (fillField D exterior (fun x => signedAxisMap (e x) (b x) (z x)))
  let F (z : D → Fin 2 → ℝ) := G e₁ b₁ z - G e₂ b₂ z
  have hg (e : D → Equiv.Perm (Fin 2)) (b : D → Fin 2 → Bool) : Continuous (G e b) := by
    exact ((continuous_minimumEnergy hC J).comp (continuous_fillField D exterior)).comp
      (continuous_siteSymmetries e b)
  have hmean : (∫ z, F z ∂squareFieldLaw D t) = 0 :=
    integral_minimumEnergy_increment_zero hC J ht D exterior e₁ e₂ b₁ b₂
  let osc : D → ℝ≥0 := fun _ => ⟨8*t, by positivity⟩
  have hOsc (i : D) (x y : D → Fin 2 → ℝ)
      (hx : ∀ j k, x j k ∈ Icc (-t) t) (hy : ∀ j k, y j k ∈ Icc (-t) t)
      (hxy : ∀ j, j ≠ i → x j = y j) : |F x - F y| ≤ osc i := by
    have havg (e b) : |G e b x - G e b y| ≤ 4*t :=
      minimumEnergy_site_oscillation hC hne J t D exterior e b i x y hx hy hxy
    have h₁ := abs_le.mp (havg e₁ b₁)
    have h₂ := abs_le.mp (havg e₂ b₂)
    change |(G e₁ b₁ x - G e₂ b₂ x) - (G e₁ b₁ y - G e₂ b₂ y)| ≤ 8*t
    exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩
  have h := exp_integral_squareField_of_siteOsc ht F ((hg e₁ b₁).sub (hg e₂ b₂)) osc hOsc s
  rw [hmean, mul_zero, add_zero] at h
  refine h.trans_eq ?_
  congr 1
  simp [osc, nsmul_eq_mul]
  ring

/-- Equation (F.6) for the entire random field. Only sites in `D` contribute
to the bound, even when the common transformation on its complement is
nontrivial. Disjoint blocks with at most `v` sites produce `D.card ≤ v * (# blocks)`. -/
theorem minimumEnergy_fieldMap_increment_exp_le {d N : ℕ} {C : Set (Config d N)}
    (hC : IsCompact C) (hne : C.Nonempty) (J : ℝ) {t : ℝ} (ht : 0 < t)
    (D : Finset (Site d N)) (e₁ e₂ : Site d N → Equiv.Perm (Fin 2))
    (b₁ b₂ : Site d N → Fin 2 → Bool)
    (he : ∀ x ∉ D, e₁ x = e₂ x) (hb : ∀ x ∉ D, b₁ x = b₂ x) (s : ℝ) :
    (∫ g : Field d N, Real.exp (s *
      (minimumEnergy C J (fun x => signedAxisMap (e₁ x) (b₁ x) (g x)) -
       minimumEnergy C J (fun x => signedAxisMap (e₂ x) (b₂ x) (g x))))
      ∂squareFieldLaw (Site d N) t) ≤ Real.exp (32 * (D.card : ℝ) * t^2 * s^2) := by
  letI := isProbabilityMeasure_fieldSiteLaw ht
  let Outside := {x : Site d N // x ∉ D}
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Site d N => Fin 2 → ℝ) (· ∈ D)
  let ν := (squareFieldLaw D t).prod (squareFieldLaw Outside t)
  have hm : MeasurePreserving E.symm ν (squareFieldLaw (Site d N) t) := by
    dsimp [ν, E, squareFieldLaw, Outside]
    convert (measurePreserving_piEquivPiSubtypeProd (fun _ : Site d N => fieldSiteLaw t)
      (· ∈ D)).symm using 1
    congr 3
    exact Subsingleton.elim _ _
  let F (g : Field d N) := Real.exp (s *
    (minimumEnergy C J (fun x => signedAxisMap (e₁ x) (b₁ x) (g x)) -
     minimumEnergy C J (fun x => signedAxisMap (e₂ x) (b₂ x) (g x))))
  have hF : Continuous F := Real.continuous_exp.comp (continuous_const.mul
    (((continuous_minimumEnergy hC J).comp (continuous_siteSymmetries e₁ b₁)).sub
      ((continuous_minimumEnergy hC J).comp (continuous_siteSymmetries e₂ b₂))))
  have hI := hm.integrable_comp_of_integrable (integrable_continuous_square ht hF)
  let outside (o : Outside → Fin 2 → ℝ) (k : Site d N) : Fin 2 → ℝ :=
    if h : k ∈ D then 0 else signedAxisMap (e₁ k) (b₁ k) (o ⟨k,h⟩)
  have slice (o : Outside → Fin 2 → ℝ) (e : Site d N → Equiv.Perm (Fin 2))
      (b : Site d N → Fin 2 → Bool) (he' : ∀ j ∉ D, e j = e₁ j)
      (hb' : ∀ j ∉ D, b j = b₁ j) (u : D → Fin 2 → ℝ) :
      (fun x => signedAxisMap (e x) (b x) (E.symm (u,o) x)) =
        fillField D (outside o) (fun j => signedAxisMap (e j) (b j) (u j)) := by
    funext j
    change signedAxisMap _ _ (if h : j ∈ D then u ⟨j,h⟩ else o ⟨j,h⟩) = _
    by_cases hj : j ∈ D
    · simp [hj, fillField]
    · simp [hj, fillField, outside, he' j hj, hb' j hj]
  let A := Real.exp (32 * (D.card : ℝ) * t^2 * s^2)
  have hslice (o : Outside → Fin 2 → ℝ) :
      (∫ u, F (E.symm (u,o)) ∂squareFieldLaw D t) ≤ A := by
    simp only [F, slice o e₁ b₁ (fun _ _ => rfl) (fun _ _ => rfl),
      slice o e₂ b₂ (fun j hj => (he j hj).symm) (fun j hj => (hb j hj).symm)]
    exact minimumEnergy_increment_exp_le hC hne J ht D (outside o) _ _ _ _ s
  change (∫ g, F g ∂squareFieldLaw (Site d N) t) ≤ A
  rw [← hm.integral_comp' F]
  change (∫ z, (F ∘ E.symm) z ∂ν) ≤ A
  letI := isProbabilityMeasure_squareFieldLaw Outside ht
  letI := isProbabilityMeasure_squareFieldLaw D ht
  rw [integral_prod_symm _ hI]
  calc
    _ ≤ ∫ _ : Outside → Fin 2 → ℝ, A ∂squareFieldLaw Outside t := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => (Real.exp_pos _).le
      · exact integrable_const _
      · exact Filter.Eventually.of_forall hslice
    _ = _ := by simp

end RFHeisenberg
