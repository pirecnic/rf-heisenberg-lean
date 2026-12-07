import RFHeisenberg.ModelLemmas
import RFHeisenberg.FieldSymmetry
import Mathlib.Tactic

/-! # The optimized observable in (F.6)

The constraint set is fixed before the field is read. A separate minimizer
may be used for each field in the deterministic comparison below.
-/

noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace RFHeisenberg

variable {d N : ℕ}

def minimumEnergy (C : Set (Config d N)) (J : ℝ) (g : Field d N) : ℝ :=
  sInf (hamiltonian J g '' C)

theorem continuous_minimumEnergy {C : Set (Config d N)} (hC : IsCompact C) (J : ℝ) :
    Continuous (minimumEnergy C J) :=
  hC.continuous_sInf (f := hamiltonian J) (continuous_hamiltonian J)

theorem minimumEnergy_attained {C : Set (Config d N)} (hC : IsCompact C)
    (hne : C.Nonempty) (J : ℝ) (g : Field d N) :
    ∃ U ∈ C, minimumEnergy C J g = hamiltonian J g U ∧
      ∀ W ∈ C, hamiltonian J g U ≤ hamiltonian J g W := by
  have hc : Continuous (fun U : Config d N => hamiltonian J g U) := by
    simpa only [Function.comp_apply] using
      (continuous_hamiltonian J).comp
        (continuous_const.prodMk continuous_id : Continuous (fun U : Config d N => (g, U)))
  obtain ⟨U, hU, hmin⟩ := hC.exists_isMinOn hne hc.continuousOn
  have hleast : IsLeast (hamiltonian J g '' C) (hamiltonian J g U) :=
    ⟨⟨U, hU, rfl⟩, by rintro _ ⟨W, hW, rfl⟩; exact isMinOn_iff.mp hmin W hW⟩
  exact ⟨U, hU, hleast.csInf_eq, isMinOn_iff.mp hmin⟩

/-- The site and Cartesian coordinate costs used when revealing the field. -/
def fieldChange (g h : Field d N) : ℝ :=
  ∑ x, (|g x 0 - h x 0| + |g x 1 - h x 1|)

theorem fieldChange_comm (g h : Field d N) : fieldChange g h = fieldChange h g := by
  unfold fieldChange
  apply Finset.sum_congr rfl
  intro x _
  rw [abs_sub_comm (g x 0), abs_sub_comm (g x 1)]

theorem fieldPairing_sub_le (g h : Field d N) (U : Config d N) :
    |fieldPairing g U - fieldPairing h U| ≤ fieldChange g h := by
  unfold fieldPairing fieldChange
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro x _
  have hc : |(U x).cos| ≤ 1 := by
    rw [← Real.Angle.cos_toReal]; exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hs : |(U x).sin| ≤ 1 := by
    rw [← Real.Angle.sin_toReal]; exact abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  rw [show g x 0 * (U x).cos + g x 1 * (U x).sin -
      (h x 0 * (U x).cos + h x 1 * (U x).sin) =
      (g x 0 - h x 0) * (U x).cos + (g x 1 - h x 1) * (U x).sin by ring]
  apply (abs_add_le ..).trans
  simp only [abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hc)
    (mul_le_of_le_one_right (abs_nonneg _) hs)

theorem minimumEnergy_sub_le {C : Set (Config d N)} (hC : IsCompact C)
    (hne : C.Nonempty) (J : ℝ) (g h : Field d N) :
    |minimumEnergy C J g - minimumEnergy C J h| ≤ fieldChange g h := by
  have half (g h : Field d N) :
      minimumEnergy C J g - minimumEnergy C J h ≤ fieldChange g h := by
    obtain ⟨U, _, hg, hmin⟩ := minimumEnergy_attained hC hne J g
    obtain ⟨W, hW, hh, _⟩ := minimumEnergy_attained hC hne J h
    rw [hg, hh]
    have hcouple := (abs_le.mp (fieldPairing_sub_le g h W)).1
    have htrial := hmin W hW
    unfold hamiltonian at *
    linarith
  exact abs_le.mpr ⟨by linarith [half h g, fieldChange_comm h g], half g h⟩

/-- Integrate only the sites in the disagreement region. Values supplied by
the exterior parameter are used verbatim off that region. -/
def fillField (D : Finset (Site d N)) (exterior : Field d N)
    (inside : D → Fin 2 → ℝ) (x : Site d N) : Fin 2 → ℝ :=
  if hx : x ∈ D then inside ⟨x, hx⟩ else exterior x

theorem continuous_fillField (D : Finset (Site d N)) (exterior : Field d N) :
    Continuous (fillField D exterior) := by
  apply continuous_pi
  intro x
  by_cases hx : x ∈ D
  · simpa only [fillField, dif_pos hx] using (continuous_apply (⟨x, hx⟩ : D)
      : Continuous (fun z : D → Fin 2 → ℝ => z ⟨x, hx⟩))
  · simp only [fillField, dif_neg hx]
    exact continuous_const

theorem integrable_continuous_square {ι : Type*} [Fintype ι] {t : ℝ}
    (ht : 0 < t) {F : (ι → Fin 2 → ℝ) → ℝ} (hF : Continuous F) :
    Integrable F (squareFieldLaw ι t) := by
  letI := isProbabilityMeasure_squareFieldLaw ι ht
  let K := Icc (fun (_ : ι) (_ : Fin 2) => -t) (fun _ _ => t)
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨b, hb⟩ := (hK.image hF.norm).bddAbove
  apply Integrable.of_bound hF.aestronglyMeasurable b
  filter_upwards [ae_field_in_square ι ht] with g hg
  exact hb (mem_image_of_mem _ (show g ∈ K from
    ⟨fun i j => (hg i j).1, fun i j => (hg i j).2⟩))

/-- Pointwise in the exterior field, both signed permutations of the interior
give the same expected optimized energy. This is the centering in (F.6). -/
theorem integral_minimumEnergy_increment_zero {C : Set (Config d N)} (hC : IsCompact C)
    (J : ℝ) {t : ℝ} (ht : 0 < t) (D : Finset (Site d N)) (exterior : Field d N)
    (e₁ e₂ : D → Equiv.Perm (Fin 2)) (f₁ f₂ : D → Fin 2 → Bool) :
    (∫ z, (minimumEnergy C J (fillField D exterior
              (fun x => signedAxisMap (e₁ x) (f₁ x) (z x))) -
           minimumEnergy C J (fillField D exterior
              (fun x => signedAxisMap (e₂ x) (f₂ x) (z x)))) ∂squareFieldLaw D t) = 0 := by
  let F := minimumEnergy C J ∘ fillField D exterior
  have hc : Continuous F := (continuous_minimumEnergy hC J).comp (continuous_fillField D exterior)
  have hi := integrable_continuous_square ht hc
  have h₁ := (measurePreserving_fieldMap ht e₁ f₁).integrable_comp_of_integrable hi
  have h₂ := (measurePreserving_fieldMap ht e₂ f₂).integrable_comp_of_integrable hi
  change (∫ z, ((F ∘ fun (g : D → Fin 2 → ℝ) x => signedAxisMap (e₁ x) (f₁ x) (g x)) z -
    (F ∘ fun (g : D → Fin 2 → ℝ) x => signedAxisMap (e₂ x) (f₂ x) (g x)) z)
      ∂squareFieldLaw D t) = 0
  rw [integral_sub h₁ h₂]
  exact sub_eq_zero.mpr ((integral_comp_fieldMap ht e₁ f₁ F hc.measurable).trans
    (integral_comp_fieldMap ht e₂ f₂ F hc.measurable).symm)

theorem signedAxisMap_mem_square {t : ℝ} (e : Equiv.Perm (Fin 2)) (f : Fin 2 → Bool)
    (z : Fin 2 → ℝ) (hz : ∀ i, z i ∈ Icc (-t) t) (i : Fin 2) :
    signedAxisMap e f z i ∈ Icc (-t) t := by
  obtain ⟨j, rfl⟩ := e.surjective i
  unfold signedAxisMap
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  split
  · exact ⟨neg_le_neg (hz j).2, by linarith [(hz j).1]⟩
  · exact hz j

/-- A single revealed site in the disagreement region can change the optimum
by at most 4t, even as the minimizing configuration changes. -/
theorem minimumEnergy_site_oscillation {C : Set (Config d N)} (hC : IsCompact C)
    (hne : C.Nonempty) (J t : ℝ) (D : Finset (Site d N)) (exterior : Field d N)
    (e : D → Equiv.Perm (Fin 2)) (f : D → Fin 2 → Bool)
    (i : D) (g h : D → Fin 2 → ℝ) (hg : ∀ x k, g x k ∈ Icc (-t) t)
    (hh : ∀ x k, h x k ∈ Icc (-t) t) (hagree : ∀ j, j ≠ i → g j = h j) :
    |minimumEnergy C J (fillField D exterior (fun x => signedAxisMap (e x) (f x) (g x))) -
     minimumEnergy C J (fillField D exterior (fun x => signedAxisMap (e x) (f x) (h x)))|
       ≤ 4 * t := by
  let T (z : D → Fin 2 → ℝ) := fillField D exterior (fun x => signedAxisMap (e x) (f x) (z x))
  refine (minimumEnergy_sub_le hC hne J (T g) (T h)).trans ?_
  have hagree' (x : Site d N) (hx : x ≠ i.val) : T g x = T h x := by
    by_cases hD : x ∈ D
    · simp only [T, fillField, dif_pos hD, hagree ⟨x, hD⟩ (fun eq => hx (congrArg Subtype.val eq))]
    · simp only [T, fillField, dif_neg hD]
  have hterm (k : Fin 2) : |T g i k - T h i k| ≤ 2*t := by
    have h₁ := signedAxisMap_mem_square (e i) (f i) (g i) (hg i) k
    have h₂ := signedAxisMap_mem_square (e i) (f i) (h i) (hh i) k
    simp only [T, fillField, dif_pos i.property]
    exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₂.1, h₁.2]⟩
  unfold fieldChange
  rw [Finset.sum_eq_single i.val]
  · linarith [hterm 0, hterm 1]
  · intro j _ hj
    simp [hagree' j hj]
  · simp

end RFHeisenberg
