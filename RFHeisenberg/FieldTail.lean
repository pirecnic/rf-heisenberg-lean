import RFHeisenberg.OptimizedConcentration

/-! # Absolute tail for two optimized energies under the same field -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace RFHeisenberg

/-- A two-sided Gaussian tail obtained by using both signs of the exponential
parameter. The strict event fits the single-link hypothesis used by chaining. -/
theorem abs_tail_of_exp_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (X : Ω → ℝ) {v y : ℝ} (hv : 0 < v) (hy : 0 ≤ y)
    (hI : ∀ s, Integrable (fun g => Real.exp (s * X g)) μ)
    (hM : ∀ s, mgf X μ s ≤ Real.exp (v * s^2)) :
    μ {g | y < |X g|} ≤ ENNReal.ofReal (2 * Real.exp (-y^2/(4*v))) := by
  let c : ℝ≥0 := ⟨2*v, by positivity⟩
  have hX : HasSubgaussianMGF X c μ := by
    refine ⟨hI, fun s => (hM s).trans_eq ?_⟩
    change Real.exp (v*s^2) = Real.exp ((2*v)*s^2/2)
    congr 1
    ring
  have hc : 2*(c : ℝ) = 4*v := by change 2*(2*v) = 4*v; ring
  have upper := hX.measure_ge_le hy
  rw [hc] at upper
  have lower : μ.real {g | X g ≤ -y} ≤ Real.exp (-y^2/(4*v)) := by
    have h := hX.neg.measure_ge_le hy
    have hset : {g | y ≤ (-X) g} = {g | X g ≤ -y} := by
      ext g
      change y ≤ -X g ↔ X g ≤ -y
      constructor <;> intro h <;> linarith
    rwa [hc, hset] at h
  have hsub : {g | y < |X g|} ⊆ {g | y ≤ X g} ∪ {g | X g ≤ -y} := by
    intro g hg
    change y < |X g| at hg
    change y ≤ X g ∨ X g ≤ -y
    rcases le_total 0 (X g) with h | h
    · left; simpa only [abs_of_nonneg h] using hg.le
    · right
      have hh : y < -X g := by simpa only [mem_setOf_eq, abs_of_nonpos h] using hg
      linarith
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- (F.6) in tail form for a pair of field transformations agreeing off `D`.
`m` is any positive upper bound for the number of microscopic disagreement
sites; the same estimate therefore includes the empty difference region. -/
theorem minimumEnergy_fieldMap_increment_tail {d N : ℕ} {C : Set (Config d N)}
    (hC : IsCompact C) (hne : C.Nonempty) (J : ℝ) {t : ℝ} (ht : 0 < t)
    (D : Finset (Site d N)) (e₁ e₂ : Site d N → Equiv.Perm (Fin 2))
    (b₁ b₂ : Site d N → Fin 2 → Bool)
    (he : ∀ x ∉ D, e₁ x = e₂ x) (hb : ∀ x ∉ D, b₁ x = b₂ x)
    (m y : ℝ) (hm : 0 < m) (hD : (D.card : ℝ) ≤ m) (hy : 0 ≤ y) :
    squareFieldLaw (Site d N) t {g | y <
      |minimumEnergy C J (fun x => signedAxisMap (e₁ x) (b₁ x) (g x)) -
       minimumEnergy C J (fun x => signedAxisMap (e₂ x) (b₂ x) (g x))|} ≤
      ENNReal.ofReal (2 * Real.exp (-y^2/(128*m*t^2))) := by
  let X (g : Field d N) := minimumEnergy C J (fun x => signedAxisMap (e₁ x) (b₁ x) (g x)) -
    minimumEnergy C J (fun x => signedAxisMap (e₂ x) (b₂ x) (g x))
  have hc : Continuous X := ((continuous_minimumEnergy hC J).comp
    (continuous_siteSymmetries e₁ b₁)).sub ((continuous_minimumEnergy hC J).comp
    (continuous_siteSymmetries e₂ b₂))
  letI := isProbabilityMeasure_squareFieldLaw (Site d N) ht
  have hM (s : ℝ) : mgf X (squareFieldLaw (Site d N) t) s ≤
      Real.exp ((32*m*t^2)*s^2) := by
    refine (minimumEnergy_fieldMap_increment_exp_le hC hne J ht D e₁ e₂ b₁ b₂ he hb s).trans ?_
    gcongr
  have h := abs_tail_of_exp_moment X (by positivity : 0 < 32*m*t^2) hy (fun s =>
    integrable_continuous_square ht (Real.continuous_exp.comp (continuous_const.mul hc))) hM
  rwa [show 4*(32*m*t^2) = 128*m*t^2 by ring] at h


/-- In terms of the exact cardinality of the microscopic disagreement set. -/
theorem minimumEnergy_fieldMap_increment_tail_card {d N : ℕ} {C : Set (Config d N)}
    (hC : IsCompact C) (hne : C.Nonempty) (J : ℝ) {t : ℝ} (ht : 0 < t)
    (D : Finset (Site d N)) (hD : D.Nonempty) (e₁ e₂ : Site d N → Equiv.Perm (Fin 2))
    (b₁ b₂ : Site d N → Fin 2 → Bool)
    (he : ∀ x ∉ D, e₁ x = e₂ x) (hb : ∀ x ∉ D, b₁ x = b₂ x)
    {y : ℝ} (hy : 0 ≤ y) :
    squareFieldLaw (Site d N) t {g | y <
      |minimumEnergy C J (fun x => signedAxisMap (e₁ x) (b₁ x) (g x)) -
       minimumEnergy C J (fun x => signedAxisMap (e₂ x) (b₂ x) (g x))|} ≤
      ENNReal.ofReal (2 * Real.exp (-y^2/(128 * (D.card : ℝ)*t^2))) :=
  minimumEnergy_fieldMap_increment_tail hC hne J ht D e₁ e₂ b₁ b₂ he hb D.card y
    (by exact_mod_cast Finset.card_pos.mpr hD) le_rfl hy
end RFHeisenberg
