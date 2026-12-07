import RFHeisenberg.ObservedMarkReads
import RFHeisenberg.PhysicalRotationColor

/-! A local mark valid simultaneously after every blockwise field rotation. -/
namespace RFHeisenberg.Collar
open Seed Chaining MeasureTheory
open scoped ENNReal
noncomputable section
variable {d N w : ℕ}

private def coloredField (hw : 0<w) (hN : w≤N) (col : Cell d → FieldColor)
    (g : Field d N) (x : Site d N) : Fin 2 → ℝ :=
  signedAxisMap (col (rectOwner hw hN x)).1 (col (rectOwner hw hN x)).2 (g x)

private abbrev Pattern (v : Cell d) (k : ℕ) := ↥(cube v k) → FieldColor

private def extendPattern {v : Cell d} {k : ℕ} (u : Pattern v k) (y : Cell d) : FieldColor :=
  if hy : y ∈ cube v k then u ⟨y,hy⟩ else exteriorSymmetry

/-- The maximum runs over colors on coarse blocks meeting the read region,
so the number of deterministic input transformations is independent of `w,N`. -/
def rotatedMarkEnvelope (hw : 0<w) (hN : w≤N) (k : ℕ)
    (Z : Cell d → Field d N → ℝ) (v : Cell d) (g : Field d N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun u : Pattern v k =>
    Z v (coloredField hw hN (extendPattern u) g)

private theorem coloredField_law (hw : 0<w) (hN : w≤N) (col : Cell d → FieldColor)
    {t : ℝ} (ht : 0<t) : MeasurePreserving (coloredField hw hN col)
      (squareFieldLaw (Site d N) t) (squareFieldLaw (Site d N) t) :=
  measurePreserving_fieldMap ht _ _

theorem rotatedMarkEnvelope_measurable (hw : 0<w) (hN : w≤N) (k : ℕ)
    (Z : Cell d → Field d N → ℝ) (hm : ∀ v, Measurable (Z v)) (v : Cell d) :
    Measurable (rotatedMarkEnvelope hw hN k Z v) := by
  have h := Finset.measurable_sup' (s:=Finset.univ) (ι:=Pattern v k)
    (f:=fun u => Z v ∘ coloredField hw hN (extendPattern u))
    Finset.univ_nonempty (fun u _ => (hm v).comp
      (coloredField_law hw hN (extendPattern u) (by norm_num : (0:ℝ)<1)).measurable)
  convert h using 1
  funext g
  rw [Finset.sup'_apply]
  rfl

theorem rotatedMarkEnvelope_local (hw : 0<w) (hN : w≤N) (k : ℕ)
    (Z : Cell d → Field d N → ℝ)
    (hZ : ∀ v g g', (∀ y ∈ rectMarkReads hw hN v k, g y=g' y) → Z v g=Z v g') :
    ∀ v g g', (∀ y ∈ rectMarkReads hw hN v k, g y=g' y) →
      rotatedMarkEnvelope hw hN k Z v g = rotatedMarkEnvelope hw hN k Z v g' := by
  intro v g g' hh
  apply Finset.sup'_congr Finset.univ_nonempty rfl
  intro u _
  apply hZ
  intro y hy
  simp only [coloredField, hh y hy]

/-- The maximum covers a global coarse coloring even if that coloring has
been selected after the physical field has been observed. -/
theorem coloredField_le_rotatedMarkEnvelope (hw : 0<w) (hN : w≤N) (k : ℕ)
    (Z : Cell d → Field d N → ℝ)
    (hZ : ∀ v g g', (∀ y ∈ rectMarkReads hw hN v k, g y=g' y) → Z v g=Z v g')
    (col : Cell d → FieldColor) (v : Cell d) (g : Field d N) :
    Z v (coloredField hw hN col g) ≤ rotatedMarkEnvelope hw hN k Z v g := by
  let u : Pattern v k := fun y => col y.val
  have he : Z v (coloredField hw hN col g)=Z v (coloredField hw hN (extendPattern u) g) := by
    apply hZ
    intro y hy
    have hmem := (Finset.mem_filter.mp hy).2
    simp [coloredField, extendPattern, hmem, u]
  exact he.le.trans (Finset.le_sup' (f:=fun u => Z v (coloredField hw hN (extendPattern u) g))
    (Finset.mem_univ _))

/-- The same envelope includes the original field. -/
theorem original_le_rotatedMarkEnvelope (hw : 0<w) (hN : w≤N) (k : ℕ)
    (Z : Cell d → Field d N → ℝ)
    (hZ : ∀ v g g', (∀ y ∈ rectMarkReads hw hN v k, g y=g' y) → Z v g=Z v g')
    (v : Cell d) (g : Field d N) : Z v g ≤ rotatedMarkEnvelope hw hN k Z v g := by
  let col : Cell d → FieldColor := fun _ => quarterColor 0
  have h : coloredField hw hN col g = g := by
    funext x
    exact (quarterColor_action 0 g x)
  simpa only [h] using coloredField_le_rotatedMarkEnvelope hw hN k Z hZ col v g

/-- The actual surgery field has constant color on each fine-site owner's block.
Only the local maximum, and not the surgery field itself, enters the moment bound. -/
theorem surgery_le_rotatedMarkEnvelope (hw : 0<w) (hN : w≤N) (k : ℕ)
    (Z : Cell d → Field d N → ℝ)
    (hZ : ∀ v g g', (∀ y ∈ rectMarkReads hw hN v k, g y=g' y) → Z v g=Z v g')
    (A : Finset (Cell d)) (p : Real.Angle)
    (axis : (CoarseComplement A).ConnectedComponent → Real.Angle) (v : Cell d) (g : Field d N) :
    Z v (rotatedField (componentRotation N w A p axis) g) ≤ rotatedMarkEnvelope hw hN k Z v g := by
  let col (y : Cell d) := angleColor (if hy : y∈A then 0 else
    p-axis ((CoarseComplement A).connectedComponentMk ⟨y,hy⟩))
  have h : rotatedField (componentRotation N w A p axis) g = coloredField hw hN col g := by
    funext x
    simp only [rotatedField, coloredField, componentRotation, globalOwner_gridSite hw hN, col]
  rw [h]
  exact coloredField_le_rotatedMarkEnvelope hw hN k Z hZ col v g

/-- The p-norm of the q-th power loses at most the fixed number of block color patterns. -/
theorem rotatedMarkEnvelope_moment (hw : 0<w) (hN : w≤N) (k : ℕ)
    (Z : Cell d → Field d N → ℝ) (hm : ∀ v, Measurable (Z v)) (hz : ∀ v g, 0 ≤ Z v g)
    (v : Cell d) {t : ℝ} (ht : 0<t) (q : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    let ν := squareFieldLaw (Site d N) t
    eLpNorm (fun g => (rotatedMarkEnvelope hw hN k Z v g)^q) p ν ≤
      (8:ℝ≥0∞)^((2*k+1)^d) * eLpNorm (fun g => Z v g ^ q) p ν := by
  intro ν
  let f (u : Pattern v k) (g : Field d N) := Z v (coloredField hw hN (extendPattern u) g)^q
  have ht' (u : Pattern v k) := coloredField_law hw hN (extendPattern u) ht
  have hf u : Measurable (f u) := ((hm v).comp (ht' u).measurable).pow_const _
  have hmeq (u : Pattern v k) : eLpNorm (f u) p ν=eLpNorm (fun g => Z v g ^ q) p ν :=
    eLpNorm_comp_measurePreserving ((hm v).pow_const _).aestronglyMeasurable (ht' u)
  have hs : eLpNorm (fun g => (rotatedMarkEnvelope hw hN k Z v g)^q) p ν ≤
      eLpNorm (∑ u, f u) p ν := by
    apply eLpNorm_mono_real
    intro g
    obtain ⟨u,_,he⟩ := Finset.exists_mem_eq_sup' (s:=Finset.univ) Finset.univ_nonempty
      (fun u : Pattern v k => Z v (coloredField hw hN (extendPattern u) g))
    change ‖(Finset.univ.sup' _ _)^q‖ ≤ _
    rw [he, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hz v _) _), Finset.sum_apply]
    exact Finset.single_le_sum (f:=fun u => f u g)
      (fun w _ => pow_nonneg (hz v _) _) (Finset.mem_univ u)
  apply hs.trans ((eLpNorm_sum_le (fun u _ => (hf u).aestronglyMeasurable) hp).trans ?_)
  have hcard : Fintype.card (Pattern v k)=8^((2*k+1)^d) := by
    change Fintype.card (↥(cube v k) → FieldColor) = _
    rw [Fintype.card_fun, physical_fieldColor_card, Fintype.card_coe, card_cube]
  simp only [hmeq, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, le_refl]

end
end RFHeisenberg.Collar
