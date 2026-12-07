import RFHeisenberg.AnimalDensity
import RFHeisenberg.ProjectionChanges
import Mathlib.Data.Int.ModEq

/-! # Independent residue classes for (G.1)

Reducing all coordinates modulo R+1 yields (R+1)^d classes. Two distinct
sites in one class are separated by more than R in some coordinate, including
on the negative half-axes. This is exactly the independence hypothesis used
for the threshold indicators in the animal-density bound.
-/

namespace RFHeisenberg.Chaining
open RFHeisenberg.Block MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

abbrev ResidueLabel (d R : ℕ) := Fin d → Fin (R+1)

def residueLabel {d : ℕ} (R : ℕ) (z : LatticePoint d) : ResidueLabel d R :=
  cellRemainder (Nat.zero_lt_succ R) z

def residueClass {d R : ℕ} (c : ResidueLabel d R) : Set (LatticePoint d) :=
  {z | residueLabel R z = c}

theorem card_residue_labels (d R : ℕ) : Fintype.card (ResidueLabel d R) = (R+1)^d := by
  simp [ResidueLabel]

theorem residue_separation {d R : ℕ} {c : ResidueLabel d R}
    {x y : LatticePoint d} (hx : x ∈ residueClass c) (hy : y ∈ residueClass c) (hne : x ≠ y) :
    ∃ i, R < (x i-y i).natAbs := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  refine ⟨i,?_⟩
  have hr := congrArg Fin.val (congrFun (hx.trans hy.symm) i)
  change (x i % (R+1:ℕ)).toNat = (y i % (R+1:ℕ)).toNat at hr
  have hn : (0:ℤ) < (R+1:ℕ) := by positivity
  have h1 := Int.emod_nonneg (x i) hn.ne'
  have h2 := Int.emod_nonneg (y i) hn.ne'
  have hem : x i % (R+1:ℕ) = y i % (R+1:ℕ) := by omega
  have hdvd := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hem)
  exact_mod_cast Int.natAbs_le_of_dvd_ne_zero hdvd (sub_ne_zero.mpr hi)

variable {d R : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The finite-range independence assumption of (G.1), in set form. -/
def RangeIndependent (μ : Measure Ω) (W : LatticePoint d → Ω → ℝ) (R : ℕ) : Prop :=
  ∀ L : Set (LatticePoint d),
    (∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∃ i, R < (x i-y i).natAbs) →
    iIndepFun (fun z : L => W z.val) μ

theorem residue_threshold_independent (μ : Measure Ω) (W : LatticePoint d → Ω → ℝ)
    (hm : ∀ z, Measurable (W z)) (hi : RangeIndependent μ W R)
    (c : ResidueLabel d R) (v : ℝ) :
    iIndepSet (fun z : residueClass c => {ω | v < W z.val ω}) μ := by
  have h := hi (residueClass c) (fun _ hx _ hy hne => residue_separation hx hy hne)
  apply (iIndepSet_iff_meas_biInter (fun z : residueClass c =>
    measurableSet_lt measurable_const (hm z.val))).mpr
  intro S
  exact h.measure_inter_preimage_eq_mul S (sets := fun _ => Set.Ioi v) (fun _ _ => measurableSet_Ioi)

theorem residue_animal_tail (hd : 0 < d) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : LatticePoint d → Ω → ℝ) (hm : ∀ z, Measurable (W z)) (hi : RangeIndependent μ W R)
    (c : ResidueLabel d R) (v : ℝ) {p : ℝ≥0∞} (hp : ∀ z, μ {ω | v < W z ω} ≤ p)
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    μ (animalDensityEvent (fun z => {ω | v < W z ω}) (residueClass c) b) ≤
      min 1 (2*(ENNReal.ofReal ((2/b)^d * Real.exp (3*(d:ℝ)+d))*p)) :=
  animal_density_probability_cap hd μ _ _ (fun z => measurableSet_lt measurable_const (hm z.val))
    (residue_threshold_independent μ W hm hi c v) p (fun z => hp z.val) hb hb1

end RFHeisenberg.Chaining
