import RFHeisenberg.AnimalTour
import RFHeisenberg.RarityTail

/-! # Probability that an anchored animal visits many marked sites

The animal, as well as the set of its successful sites, can depend on the
sample. Independence is used only within the prescribed residue class.
-/

namespace RFHeisenberg.Chaining
open RFHeisenberg.Block MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def successes (S : Finset (LatticePoint d)) (L : Set (LatticePoint d))
    (E : LatticePoint d → Set Ω) (ω : Ω) : Finset (LatticePoint d) :=
  S.filter (fun z => z ∈ L ∧ ω ∈ E z)

def animalDensityEvent (E : LatticePoint d → Set Ω) (L : Set (LatticePoint d)) (b : ℝ) :
    Set Ω := {ω | ∃ S : Finset (LatticePoint d), AnchoredSupport S ∧
      ((starGraph d).induce (S : Set _)).Connected ∧ b*S.card < (successes S L E ω).card}

def markedBudget (d : ℕ) (b : ℝ) (k : ℕ) : ℕ := ⌊(3*(d:ℝ)*k)/b⌋₊

omit [MeasurableSpace Ω] in
theorem animal_event_subset_tours (hd : 0 < d)
    (E : LatticePoint d → Set Ω) (L : Set (LatticePoint d)) {b : ℝ} (hb : 0 < b) :
    animalDensityEvent E L b ⊆ ⋃ k : ℕ, markedTourEvent E L (k+1) (markedBudget d b (k+1)) := by
  rintro ω ⟨S,ha,hc,hm⟩
  let F := successes S L E ω
  have hsub : F ⊆ S := Finset.filter_subset _ _
  obtain ⟨v,hv,hi,hcost⟩ := marked_animal_enumeration hd ha hc hsub
  have hmark (i : Fin F.card) : v i ∈ L ∧ ω ∈ E (v i) := by
    have h : v i ∈ (F : Set _) := hv ▸ Set.mem_range_self i
    exact (Finset.mem_filter.mp h).2
  have hT : pointTourLength v ≤ markedBudget d b F.card := by
    refine hcost.trans (Nat.le_floor ?_)
    push_cast
    apply (le_div_iff₀ hb).mpr
    change b*(S.card:ℝ) < (F.card:ℝ) at hm
    nlinarith only [mul_le_mul_of_nonneg_left hm.le (show 0 ≤ 3*(d:ℝ) by positivity)]
  have h := markedTourEvent_mem v hT hi (fun i => (hmark i).1) (fun i => (hmark i).2)
  have hpos : 0 < F.card := by
    change b*(S.card:ℝ) < (F.card:ℝ) at hm
    exact_mod_cast lt_of_le_of_lt (by positivity : 0 ≤ b*(S.card:ℝ)) hm
  exact Set.mem_iUnion.mpr ⟨F.card-1,by simpa [Nat.sub_add_cancel hpos] using h⟩

theorem animal_density_probability (hd : 0 < d) (μ : Measure Ω)
    (E : LatticePoint d → Set Ω) (L : Set (LatticePoint d))
    (hm : ∀ z : L, MeasurableSet (E z.val)) (hi : iIndepSet (fun z : L => E z.val) μ)
    (p : ℝ≥0∞) (hp : ∀ z : L, μ (E z.val) ≤ p) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    let r := ENNReal.ofReal ((2/b)^d * Real.exp (3*(d:ℝ)+d)) * p
    μ (animalDensityEvent E L b) ≤ r*(1-r)⁻¹ := by
  apply (measure_mono (animal_event_subset_tours hd E L hb)).trans
  apply markedTours_geometric μ E L hm hi p hp (markedBudget d b) hb hb1
  intro k
  exact (le_div_iff₀ hb).mp (Nat.floor_le (by positivity : 0 ≤ 3*(d:ℝ)*k/b))

theorem animal_density_probability_cap (hd : 0 < d) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : LatticePoint d → Set Ω) (L : Set (LatticePoint d))
    (hm : ∀ z : L, MeasurableSet (E z.val)) (hi : iIndepSet (fun z : L => E z.val) μ)
    (p : ℝ≥0∞) (hp : ∀ z : L, μ (E z.val) ≤ p) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    μ (animalDensityEvent E L b) ≤ min 1 (2*(ENNReal.ofReal ((2/b)^d * Real.exp (3*(d:ℝ)+d))*p)) :=
  geometric_probability_cap (by exact (measure_mono (Set.subset_univ _)).trans_eq (measure_univ))
    (animal_density_probability hd μ E L hm hi p hp hb hb1)

end
end RFHeisenberg.Chaining
