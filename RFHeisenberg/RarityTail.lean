import RFHeisenberg.FaceTourBudget
import RFHeisenberg.EntropyEstimate
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Ordered distinct rare sites in the anchored-animal estimate (G.1)

An ordered list records the first visits to distinct marked sites. Its signed
coordinate displacements give a finite code. The probability of a fixed list
is bounded by a product using the independence on the chosen residue class.
-/

namespace RFHeisenberg.Chaining
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open RFHeisenberg.Block
noncomputable section
open scoped Classical

variable {d k T : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Marked positions in the one residue class which may supply the rare sites. -/
def DistinctMarkTour (d k T : ℕ) (L : Set (LatticePoint d)) :=
  {v : Fin k → LatticePoint d //
     pointTourLength v ≤ T ∧ Function.Injective v ∧ ∀ i, v i ∈ L}

private def markCode (L : Set (LatticePoint d)) (v : DistinctMarkTour d k T L) :
    SignedStepVector (d*k) T := by
  let delta (s : Fin d × Fin k) := tourIncrement v.val s.2 s.1
  refine ⟨fun h => delta (finProdFinEquiv.symm h), ?_⟩
  calc
    _ = ∑ s : Fin d × Fin k, (delta s).natAbs :=
      finProdFinEquiv.symm.sum_comp (fun s => (delta s).natAbs)
    _ = pointTourLength v.val := by rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
    _ ≤ T := v.property.1

private theorem markCode_inj (L : Set (LatticePoint d)) :
    Function.Injective (markCode (k := k) (T := T) L) := by
  intro x y h
  have he := congrArg Subtype.val h
  have hinc : tourIncrement x.val = tourIncrement y.val := by
    funext j i
    simpa only [markCode, Equiv.symm_apply_apply] using congrFun he (finProdFinEquiv (i,j))
  have hrec (j : Fin (k+1)) : Fin.cons (α := fun _ => LatticePoint d) 0 x.val j =
      Fin.cons (α := fun _ => LatticePoint d) 0 y.val j := by
    induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      have hj := congrFun hinc j
      unfold tourIncrement at hj
      rw [ih] at hj
      funext i
      exact sub_left_inj.mp (congrFun hj i)
  apply Subtype.ext
  funext j
  simpa using hrec j.succ

noncomputable instance (L : Set (LatticePoint d)) : Fintype (DistinctMarkTour d k T L) :=
  Fintype.ofInjective _ (markCode_inj L)

theorem distinctMarkTour_card (L : Set (LatticePoint d)) :
    Fintype.card (DistinctMarkTour d k T L) ≤ 2^(d*k) * (T+d*k).choose (d*k) :=
  (Fintype.card_le_of_injective _ (markCode_inj L)).trans (card_signedStepVector_le _ _)

private def markRange {L : Set (LatticePoint d)} (v : DistinctMarkTour d k T L) : Finset L :=
  Finset.univ.map ⟨fun i => ⟨v.val i, v.property.2.2 i⟩,
    fun _ _ h => v.property.2.1 (congrArg Subtype.val h)⟩

/-- Union of the actual events that an ordered list of distinct rare sites exists. -/
def markedTourEvent (E : LatticePoint d → Set Ω) (L : Set (LatticePoint d)) (k T : ℕ) : Set Ω :=
  ⋃ v : DistinctMarkTour d k T L, ⋂ z ∈ markRange v, E z.val

omit [MeasurableSpace Ω] in
theorem markedTourEvent_mem {E : LatticePoint d → Set Ω} {L : Set (LatticePoint d)}
    {ω : Ω} (v : Fin k → LatticePoint d) (hT : pointTourLength v ≤ T)
    (hj : Function.Injective v) (hL : ∀ i, v i ∈ L) (hm : ∀ i, ω ∈ E (v i)) :
    ω ∈ markedTourEvent E L k T := by
  apply Set.mem_iUnion.mpr
  refine ⟨⟨v,hT,hj,hL⟩, Set.mem_iInter.mpr (fun z => Set.mem_iInter.mpr (fun hz => ?_))⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
  exact hm i

/-- The fixed-k probability estimate with its explicit finite signed-step
count. Independence is required only among the sites of the specified class. -/
theorem markedTourEvent_measure_le (μ : Measure Ω) (E : LatticePoint d → Set Ω)
    (L : Set (LatticePoint d)) (hm : ∀ z : L, MeasurableSet (E z.val))
    (hi : iIndepSet (fun z : L => E z.val) μ) (p : ℝ≥0∞) (hp : ∀ z : L, μ (E z.val) ≤ p)
    (k T : ℕ) :
    μ (markedTourEvent E L k T) ≤ (2^(d*k) * (T+d*k).choose (d*k) : ℕ) * p^k := by
  have hlist (v : DistinctMarkTour d k T L) : μ (⋂ z ∈ markRange v, E z.val) ≤ p^k := by
    rw [(iIndepSet_iff_meas_biInter hm).mp hi]
    calc
      _ ≤ ∏ _z ∈ markRange v, p := Finset.prod_le_prod' (fun z _ => hp z)
      _ = p^k := by simp [markRange]
  calc
    _ ≤ ∑ v : DistinctMarkTour d k T L, μ (⋂ z ∈ markRange v, E z.val) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _v : DistinctMarkTour d k T L, p^k := Finset.sum_le_sum (fun v _ => hlist v)
    _ = (Fintype.card (DistinctMarkTour d k T L) : ℝ≥0∞) * p^k := by simp
    _ ≤ _ := by
      gcongr
      exact_mod_cast distinctMarkTour_card L

/-- With a path of budget at most D*k/b, the finite code factor is at
most ((2/b)^d exp(D+d))^k. This bound also covers zero marks. -/
theorem markedTourCode_le_power (d k T : ℕ) {D b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hT : (T : ℝ)*b ≤ D*k) :
    ((2^(d*k) * (T+d*k).choose (d*k) : ℕ) : ℝ) ≤
      ((2/b)^d * Real.exp (D+d))^k := by
  have hrate : ((T+d*k : ℕ) : ℝ)/(1/b) ≤ (k : ℝ)*(D+d) := by
    push_cast
    rw [div_div_eq_mul_div, div_one]
    have hd := mul_le_mul_of_nonneg_left hb1 (by positivity : (0:ℝ) ≤ d*k)
    linarith
  have hbin := choose_le_weighted_exp (T+d*k) (d*k) (one_div_pos.mpr hb)
  push_cast
  calc
    _ ≤ (2:ℝ)^(d*k)*((1/b)^(d*k)*Real.exp (((T+d*k : ℕ):ℝ)/(1/b))) := by gcongr
    _ ≤ (2:ℝ)^(d*k)*((1/b)^(d*k)*Real.exp ((k:ℝ)*(D+d))) := by gcongr
    _ = _ := by
      rw [Real.exp_nat_mul, mul_pow, ← pow_mul, ← mul_assoc, ← mul_pow]
      congr 2
      ring

/-- The countable union over positive numbers of marked sites. The field
events for different lists can be dependent. -/
theorem markedTours_geometric (μ : Measure Ω) (E : LatticePoint d → Set Ω)
    (L : Set (LatticePoint d)) (hm : ∀ z : L, MeasurableSet (E z.val))
    (hi : iIndepSet (fun z : L => E z.val) μ) (p : ℝ≥0∞) (hp : ∀ z : L, μ (E z.val) ≤ p)
    (T : ℕ → ℕ) {D b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hT : ∀ k, (T k : ℝ)*b ≤ D*k) :
    let r := ENNReal.ofReal ((2/b)^d * Real.exp (D+d)) * p
    μ (⋃ k : ℕ, markedTourEvent E L (k+1) (T (k+1))) ≤ r*(1-r)⁻¹ := by
  let C := (2/b)^d * Real.exp (D+d)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlist (k : ℕ) : μ (markedTourEvent E L k (T k)) ≤ (ENNReal.ofReal C*p)^k := by
    apply (markedTourEvent_measure_le μ E L hm hi p hp k (T k)).trans
    rw [mul_pow]
    apply mul_le_mul_right'
    have h := ENNReal.ofReal_le_ofReal (markedTourCode_le_power d k (T k) hb hb1 (hT k))
    simpa only [C, ENNReal.ofReal_natCast, ENNReal.ofReal_pow hC] using h
  calc
    _ ≤ ∑' k : ℕ, μ (markedTourEvent E L (k+1) (T (k+1))) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, (ENNReal.ofReal C*p)^(k+1) := ENNReal.tsum_le_tsum (fun k => hlist (k+1))
    _ = _ := ENNReal.tsum_geometric_add_one _

/-- Combining the geometric series with the probability cap one eliminates
the pole at rate one and gives at most twice the one-mark rate. -/
theorem geometric_probability_cap {q r : ℝ≥0∞}
    (h1 : q ≤ 1) (hg : q ≤ r*(1-r)⁻¹) : q ≤ min 1 (2*r) := by
  refine le_min h1 ?_
  by_cases h : r ≤ (2 : ℝ≥0∞)⁻¹
  · have ha : (2 : ℝ≥0∞)⁻¹ ≤ 1-r := by
      rw [← ENNReal.one_sub_inv_two]
      exact tsub_le_tsub_left h _
    have hinv := ENNReal.inv_le_inv' ha
    rw [inv_inv] at hinv
    simpa only [mul_comm r] using hg.trans (mul_le_mul_left' hinv r)
  · have h' : (2 : ℝ≥0∞)⁻¹ ≤ r := le_of_not_ge h
    calc
      q ≤ 1 := h1
      _ = (2 : ℝ≥0∞)*2⁻¹ := (ENNReal.mul_inv_cancel (by norm_num) (by simp)).symm
      _ ≤ _ := mul_le_mul_left' h' 2

/-- Every event witnessed by an ordered list of k>0 distinct marks, with
total displacement charged to D*k/b, has probability at most
min(1, 2*((2/b)^d exp(D+d))*p). The estimate is uniform in the ambient box. -/
theorem rare_marked_witness_measure_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : LatticePoint d → Set Ω) (L : Set (LatticePoint d)) (hm : ∀ z : L, MeasurableSet (E z.val))
    (hi : iIndepSet (fun z : L => E z.val) μ) (p : ℝ≥0∞) (hp : ∀ z : L, μ (E z.val) ≤ p)
    {D b : ℝ} (hD : 0 ≤ D) (hb : 0 < b) (hb1 : b ≤ 1) (A : Set Ω)
    (hw : ∀ ω ∈ A, ∃ (k : ℕ) (v : Fin (k+1) → LatticePoint d),
      Function.Injective v ∧ (∀ i, v i ∈ L ∧ ω ∈ E (v i)) ∧
        (pointTourLength v : ℝ)*b ≤ D*(k+1)) :
    μ A ≤ min 1 (2*(ENNReal.ofReal ((2/b)^d * Real.exp (D+d)) *p)) := by
  let T (k : ℕ) : ℕ := ⌊D*k/b⌋₊
  have hT (k : ℕ) : (T k : ℝ)*b ≤ D*k := by
    apply (le_div_iff₀ hb).mp
    exact Nat.floor_le (by positivity)
  let r := ENNReal.ofReal ((2/b)^d * Real.exp (D+d))*p
  have hgeo : μ A ≤ r*(1-r)⁻¹ := by
    apply le_trans (measure_mono ?_) (markedTours_geometric μ E L hm hi p hp T hb hb1 hT)
    intro ω hω
    obtain ⟨k,v,hj,hm',hcost⟩ := hw ω hω
    refine Set.mem_iUnion.mpr ⟨k, markedTourEvent_mem v ?_ hj (fun i => (hm' i).1) (fun i => (hm' i).2)⟩
    apply Nat.le_floor
    apply (le_div_iff₀ hb).mpr
    simpa using hcost
  have h1 : μ A ≤ 1 := by simpa using (measure_mono (μ := μ) (Set.subset_univ A))
  exact geometric_probability_cap h1 hgeo

end
end RFHeisenberg.Chaining
