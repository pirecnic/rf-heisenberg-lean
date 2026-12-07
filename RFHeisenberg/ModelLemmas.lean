import RFHeisenberg.Model
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The finite-box ground-state observable

The graph of global minimizers is closed. A closed projection from the product
with the compact configuration space then shows that the maximum observable
has closed superlevel sets, without selecting a ground state measurably.
-/

noncomputable section
open scoped BigOperators
open Set MeasureTheory

namespace RFHeisenberg

local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

variable {d N : ℕ}

@[fun_prop] theorem continuous_pinnedValue (x : Option (Site d N)) :
    Continuous (fun U : Config d N => pinnedValue U x) := by
  cases x with
  | none => exact continuous_const
  | some z => exact continuous_apply z

theorem continuous_chordSquared {α : Type*} [TopologicalSpace α]
    {a b : α → Real.Angle} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => chordSquared (a x) (b x)) := by
  unfold chordSquared
  exact (((Real.Angle.continuous_cos.comp ha).sub (Real.Angle.continuous_cos.comp hb)).pow 2).add
    (((Real.Angle.continuous_sin.comp ha).sub (Real.Angle.continuous_sin.comp hb)).pow 2)

theorem continuous_cleanEnergy (J : ℝ) : Continuous (cleanEnergy (d := d) (N := N) J) := by
  unfold cleanEnergy
  apply continuous_const.mul
  apply continuous_finset_sum
  intro x _
  apply continuous_finset_sum
  intro i _
  apply Continuous.add
  · exact continuous_chordSquared (continuous_apply x) (continuous_pinnedValue _)
  · by_cases h : (x i).val = 0
    · simp only [if_pos h]
      exact continuous_chordSquared (continuous_apply x) continuous_const
    · simp only [if_neg h]
      exact continuous_const

theorem continuous_fieldPairing :
    Continuous (fun z : Field d N × Config d N => fieldPairing z.1 z.2) := by
  unfold fieldPairing
  apply continuous_finset_sum
  intro x _
  have g (i : Fin 2) : Continuous (fun z : Field d N × Config d N => z.1 x i) :=
    (continuous_apply i).comp ((continuous_apply x).comp continuous_fst)
  have u : Continuous (fun z : Field d N × Config d N => z.2 x) :=
    (continuous_apply x).comp continuous_snd
  exact ((g 0).mul (Real.Angle.continuous_cos.comp u)).add
    ((g 1).mul (Real.Angle.continuous_sin.comp u))

theorem continuous_hamiltonian (J : ℝ) :
    Continuous (fun z : Field d N × Config d N => hamiltonian J z.1 z.2) :=
  ((continuous_cleanEnergy J).comp continuous_snd).sub continuous_fieldPairing

theorem continuous_meanSquaredAngle : Continuous (meanSquaredAngle (d := d) (N := N)) := by
  unfold meanSquaredAngle
  fun_prop

theorem exists_groundState (J : ℝ) (g : Field d N) : ∃ U, IsGroundState J g U := by
  have h : Continuous (fun U : Config d N => hamiltonian J g U) := by
    simpa only [Function.comp_apply] using
      (continuous_hamiltonian J).comp
        (continuous_const.prodMk continuous_id : Continuous (fun U : Config d N => (g, U)))
  obtain ⟨U, _, hU⟩ := isCompact_univ.exists_isMinOn univ_nonempty h.continuousOn
  exact ⟨U, isMinOn_univ_iff.mp hU⟩

private theorem continuous_competitorEnergy (J : ℝ) (W : Config d N) :
    Continuous (fun z : Field d N × Config d N => hamiltonian J z.1 W) := by
  let f : Field d N × Config d N → Field d N × Config d N := fun z => (z.1, W)
  have hf : Continuous f := continuous_fst.prodMk continuous_const
  exact (continuous_hamiltonian (d := d) (N := N) J).comp (f := f) hf

private theorem isClosed_competitor (J : ℝ) (W : Config d N) :
    IsClosed {z : Field d N × Config d N | hamiltonian J z.1 z.2 ≤ hamiltonian J z.1 W} :=
  isClosed_le (f := fun z : Field d N × Config d N => hamiltonian J z.1 z.2)
    (g := fun z : Field d N × Config d N => hamiltonian J z.1 W)
    (continuous_hamiltonian J) (continuous_competitorEnergy J W)

theorem isClosed_groundGraph (J : ℝ) :
    IsClosed {z : Field d N × Config d N | IsGroundState J z.1 z.2} := by
  have hset : {z : Field d N × Config d N | IsGroundState J z.1 z.2} =
      ⋂ W : Config d N, {z : Field d N × Config d N | hamiltonian J z.1 z.2 ≤ hamiltonian J z.1 W} := by
    ext z
    simp only [mem_setOf_eq, mem_iInter, IsGroundState]
  rw [hset]
  exact isClosed_iInter (isClosed_competitor J)

theorem isCompact_groundStates (J : ℝ) (g : Field d N) :
    IsCompact {U : Config d N | IsGroundState J g U} :=
  ((isClosed_groundGraph J).preimage
    (continuous_const.prodMk continuous_id : Continuous (fun U : Config d N => (g, U)))).isCompact

/-- The chosen maximizer exists and dominates every other minimizer. -/
theorem exists_worstGroundState (J : ℝ) (g : Field d N) :
    ∃ U : Config d N, IsGroundState J g U ∧ meanSquaredAngle U = groundMax J g ∧
      ∀ W : Config d N, IsGroundState J g W → meanSquaredAngle W ≤ meanSquaredAngle U := by
  obtain ⟨U, hU, hmax⟩ := (isCompact_groundStates J g).exists_isMaxOn
    (exists_groundState J g) continuous_meanSquaredAngle.continuousOn
  have hdom : ∀ W, IsGroundState J g W → meanSquaredAngle W ≤ meanSquaredAngle U :=
    fun W hW => isMaxOn_iff.mp hmax W hW
  have hgreat : IsGreatest (meanSquaredAngle '' {W | IsGroundState J g W}) (meanSquaredAngle U) :=
    ⟨⟨U, hU, rfl⟩, by rintro _ ⟨W, hW, rfl⟩; exact hdom W hW⟩
  exact ⟨U, hU, hgreat.csSup_eq.symm, hdom⟩

theorem isClosed_groundMax_superlevel (J a : ℝ) :
    IsClosed {g : Field d N | a ≤ groundMax J g} := by
  let S : Set (Field d N × Config d N) :=
    {z | IsGroundState J z.1 z.2} ∩ {z | a ≤ meanSquaredAngle z.2}
  have hS : IsClosed S := (isClosed_groundGraph J).inter
    (isClosed_le continuous_const (continuous_meanSquaredAngle.comp continuous_snd))
  have hset : Prod.fst '' S = {g : Field d N | a ≤ groundMax J g} := by
    ext g
    change (∃ z : Field d N × Config d N, z ∈ S ∧ z.1 = g) ↔
      a ≤ groundMax J g
    constructor
    · rintro ⟨⟨g', U⟩, hz, hzg⟩
      change g' = g at hzg
      subst g'
      change IsGroundState J g U ∧ a ≤ meanSquaredAngle U at hz
      obtain ⟨hU, ha⟩ := hz
      obtain ⟨W, hW, hmax, hdom⟩ := exists_worstGroundState J g
      exact ha.trans ((hdom U hU).trans hmax.le)
    · intro ha
      obtain ⟨U, hU, hmax, _⟩ := exists_worstGroundState J g
      have hle : a ≤ meanSquaredAngle U := hmax ▸ ha
      exact ⟨(g, U), ⟨hU, hle⟩, rfl⟩
  rw [← hset]
  exact isClosedMap_fst_of_compactSpace S hS

theorem measurable_groundMax (J : ℝ) : Measurable (groundMax (d := d) (N := N) J) :=
  measurable_of_Ici (fun a => (isClosed_groundMax_superlevel J a).measurableSet)

/-- The quotient metric returns the exact shortest arc, by rounding the
number of complete turns. -/
theorem dist_angle_coe (a b : ℝ) :
    dist (a : Real.Angle) (b : Real.Angle) =
      |a - b - (round ((2 * Real.pi)⁻¹ * (a - b)) : ℝ) * (2 * Real.pi)| := by
  rw [dist_eq_norm, ← Real.Angle.coe_sub]
  exact AddCircle.norm_eq (2 * Real.pi)

theorem dist_angle_zero_le_pi (a : Real.Angle) : dist a 0 ≤ Real.pi := by
  rw [dist_zero_right]
  have h := AddCircle.norm_le_half_period (2 * Real.pi) (x := a) Real.two_pi_pos.ne'
  rw [abs_of_pos Real.two_pi_pos] at h
  linarith

theorem meanSquaredAngle_nonneg (U : Config d N) : 0 ≤ meanSquaredAngle U := by
  unfold meanSquaredAngle
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)

theorem meanSquaredAngle_le_pi_sq (U : Config d N) : meanSquaredAngle U ≤ Real.pi ^ 2 := by
  have hsum : (∑ x : Site d N, dist (U x) 0 ^ 2) ≤ ∑ _x : Site d N, Real.pi ^ 2 := by
    apply Finset.sum_le_sum
    intro x _
    exact pow_le_pow_left₀ dist_nonneg (dist_angle_zero_le_pi (U x)) 2
  have hcard : Fintype.card (Site d N) = N ^ d := by simp [Site]
  have hbound : (∑ x : Site d N, dist (U x) 0 ^ 2) ≤ (N : ℝ) ^ d * Real.pi ^ 2 := by
    simpa [hcard, nsmul_eq_mul] using hsum
  unfold meanSquaredAngle
  by_cases hvol : (N : ℝ) ^ d = 0
  · simp [hvol, sq_nonneg]
  · have hpos : 0 < (N : ℝ) ^ d := lt_of_le_of_ne (by positivity) (Ne.symm hvol)
    exact (div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using hbound)

theorem groundMax_mem_Icc (J : ℝ) (g : Field d N) : groundMax J g ∈ Set.Icc 0 (Real.pi ^ 2) := by
  obtain ⟨U, _, heq, _⟩ := exists_worstGroundState J g
  rw [← heq]
  exact ⟨meanSquaredAngle_nonneg U, meanSquaredAngle_le_pi_sq U⟩

theorem integrable_groundMax (J : ℝ) (μ : Measure (Field d N)) [IsFiniteMeasure μ] :
    Integrable (groundMax (d := d) (N := N) J) μ := by
  apply Integrable.of_bound (measurable_groundMax J).aestronglyMeasurable (Real.pi ^ 2)
  exact Filter.Eventually.of_forall fun g => by
    rw [Real.norm_eq_abs, abs_of_nonneg (groundMax_mem_Icc J g).1]
    exact (groundMax_mem_Icc J g).2

end RFHeisenberg

