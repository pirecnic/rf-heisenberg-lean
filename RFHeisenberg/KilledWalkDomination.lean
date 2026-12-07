import RFHeisenberg.PinnedNeighbors
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Exit killing and the unrestricted random-walk series in (QS.2)

The unrestricted walk chooses one of the 2d signed axes at each step.
The physical walk in the Dirichlet box uses the same choice, but dies on
crossing a pinned edge. Every surviving word has the same unrestricted endpoint.
-/

namespace RFHeisenberg.KilledWalk
noncomputable section
open Matrix
open scoped Matrix BigOperators ENNReal
variable {d N : ℕ}

abbrev Grid (d : ℕ) := Fin d → ℤ
abbrev Direction (d : ℕ) := Fin d × Bool

/-- Words are ordered from their first step to their last. -/
def Word (d : ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => Direction d × Word d n

instance wordFintype (d n : ℕ) : Fintype (Word d n) :=
  match n with
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    letI := wordFintype d n
    inferInstanceAs (Fintype (Direction d × Word d n))

def gridSite (x : Site d N) : Grid d := fun i => (x i).val

private theorem gridSite_injective : Function.Injective (gridSite (d := d) (N := N)) := by
  intro x y h
  funext i
  apply Fin.ext
  have h' := congrFun h i
  change ((x i).val:ℤ) = ((y i).val:ℤ) at h'
  exact_mod_cast h'

def step (a : Grid d) (s : Direction d) : Grid d :=
  Function.update a s.1 (a s.1 + if s.2 then 1 else -1)

def endpoint : (n : ℕ) → Word d n → Grid d → Grid d
  | 0, _, a => a
  | n+1, w, a => endpoint n w.2 (step a w.1)

def freeCount (n : ℕ) (a c : Grid d) : ℕ :=
  (Finset.univ.filter (fun w : Word d n => endpoint n w a = c)).card

theorem freeCount_zero (a c : Grid d) : freeCount 0 a c = if a=c then 1 else 0 := by
  classical
  by_cases h : a=c <;> simp [freeCount, endpoint, h, wordFintype, Word]

theorem freeCount_succ (n : ℕ) (a c : Grid d) :
    freeCount (n+1) a c = ∑ i : Fin d, (freeCount n (step a (i,true)) c +
      freeCount n (step a (i,false)) c) := by
  classical
  unfold freeCount
  simp_rw [Finset.card_filter]
  change (∑ w : Direction d × Word d n, (if endpoint n w.2 (step a w.1) = c then 1 else 0)) = _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Nat.add_comm]

theorem word_card (d n : ℕ) : Fintype.card (Word d n) = (2*d)^n := by
  induction n with
  | zero => simp [Word, wordFintype]
  | succ n ih =>
    change Fintype.card (Direction d × Word d n) = _
    simp only [Direction, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ih, pow_succ]
    ring

def freeProbability (n : ℕ) (a c : Grid d) : ℝ := (freeCount n a c : ℝ)/(2*(d:ℝ))^n

theorem freeProbability_nonneg (n : ℕ) (a c : Grid d) : 0 ≤ freeProbability n a c := by
  unfold freeProbability
  positivity

theorem freeProbability_le_one (hd : 0 < d) (n : ℕ) (a c : Grid d) : freeProbability n a c ≤ 1 := by
  unfold freeProbability
  apply (div_le_one (by positivity)).mpr
  have h := (Finset.card_filter_le Finset.univ (fun w : Word d n => endpoint n w a = c))
  rw [Finset.card_univ, word_card] at h
  exact_mod_cast h

private theorem live_next {x y : Site d N} (i : Fin d) (h : nextSite x i = some y) :
    gridSite y = step (gridSite x) (i,true) := by
  unfold nextSite at h
  split at h
  next =>
    cases h
    funext j
    by_cases hj : j=i
    · subst j; simp [step,gridSite]
    · simp [step,gridSite,Function.update_of_ne hj]
  next => contradiction

private theorem live_prev {x y : Site d N} (i : Fin d) (h : prevSite x i = some y) :
    gridSite y = step (gridSite x) (i,false) := by
  unfold prevSite at h
  split at h
  next hp =>
    cases h
    funext j
    by_cases hj : j=i
    · subst j; simp [step,gridSite]; omega
    · simp [step,gridSite,Function.update_of_ne hj]
  next => contradiction

/-- Number of surviving n-step paths in this actual Gram matrix is bounded
by the number of all signed-axis words attaining the same endpoint. -/
theorem adjacency_pow_le_freeCount (n : ℕ) (x y : Site d N) :
    (pinnedAdjacency d N ^ n) x y ≤ freeCount n (gridSite x) (gridSite y) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_apply, freeCount_zero]
    by_cases h : x=y
    · simp [h]
    · have hg : gridSite x ≠ gridSite y := fun e => h (gridSite_injective e)
      simp [h, hg]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, freeCount_succ]
    change (pinnedAdjacency d N *ᵥ fun z => (pinnedAdjacency d N ^ n) z y) x ≤ _
    rw [pinnedAdjacency_mulVec]
    push_cast
    apply Finset.sum_le_sum
    intro i _
    apply add_le_add
    · cases he : nextSite x i with
      | none => simp
      | some z => simpa [← live_next i he] using ih z
    · cases he : prevSite x i with
      | none => simp
      | some z => simpa [← live_prev i he] using ih z

theorem pinnedTransition_pow_eq (b : ℝ) (n : ℕ) (x y : Site d N) :
    (pinnedTransition d N b ^ n) x y = (pinnedAdjacency d N ^ n) x y / b^n := by
  rw [pinnedTransition, smul_pow]
  simp [div_eq_mul_inv, mul_comm]

/-- Domination by the actual simple-walk probability at every time, before summation. -/
theorem killed_probability_le (hd : 0 < d) (n : ℕ) (x y : Site d N) :
    (pinnedTransition d N (2*(d:ℝ)) ^ n) x y ≤ freeProbability n (gridSite x) (gridSite y) := by
  rw [pinnedTransition_pow_eq]
  exact div_le_div_of_nonneg_right (adjacency_pow_le_freeCount n x y) (by positivity)

theorem massive_step_le {b : ℝ} (hd : 0 < d) (hb : 2*(d:ℝ) ≤ b) (n : ℕ) (x y : Site d N) :
    (pinnedTransition d N b ^ n) x y ≤
      (2*(d:ℝ)/b)^n * freeProbability n (gridSite x) (gridSite y) := by
  have hp : 0 < 2*(d:ℝ) := by positivity
  have hb' := hp.trans_le hb
  rw [pinnedTransition_pow_eq, freeProbability, div_pow]
  calc
    _ ≤ (freeCount n (gridSite x) (gridSite y) : ℝ)/b^n :=
      div_le_div_of_nonneg_right (adjacency_pow_le_freeCount n x y) (by positivity)
    _ = _ := by field_simp

/-- Multiplying by the number of possible equally probable words recovers
the adjacency path count of the physical killed walk. -/
theorem scaled_killed_le_wordCount (hd : 0 < d) (n : ℕ) (x y : Site d N) :
    (2*(d:ℝ))^n * (pinnedTransition d N (2*(d:ℝ)) ^ n) x y ≤
      freeCount n (gridSite x) (gridSite y) := by
  rw [pinnedTransition_pow_eq, mul_comm, div_mul_cancel₀ _ (by positivity)]
  exact adjacency_pow_le_freeCount n x y

/-- The softened walk on the full lattice has a summable dominating series at
positive mass. This statement does not require a transience estimate. -/
theorem massive_free_summable {b : ℝ} (hd : 0 < d) (hb : 2*(d:ℝ)<b) (a c : Grid d) :
    Summable (fun n : ℕ => (2*(d:ℝ)/b)^n * freeProbability n a c) := by
  have hp : 0 < 2*(d:ℝ) := by positivity
  have hb' := hp.trans hb
  have hgeo := summable_geometric_of_lt_one (by positivity : 0 ≤ 2*(d:ℝ)/b)
    ((div_lt_one hb').mpr hb)
  apply hgeo.of_nonneg_of_le
  · exact fun n => mul_nonneg (by positivity) (freeProbability_nonneg n _ _)
  · intro n
    exact mul_le_of_le_one_right (by positivity) (freeProbability_le_one hd n a c)

theorem massive_green_le_free_series {b : ℝ} (hd : 0 < d) (hb : 2*(d:ℝ)<b) (x y : Site d N) :
    b*(pinnedMassive d N b)⁻¹ x y ≤
      ∑' n : ℕ, (2*(d:ℝ)/b)^n * freeProbability n (gridSite x) (gridSite y) := by
  have hp : 0 < b := (show 0 ≤ 2*(d:ℝ) by positivity).trans_lt hb
  rw [pinnedMassive_inv_entry hb, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  exact (pinnedTransition_entry_hasSum hb x y).summable.tsum_le_tsum
    (fun n => massive_step_le hd hb.le n x y) (massive_free_summable hd hb _ _)

/-- The sum of the unrestricted walk probabilities is allowed to be infinite.
This is the mass-independent comparison before applying (QS.1). -/
def fullGreen (a c : Grid d) : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (freeProbability n a c)

theorem step_add (a h : Grid d) (s : Direction d) : step (a+h) s = step a s + h := by
  funext j
  by_cases hj : j=s.1
  · subst j; simp [step]; ring
  · simp [step,Function.update_of_ne hj]

theorem endpoint_add (n : ℕ) (w : Word d n) (a h : Grid d) :
    endpoint n w (a+h) = endpoint n w a + h := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change endpoint n w.2 (step (a+h) w.1) = _
    rw [step_add,ih]
    rfl

theorem freeCount_add (n : ℕ) (a c h : Grid d) :
    freeCount n (a+h) (c+h) = freeCount n a c := by simp only [freeCount, endpoint_add, add_left_inj]

theorem fullGreen_displacement (a c : Grid d) : fullGreen a c = fullGreen 0 (c-a) := by
  have h : fullGreen (a + (-a)) (c + (-a)) = fullGreen a c := by
    simp only [fullGreen,freeProbability,freeCount_add]
  simpa only [add_neg_cancel,sub_eq_add_neg] using h.symm

theorem massive_green_le_fullGreen {b : ℝ} (hd : 0 < d) (hb : 2*(d:ℝ)<b) (x y : Site d N) :
    ENNReal.ofReal (b*(pinnedMassive d N b)⁻¹ x y) ≤ fullGreen (gridSite x) (gridSite y) := by
  have hp : 0 < b := (show 0 ≤ 2*(d:ℝ) by positivity).trans_lt hb
  apply (ENNReal.ofReal_le_ofReal (massive_green_le_free_series hd hb x y)).trans
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity) (freeProbability_nonneg n _ _))
    (massive_free_summable hd hb _ _)]
  apply ENNReal.tsum_le_tsum
  intro n
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_of_le_one_left (freeProbability_nonneg n _ _)
    (pow_le_one₀ (by positivity) ((div_le_one hp).mpr hb.le))

open Filter Set Topology

/-- Positive definiteness of the physical pinned Gram matrix makes the
resolvent continuous even at zero added mass. -/
theorem pinnedResolvent_continuousAt_zeroMass (hd : 0 < d) (x y : Site d N) :
    ContinuousAt (fun b : ℝ => ENNReal.ofReal (b*(pinnedMassive d N b)⁻¹ x y)) (2*(d:ℝ)) := by
  let b₀ := 2*(d:ℝ)
  have hM : Continuous (fun b : ℝ => pinnedMassive d N b) := by
    unfold pinnedMassive
    fun_prop
  have he : pinnedMassive d N b₀ = pinnedLaplacian d N := by simp [pinnedMassive_eq,b₀]
  have hdet : (pinnedMassive d N b₀).det ≠ 0 := by rw [he]; exact (pinnedLaplacian_posDef hd).det_pos.ne'
  have hI := continuousAt_matrix_inv (pinnedMassive d N b₀)
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
  have hm := hI.comp (hM.continuousAt (x := b₀))
  have heval : Continuous (fun M : Matrix (Site d N) (Site d N) ℝ => M x y) :=
    continuous_id.matrix_elem x y
  exact ENNReal.continuous_ofReal.continuousAt.comp
    (continuousAt_id.mul (heval.continuousAt.comp hm))

theorem pinnedGreen_le_fullGreen (hd : 0 < d) (x y : Site d N) :
    ENNReal.ofReal ((2*(d:ℝ))*pinnedGreen d N x y) ≤ fullGreen (gridSite x) (gridSite y) := by
  let b₀ := 2*(d:ℝ)
  have he : pinnedMassive d N b₀ = pinnedLaplacian d N := by simp [pinnedMassive_eq,b₀]
  change ENNReal.ofReal (b₀*(pinnedLaplacian d N)⁻¹ x y) ≤ _
  rw [← he]
  apply le_of_tendsto ((pinnedResolvent_continuousAt_zeroMass hd x y).continuousWithinAt
    (s := Ioi b₀)).tendsto
  filter_upwards [self_mem_nhdsWithin (a := b₀) (s := Ioi b₀)] with b hb
  exact massive_green_le_fullGreen hd hb x y

/-- All nonnegative masses are covered, including the endpoint where the
one-step operator norm bound alone is not strict. -/
theorem physical_green_le_fullGreen (hd : 0 < d) {b : ℝ} (hb : 2*(d:ℝ) ≤ b) (x y : Site d N) :
    ENNReal.ofReal (b*(pinnedMassive d N b)⁻¹ x y) ≤ fullGreen (gridSite x) (gridSite y) := by
  obtain h | rfl := lt_or_eq_of_le hb
  · exact massive_green_le_fullGreen hd h x y
  · simpa only [pinnedMassive_eq,sub_self,zero_smul,add_zero,pinnedGreen] using
      pinnedGreen_le_fullGreen hd x y

/-- Real form for use with the transient full-lattice bounds in (QS.1).
The positivity of each probability permits conversion of the infinite sum. -/
theorem physical_green_le_transient_envelope (hd : 0 < d) {b : ℝ} (hb : 2*(d:ℝ) ≤ b)
    (x y : Site d N)
    (hs : Summable (fun n : ℕ => freeProbability n 0 (gridSite y-gridSite x))) :
    b*(pinnedMassive d N b)⁻¹ x y ≤ ∑' n : ℕ, freeProbability n 0 (gridSite y-gridSite x) := by
  have h := physical_green_le_fullGreen hd hb x y
  rw [fullGreen_displacement,fullGreen,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n => freeProbability_nonneg n _ _) hs] at h
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (fun n => freeProbability_nonneg n _ _))).mp h

end
end RFHeisenberg.KilledWalk
