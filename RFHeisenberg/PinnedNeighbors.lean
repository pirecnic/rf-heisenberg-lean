import RFHeisenberg.PinnedGreen
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Physical neighbors and the killed-walk representation

Edges of the pinned gradient include a forward edge at every site, and a
lower pin at the bottom of each coordinate column. Their transpose contributes
the incoming interior edge or this lower pin.
-/

namespace RFHeisenberg
noncomputable section
open Matrix
open scoped Matrix BigOperators NNReal
variable {d N : ℕ}

def prevSite (x : Site d N) (i : Fin d) : Option (Site d N) :=
  if h : 0 < (x i).val then
    some (Function.update x i ⟨(x i).val-1, by have := (x i).isLt; omega⟩)
  else none

theorem nextSite_inverse {x y : Site d N} (i : Fin d) :
    nextSite y i = some x ↔ prevSite x i = some y := by
  constructor
  · intro h
    unfold nextSite at h
    split at h
    next hg =>
      cases h
      simp only [prevSite, Function.update_self, Nat.zero_lt_succ, ↓reduceDIte,
        Option.some.injEq]
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Function.update_of_ne hj]
    next => contradiction
  · intro h
    unfold prevSite at h
    split at h
    next hg =>
      cases h
      have hn : (x i).val-1+1 < N := by have := (x i).isLt; omega
      simp only [nextSite, Function.update_self, hn, ↓reduceDIte, Option.some.injEq]
      funext j
      by_cases hj : j = i
      · subst j; apply Fin.ext; simp; omega
      · simp [Function.update_of_ne hj]
    next => contradiction

private theorem incoming_gradient (f : Site d N → ℝ) (x : Site d N) (i : Fin d) :
    (∑ y : Site d N, (if nextSite y i = some x then (1:ℝ) else 0) *
      (f y - (nextSite y i).elim 0 f)) =
    (prevSite x i).elim 0 (fun y => f y - f x) := by
  classical
  simp_rw [ite_mul, one_mul, zero_mul, nextSite_inverse]
  cases hp : prevSite x i with
  | none => simp
  | some y =>
    have hn := (nextSite_inverse (x := x) (y := y) i).mpr hp
    simp [hn]

private def slotMass (x : Site d N) (q : Option (Site d N)) : ℝ :=
  if q = some x then 1 else 0

private lemma elim_mass (x : Site d N) (q : Option (Site d N)) :
    q.elim 0 (fun y => if y = x then (1:ℝ) else 0) = slotMass x q := by
  cases q <;> simp [slotMass]

private theorem gram_direction (f : Site d N → ℝ) (x : Site d N) (i : Fin d) :
    (∑ y : Site d N, ∑ b : Bool, pinnedIncidence d N (y,i,b) x * pinnedGradient f (y,i,b)) =
      (2*f x - (nextSite x i).elim 0 f - (prevSite x i).elim 0 f) := by
  classical
  have pos (y : Site d N) : pinnedIncidence d N (y,i,true) x =
      (if y=x then (1:ℝ) else 0) - slotMass x (nextSite y i) := by
    change ((if y=x then (1:ℝ) else 0) - (nextSite y i).elim 0
      (fun z => if z=x then (1:ℝ) else 0)) = _
    rw [elim_mass]
  have neg (y : Site d N) : pinnedIncidence d N (y,i,false) x =
      (if y=x then (1:ℝ) else 0) * (if (y i).val=0 then 1 else 0) := by
    change (if (y i).val=0 then (if y=x then (1:ℝ) else 0) else 0) = _
    by_cases h : (y i).val = 0 <;> simp [h]
  simp only [Fintype.sum_bool, pos, neg, pinnedGradient, Bool.false_eq_true, ↓reduceIte,
    sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, slotMass, incoming_gradient]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hx : (x i).val = 0
  · simp [prevSite, hx]; ring
  · have hp : 0 < (x i).val := Nat.pos_of_ne_zero hx
    simp [prevSite, hx, hp]; ring

/-- Action of the actual Dirichlet Gram matrix, including side length one. -/
theorem pinnedLaplacian_mulVec_neighbors (f : Site d N → ℝ) (x : Site d N) :
    (pinnedLaplacian d N *ᵥ f) x = (2*(d:ℝ))*f x -
      ∑ i : Fin d, ((nextSite x i).elim 0 f + (prevSite x i).elim 0 f) := by
  classical
  unfold pinnedLaplacian
  rw [← Matrix.mulVec_mulVec, pinnedIncidence_mulVec]
  change (∑ e : PinnedEdgeSlot d N, pinnedIncidence d N e x * pinnedGradient f e) = _
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [gram_direction, sub_sub, Finset.sum_sub_distrib]
  simp
  ring

def pinnedAdjacency (d N : ℕ) : Matrix (Site d N) (Site d N) ℝ :=
  fun x y => ∑ i : Fin d, (slotMass y (nextSite x i) + slotMass y (prevSite x i))

private theorem slotMass_action (q : Option (Site d N)) (f : Site d N → ℝ) :
    (∑ y : Site d N, slotMass y q * f y) = q.elim 0 f := by
  cases q <;> simp [slotMass,ite_mul]

theorem pinnedAdjacency_mulVec (f : Site d N → ℝ) (x : Site d N) :
    (pinnedAdjacency d N *ᵥ f) x =
      ∑ i : Fin d, ((nextSite x i).elim 0 f + (prevSite x i).elim 0 f) := by
  change (∑ y, (∑ i, _) * f y) = _
  simp_rw [Finset.sum_mul, add_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, slotMass_action]

theorem pinnedLaplacian_matrix_eq :
    pinnedLaplacian d N = (2*(d:ℝ)) • (1 : Matrix (Site d N) _ ℝ) - pinnedAdjacency d N := by
  classical
  ext x y
  have h := pinnedLaplacian_mulVec_neighbors (Pi.single y 1) x
  rw [← pinnedAdjacency_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h

/-! ## Massive Green inverse as an absolutely convergent walk series -/

open scoped Matrix.Norms.Operator

def pinnedTransition (d N : ℕ) (b : ℝ) : Matrix (Site d N) (Site d N) ℝ :=
  b⁻¹ • pinnedAdjacency d N

def pinnedMassive (d N : ℕ) (b : ℝ) : Matrix (Site d N) (Site d N) ℝ :=
  b • 1 - pinnedAdjacency d N

theorem pinnedMassive_eq (b : ℝ) :
    pinnedMassive d N b = pinnedLaplacian d N + (b-2*(d:ℝ)) • 1 := by
  rw [pinnedLaplacian_matrix_eq, sub_smul]
  unfold pinnedMassive
  abel

theorem pinnedAdjacency_nonneg (x y : Site d N) : 0 ≤ pinnedAdjacency d N x y := by
  unfold pinnedAdjacency slotMass
  positivity

theorem pinnedAdjacency_row_sum (x : Site d N) : ∑ y, pinnedAdjacency d N x y ≤ 2*(d:ℝ) := by
  have he := pinnedAdjacency_mulVec (fun _ => (1:ℝ)) x
  simp only [Matrix.mulVec, dotProduct, mul_one] at he
  rw [he]
  calc
    _ ≤ ∑ _i : Fin d, (1+1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      cases nextSite x i <;> cases prevSite x i <;> norm_num
    _ = _ := by simp; ring

theorem pinnedAdjacency_norm_le : ‖pinnedAdjacency d N‖ ≤ 2*(d:ℝ) := by
  let c : ℝ≥0 := ⟨2*(d:ℝ),by positivity⟩
  change ‖pinnedAdjacency d N‖₊ ≤ c
  rw [Matrix.linfty_opNNNorm_def]
  apply Finset.sup_le
  intro x _
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (pinnedAdjacency_nonneg _ _),
    c] using pinnedAdjacency_row_sum (N := N) x

theorem pinnedTransition_norm_lt_one {b : ℝ} (hb : 2*(d:ℝ) < b) :
    ‖pinnedTransition d N b‖ < 1 := by
  have hp : 0 < b := (show 0 ≤ 2*(d:ℝ) by positivity).trans_lt hb
  rw [pinnedTransition, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  calc
    _ ≤ b⁻¹*(2*(d:ℝ)) := mul_le_mul_of_nonneg_left pinnedAdjacency_norm_le (by positivity)
    _ = 2*(d:ℝ)/b := by ring
    _ < 1 := (div_lt_one hp).mpr hb

theorem pinnedTransition_summable {b : ℝ} (hb : 2*(d:ℝ)<b) :
    Summable (fun n : ℕ => (pinnedTransition d N b)^n) :=
  summable_geometric_of_norm_lt_one (pinnedTransition_norm_lt_one hb)

theorem pinnedNeumann_mul_massive {b : ℝ} (hb : 2*(d:ℝ)<b) :
    (b⁻¹ • ∑' n : ℕ, (pinnedTransition d N b)^n) * pinnedMassive d N b = 1 := by
  have hp : 0 < b := (show 0 ≤ 2*(d:ℝ) by positivity).trans_lt hb
  have hM : pinnedMassive d N b = b • (1 - pinnedTransition d N b) := by
    rw [smul_sub, pinnedTransition, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    rfl
  rw [hM, smul_mul_assoc, mul_smul_comm, ← MulAction.mul_smul, inv_mul_cancel₀ hp.ne', one_smul,
    geom_series_mul_neg _ (pinnedTransition_norm_lt_one hb)]

/-- With b=2d+μ², the true physical inverse equals the given absolutely
convergent Neumann series, with no exterior sites admitted. -/
theorem pinnedMassive_inv_neumann {b : ℝ} (hb : 2*(d:ℝ)<b) :
    (pinnedMassive d N b)⁻¹ = b⁻¹ • ∑' n : ℕ, (pinnedTransition d N b)^n :=
  Matrix.inv_eq_left_inv (pinnedNeumann_mul_massive hb)

theorem pinnedTransition_pow_nonneg {b : ℝ} (hb : 0 ≤ b) (n : ℕ) (x y : Site d N) :
    0 ≤ (pinnedTransition d N b ^ n) x y := by
  induction n generalizing x y with
  | zero => simp [Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ =>
      mul_nonneg (ih x z) (mul_nonneg (inv_nonneg.mpr hb) (pinnedAdjacency_nonneg z y))

theorem pinnedTransition_entry_hasSum {b : ℝ} (hb : 2*(d:ℝ)<b) (x y : Site d N) :
    HasSum (fun n : ℕ => (pinnedTransition d N b ^ n) x y)
      ((∑' n : ℕ, pinnedTransition d N b ^ n) x y) :=
  Pi.hasSum.mp (Pi.hasSum.mp (pinnedTransition_summable hb).hasSum x) y

theorem pinnedMassive_inv_entry {b : ℝ} (hb : 2*(d:ℝ)<b) (x y : Site d N) :
    (pinnedMassive d N b)⁻¹ x y = b⁻¹ * ∑' n : ℕ, (pinnedTransition d N b ^ n) x y := by
  rw [pinnedMassive_inv_neumann hb, (pinnedTransition_entry_hasSum hb x y).tsum_eq]
  rfl

theorem pinnedMassive_inv_nonneg {b : ℝ} (hb : 2*(d:ℝ)<b) (x y : Site d N) :
    0 ≤ (pinnedMassive d N b)⁻¹ x y := by
  have hp : 0 < b := (show 0 ≤ 2*(d:ℝ) by positivity).trans_lt hb
  rw [pinnedMassive_inv_entry hb]
  exact mul_nonneg (inv_nonneg.mpr hp.le) (tsum_nonneg (fun n => pinnedTransition_pow_nonneg hp.le n x y))

/-- The inverse has row mass at most the reciprocal mass parameter.
Unlike a bound on one entry this remains uniform after summing the whole row. -/
theorem pinnedMassive_inv_row_bound {b : ℝ} (hb : 2*(d:ℝ)<b) (x : Site d N) :
    (b-2*(d:ℝ)) * (∑ y, (pinnedMassive d N b)⁻¹ x y) ≤ 1 := by
  let A := pinnedMassive d N b
  let u : Site d N → ℝ := fun _ => 1
  have hM : A⁻¹ * A = 1 := by
    change (pinnedMassive d N b)⁻¹ * pinnedMassive d N b = 1
    rw [pinnedMassive_inv_neumann hb]
    exact pinnedNeumann_mul_massive hb
  have h₁ (y : Site d N) : b-2*(d:ℝ) ≤ (A *ᵥ u) y := by
    change _ ≤ ((b • (1 : Matrix (Site d N) _ ℝ) - pinnedAdjacency d N) *ᵥ u) y
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    change b-2*(d:ℝ) ≤ b*1 - ∑ z, pinnedAdjacency d N y z * 1
    simp only [mul_one]
    exact sub_le_sub_left (pinnedAdjacency_row_sum y) _
  calc
    _ = ∑ y, A⁻¹ x y * (b-2*(d:ℝ)) := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ ∑ y, A⁻¹ x y * (A *ᵥ u) y :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h₁ y) (pinnedMassive_inv_nonneg hb x y)
    _ = (A⁻¹ *ᵥ (A *ᵥ u)) x := rfl
    _ = 1 := by rw [Matrix.mulVec_mulVec,hM,Matrix.one_mulVec]

end
end RFHeisenberg
