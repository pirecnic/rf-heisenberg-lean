import RFHeisenberg.KilledWalkDomination
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Symmetry, concatenation, and the exact second moment of the walk Green kernel

The kernels are the endpoint counts of the actual signed-axis words.
All identities below are valid before a transience bound is available.
-/

namespace RFHeisenberg.KilledWalk
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ}

private theorem step_neg (a : Grid d) (i : Fin d) (s : Bool) :
    step (-a) (i,!s) = -step a (i,s) := by
  funext j
  by_cases hj : j=i
  · subst j; cases s <;> simp [step] <;> omega
  · simp [step,Function.update_of_ne hj]

/-- Reflection bijects paths joining a,c with paths joining -a,-c. -/
theorem freeCount_neg (n : ℕ) (a c : Grid d) :
    freeCount n (-a) (-c) = freeCount n a c := by
  induction n generalizing a c with
  | zero => simp only [freeCount_zero, neg_inj]
  | succ n ih =>
    rw [freeCount_succ,freeCount_succ]
    apply Finset.sum_congr rfl
    intro i _
    have hp := step_neg a i true
    have hm := step_neg a i false
    simp only [Bool.not_true, Bool.not_false] at hp hm
    rw [hp,hm,ih,ih,add_comm]

theorem freeProbability_neg (n : ℕ) (a c : Grid d) :
    freeProbability n (-a) (-c) = freeProbability n a c := by simp only [freeProbability, freeCount_neg]

theorem freeProbability_symm (n : ℕ) (a c : Grid d) :
    freeProbability n a c = freeProbability n c a := by
  have h := freeCount_add n (-a) (-c) (a+c)
  have h₁ : -a + (a+c) = c := by abel
  have h₂ : -c + (a+c) = a := by abel
  simp only [h₁,h₂,freeCount_neg] at h
  simp only [freeProbability,h]

private def coordinateSum (a : Grid d) : ℤ := ∑ i, a i

private theorem coordinateSum_step (a : Grid d) (s : Direction d) :
    coordinateSum (step a s) = coordinateSum a + (if s.2 then 1 else -1) := by
  have h (j : Fin d) : step a s j = a j + (if s.1=j then (if s.2 then 1 else -1) else 0) := by
    by_cases hj : j=s.1
    · subst j; simp [step]
    · simp [step, Function.update_of_ne hj, Ne.symm hj]
  simp only [coordinateSum, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem endpoint_parity (n : ℕ) (w : Word d n) (a : Grid d) :
    (coordinateSum (endpoint n w a) - coordinateSum a - (n:ℤ)) % 2 = 0 := by
  induction n generalizing a with
  | zero => simp [endpoint]
  | succ n ih =>
    have h := ih w.2 (step a w.1)
    change (coordinateSum (endpoint n w.2 (step a w.1)) - coordinateSum a - ((n+1:ℕ):ℤ)) % 2 = 0
    rw [coordinateSum_step] at h
    cases w.1.2 <;> simp_all <;> omega

theorem freeProbability_odd_return (k : ℕ) (a : Grid d) :
    freeProbability (2*k+1) a a = 0 := by
  have h (w : Word d (2*k+1)) : endpoint (2*k+1) w a ≠ a := by
    intro he
    have hh := endpoint_parity (2*k+1) w a
    rw [he,sub_self] at hh
    push_cast at hh
    omega
  simp [freeProbability,freeCount,h]

/-- A word of length n+m is split once, immediately after step m.
The second block is counted from that actual intermediate position. -/
theorem freeCount_concat (m n : ℕ) (a c : Grid d) :
    freeCount (n+m) a c = ∑ w : Word d m, freeCount n (endpoint m w a) c := by
  induction m generalizing a with
  | zero => simp [Word,wordFintype,endpoint]
  | succ m ih =>
    rw [Nat.add_succ, freeCount_succ]
    change _ = ∑ w : Direction d × Word d m, freeCount n (endpoint m w.2 (step a w.1)) c
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ih, Nat.add_comm]

/-- The extended-real endpoint probability agrees with the ordinary real probability. -/
def walkKernel (n : ℕ) (a c : Grid d) : ℝ≥0∞ := ENNReal.ofReal (freeProbability n a c)

theorem walkKernel_symm (n : ℕ) (a c : Grid d) :
    walkKernel n a c = walkKernel n c a := congrArg ENNReal.ofReal (freeProbability_symm n a c)

private def wordWeight (d n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((2*(d:ℝ))⁻¹ ^ n)

private theorem kernel_count (n : ℕ) (a c : Grid d) :
    walkKernel n a c = wordWeight d n * freeCount n a c := by
  unfold walkKernel wordWeight freeProbability
  rw [div_eq_mul_inv, mul_comm, ← inv_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

private theorem weighted_words (m n : ℕ) (a c : Grid d) :
    walkKernel (m+n) a c = wordWeight d m * ∑ w : Word d m, walkKernel n (endpoint m w a) c := by
  rw [kernel_count, Nat.add_comm m n, freeCount_concat, Nat.cast_sum]
  simp_rw [kernel_count, ← Finset.mul_sum]
  rw [← mul_assoc]
  congr 1
  unfold wordWeight
  rw [pow_add, ENNReal.ofReal_mul (by positivity),mul_comm]

private theorem sum_over_positions (m : ℕ) (a : Grid d) (g : Grid d → ℝ≥0∞) :
    (∑' z : Grid d, (freeCount m a z : ℝ≥0∞)*g z) = ∑ w : Word d m, g (endpoint m w a) := by
  classical
  unfold freeCount
  simp_rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply Finset.sum_congr rfl
  intro w _
  simp only [apply_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
  rw [tsum_eq_single (endpoint m w a) (fun z hz => if_neg (Ne.symm hz)), if_pos rfl]

/-- Chapman–Kolmogorov identity from concatenation of the actual step words. -/
theorem walkKernel_convolution (m n : ℕ) (a c : Grid d) :
    (∑' z : Grid d, walkKernel m a z * walkKernel n z c) = walkKernel (m+n) a c := by
  simp_rw [kernel_count m a, mul_assoc]
  rw [ENNReal.tsum_mul_left, sum_over_positions, weighted_words]

/-- The full-lattice Green identity in nonnegative extended reals, including
dimensions where the sums diverge. The multiplicity k+1 counts the ordered
time pairs m,n with m+n=k. -/
theorem fullGreen_square_sum (a : Grid d) :
    (∑' y : Grid d, (fullGreen a y)^2) =
      ∑' k : ℕ, ((k+1:ℕ) : ℝ≥0∞) * walkKernel k a a := by
  have hv (y : Grid d) : (fullGreen a y)^2 = ∑' m : ℕ, ∑' n : ℕ,
      walkKernel m a y * walkKernel n y a := by
    change (∑' n : ℕ, walkKernel n a y)^2 = _
    rw [pow_two,← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro m
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr (fun n => congrArg (_ * ·) (walkKernel_symm n a y))
  simp_rw [hv]
  rw [ENNReal.tsum_comm]
  calc
    _ = ∑' m : ℕ, ∑' n : ℕ, walkKernel (m+n) a a := by
      apply tsum_congr
      intro m
      rw [ENNReal.tsum_comm]
      exact tsum_congr (fun n => walkKernel_convolution m n a a)
    _ = ∑' p : ℕ × ℕ, walkKernel (p.1+p.2) a a :=
      (ENNReal.tsum_prod' (f := fun p : ℕ × ℕ => walkKernel (p.1+p.2) a a)).symm
    _ = ∑' k : ℕ, ∑' p : Finset.antidiagonal k, walkKernel (p.val.1+p.val.2) a a := by
      rw [← Finset.sigmaAntidiagonalEquivProd.tsum_eq (fun p : ℕ × ℕ => walkKernel (p.1+p.2) a a),
        ENNReal.tsum_sigma']
      rfl
    _ = _ := by
      apply tsum_congr
      intro k
      have h (p : Finset.antidiagonal k) : p.val.1+p.val.2=k := Finset.mem_antidiagonal.mp p.property
      simp [h, tsum_fintype]

theorem fullGreen_diagonal_even (a : Grid d) :
    fullGreen a a = ∑' k : ℕ, ENNReal.ofReal (freeProbability (2*k) a a) := by
  unfold fullGreen
  rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable]
  simp [freeProbability_odd_return]

theorem fullGreen_square_even (a : Grid d) :
    (∑' y : Grid d, (fullGreen a y)^2) =
      ∑' k : ℕ, ((2*k+1:ℕ) : ℝ≥0∞)*ENNReal.ofReal (freeProbability (2*k) a a) := by
  rw [fullGreen_square_sum, ← tsum_even_add_odd ENNReal.summable ENNReal.summable]
  simp [walkKernel,freeProbability_odd_return]

end
end RFHeisenberg.KilledWalk
