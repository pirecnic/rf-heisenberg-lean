import RFHeisenberg

-- Check the paper's minimum over all integer representatives of the angle.
example (a b : ℝ) :
    IsLeast {r : ℝ | ∃ k : ℤ, r = |a - b + 2 * Real.pi * (k : ℝ)|}
      (dist (a : Real.Angle) (b : Real.Angle)) := by
  let p := 2 * Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  constructor
  · refine ⟨-round (p⁻¹ * (a-b)), ?_⟩
    rw [RFHeisenberg.dist_angle_coe, Int.cast_neg]
    dsimp [p]
    congr 1
    ring
  · rintro _ ⟨k, rfl⟩
    rw [dist_eq_norm, ← Real.Angle.coe_sub]
    change ‖((a-b : ℝ) : AddCircle p)‖ ≤ |a-b+p*(k:ℝ)|
    rw [AddCircle.norm_eq' p hp]
    calc
      _ ≤ p * |p⁻¹ * (a-b) - ((-k : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_left (round_le _ _) hp.le
      _ = _ := by
        conv_lhs => lhs; rw [← abs_of_pos hp]
        rw [← abs_mul, Int.cast_neg, mul_sub, ← mul_assoc, mul_inv_cancel₀ hp.ne',
          one_mul, mul_neg, sub_neg_eq_add]

-- Check the public theorem against the physical inequality, with all quantifiers visible.
example : ∀ d : ℕ, 5 ≤ d → ∃ C : ℝ, 0 < C ∧ ∃ lamD : ℝ, 0 < lamD ∧
    ∀ J t : ℝ, 0 < J → 0 < t → t / J ≤ lamD →
    ∀ N : ℕ, ⌈((t / J)⁻¹)^2⌉₊ ≤ N →
      (∫ g : RFHeisenberg.Field d N,
        sSup ((fun U : RFHeisenberg.Config d N =>
          (∑ x : RFHeisenberg.Site d N, dist (U x) 0 ^ 2) / (N : ℝ) ^ d) ''
          {U | ∀ W, RFHeisenberg.hamiltonian J g U ≤ RFHeisenberg.hamiltonian J g W})
        ∂RFHeisenberg.squareFieldLaw (RFHeisenberg.Site d N) t) ≤ C * (t / J)^2 :=
  RFHeisenberg.continuousT2

-- A change to the axiom list makes this check fail.
/-- info: 'RFHeisenberg.continuousT2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RFHeisenberg.continuousT2
