import RFHeisenberg.OffPoleGreen
import RFHeisenberg.WalkFourierTail
import RFHeisenberg.MassiveColumn

/-! # Physical Green cube and the pinned fourth-order coefficient, (QS.1)–(QS.2)

The full-lattice comparison uses the actual signed-axis walk, including its
physical return probabilities. The injection into the lattice convolution sum
is the map sending a microscopic site to its displacement from the source.
-/

namespace RFHeisenberg.KilledWalk
noncomputable section
open scoped ENNReal BigOperators
variable {d N : ℕ}

/-- Normalized massless Green kernel from the origin, as a real number. -/
def realGreen (z : Grid d) : ℝ := (fullGreen 0 z).toReal

theorem actual_green_moments (hd : 5 ≤ d) :
    fullGreen (0 : Grid d) 0 ≠ ∞ ∧ 1 ≤ realGreen (0 : Grid d) ∧ realGreen (0 : Grid d) < 1.26 ∧
    Summable (fun z : Grid d => realGreen z ^ 2) ∧ (∑' z : Grid d, realGreen z ^ 2) < 5.2 := by
  obtain ⟨hp,hw,hb,hS⟩ := actual_return_series_bounds hd
  let p (n : ℕ) := freeProbability (2*n) (0:Grid d) 0
  let w (n : ℕ) := (2*(n:ℝ)+1)*p n
  have hn (n : ℕ) : 0 ≤ p n := freeProbability_nonneg _ _ _
  have hwn (n : ℕ) : 0 ≤ w n := mul_nonneg (by positivity) (hn n)
  have hdiag : fullGreen (0:Grid d) 0 = ENNReal.ofReal (∑' n, p n) := by
    rw [fullGreen_diagonal_even, ENNReal.ofReal_tsum_of_nonneg hn hp]
  have hsum : (∑' z : Grid d, (fullGreen 0 z)^2) = ENNReal.ofReal (∑' n, w n) := by
    rw [fullGreen_square_even, ENNReal.ofReal_tsum_of_nonneg hwn hw]
    apply tsum_congr
    intro n
    dsimp [w,p]
    rw [ENNReal.ofReal_mul (by positivity)]
    norm_cast
  have hf : (∑' z : Grid d, (fullGreen 0 z)^2) ≠ ∞ := hsum ▸ ENNReal.ofReal_ne_top
  have hreal : realGreen (0:Grid d) = ∑' n, p n := by simp [realGreen,hdiag,tsum_nonneg hn]
  have hone : 1 ≤ ∑' n, p n := by
    have h := hp.le_tsum 0 (fun n _ => hn n)
    simpa [p,freeProbability,freeCount_zero] using h
  refine ⟨hdiag ▸ ENNReal.ofReal_ne_top,hreal ▸ hone,hreal ▸ hb,?_,?_⟩
  · simpa only [realGreen,ENNReal.toReal_pow] using ENNReal.summable_toReal hf
  · have h := congrArg ENNReal.toReal hsum
    rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hf),
      ENNReal.toReal_ofReal (tsum_nonneg hwn)] at h
    simpa only [realGreen,ENNReal.toReal_pow] using h.trans_lt hS

private theorem realGreen_uniform (hd : 5 ≤ d) (z : Grid d) : realGreen z ≤ realGreen (0 : Grid d) := by
  obtain ⟨hf,_,_,_,_⟩ := actual_green_moments hd
  by_cases hz : z = 0
  · rw [hz]
  · exact (fullGreen_toReal_offpole (by omega) 0 z hz hf).trans (sub_le_self _ zero_le_one)

theorem realGreen_cube_summable (hd : 5 ≤ d) : Summable (fun z : Grid d => realGreen z ^ 3) := by
  have H := (actual_green_moments hd).2.2.2.1.mul_left (realGreen (0:Grid d))
  apply H.of_nonneg_of_le (fun z => pow_nonneg ENNReal.toReal_nonneg 3)
  intro z
  change realGreen z ^ 3 ≤ realGreen (0:Grid d) * realGreen z ^ 2
  rw [pow_succ, mul_comm (realGreen z ^ 2)]
  exact mul_le_mul_of_nonneg_right (realGreen_uniform hd z) (sq_nonneg _)

/-- The Green bound of (QS.1) for every d≥5. -/
theorem physical_green_cube_QS1 (hd : 5 ≤ d) :
    realGreen (0:Grid d) * (∑' z : Grid d, realGreen z ^ 3) < 3.703896 := by
  obtain ⟨hf,h1,hb,hsm,hs⟩ := actual_green_moments hd
  exact ReturnSeries.green_cube_of_pointwise 0 realGreen (fun _ => ENNReal.toReal_nonneg)
    h1 hb (fun z hz => fullGreen_toReal_offpole (by omega) 0 z hz hf) hsm hs

/-- A microscopic pinned Green entry is bounded by the full Green function
at its displacement, also when m=0. -/
theorem physical_column_le_realGreen (hd : 5 ≤ d) {m : ℝ} (hm : 0 ≤ m) (x y : Site d N) :
    (2*d+m)*massiveColumn d N m y x ≤ realGreen (gridSite x-gridSite y) := by
  let z := gridSite x-gridSite y
  have hdf := (actual_green_moments hd).1
  have hf : fullGreen (0:Grid d) z ≠ ∞ := by
    by_cases hz : z=0
    · simpa [hz] using hdf
    · apply ne_top_of_le_ne_top hdf
      exact (fullGreen_offpole (by omega) 0 z hz).trans tsub_le_self
  have h := physical_green_le_fullGreen (by omega : 0 < d) (show 2*(d:ℝ) ≤ 2*d+m by linarith) y x
  rw [fullGreen_displacement] at h
  have h' := ENNReal.toReal_mono hf h
  have hu : 0 ≤ (2*(d:ℝ)+m)*massiveColumn d N m y x :=
    mul_nonneg (by positivity) (massiveColumn_nonneg (by omega) hm y x)
  change (ENNReal.ofReal ((2*d+m)*massiveColumn d N m y x)).toReal ≤ (fullGreen 0 z).toReal at h'
  rw [ENNReal.toReal_ofReal hu] at h'
  exact h'

/-- The explicit coefficient of the physical (QD.2) formula is positive,
with (QS.2)'s lower bound for all box sizes and all nonnegative squared masses. -/
theorem physical_coefficient_QS2 (hd : 5 ≤ d) {m : ℝ} (hm : 0 ≤ m) (x : Site d N) :
    1/(60*(2*d+m)^3) ≤ massiveFourthCoefficient d N m x := by
  let b : ℝ := 2*d+m
  let off (y : Site d N) := gridSite x-gridSite y
  let B := realGreen (0:Grid d)
  have hinj : Function.Injective off := by
    intro y z h
    have he : gridSite y = gridSite z := sub_right_inj.mp h
    funext i
    apply Fin.ext
    have hh := congrFun he i
    change ((y i).val : ℤ) = ((z i).val : ℤ) at hh
    exact_mod_cast hh
  have hsum : (∑ y, (b*massiveColumn d N m y x)^3) ≤ ∑' z : Grid d, realGreen z^3 := by
    calc
      _ ≤ ∑ y, realGreen (off y)^3 := by
        apply Finset.sum_le_sum
        intro y _
        exact pow_le_pow_left₀ (mul_nonneg (by positivity)
          (massiveColumn_nonneg (by omega) hm y x)) (physical_column_le_realGreen hd hm x y) 3
      _ ≤ _ := by
        have h := Summable.tsum_le_tsum_of_inj (f := fun y => realGreen (off y)^3)
          (g := fun z : Grid d => realGreen z ^ 3) off hinj
          (fun z _ => pow_nonneg ENNReal.toReal_nonneg 3) (fun _ => le_rfl)
          (hasSum_fintype _).summable (realGreen_cube_summable hd)
        simpa only [tsum_fintype] using h
  apply massiveFourthCoefficient_of_cube_bound (by omega) hm x B
  · intro y
    simpa only [sub_self,B] using physical_column_le_realGreen hd hm y y
  · have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ B from ENNReal.toReal_nonneg)
    exact h.trans ((physical_green_cube_QS1 hd).le.trans (by norm_num))

end
end RFHeisenberg.KilledWalk
