import RFHeisenberg.PhysicalThirdAngle
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Actual field continuity of the cubic angular derivative. The moment
estimate is used only on boxes and masses in the domain of the image bounds. -/
namespace RFHeisenberg
open MeasureTheory Matrix Real
noncomputable section
variable {d N : ℕ}

def thirdAngleSlope (g : Field d N) (μ s : ℝ) (x : Site d N) :=
  deriv (fun r => (pinnedAngularJet g μ r).third x) s

private theorem smooth_matrix {E α β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype α] (A : Matrix β α ℝ) (v : E → α → ℝ)
    (h : ∀ y, ContDiff ℝ 1 (fun p => v p y)) (x : β) :
    ContDiff ℝ 1 (fun p => (A *ᵥ v p) x) := by
  simp only [Matrix.mulVec,dotProduct]
  exact ContDiff.sum (fun y _ => contDiff_const.mul (h y))

theorem thirdAngleSlope_continuous (μ s : ℝ) (x : Site d N) :
    Continuous (fun g : Field d N => thirdAngleSlope g μ s x) := by
  let h (p : Field d N × ℝ) := pinnedAngularJet p.1 μ p.2
  have hf (y : Site d N) : ContDiff ℝ 1 (fun p : Field d N × ℝ => longitudinal p.1 p.2 y) := by
    unfold longitudinal;fun_prop
  have ha (y : Site d N) : ContDiff ℝ 1 (fun p : Field d N × ℝ => transverse p.1 p.2 y) := by
    unfold transverse;fun_prop
  have hu (y) : ContDiff ℝ 1 (fun p => (h p).first y) := smooth_matrix _ _ ha y
  have hv (y) : ContDiff ℝ 1 (fun p => (h p).second y) := smooth_matrix _ _ (fun z => (hf z).neg.mul (hu z)) y
  have he (e) : ContDiff ℝ 1 (fun p => pinnedGradient (h p).first e) := by
    simp only [← pinnedIncidence_mulVec]
    exact smooth_matrix _ _ hu e
  have hc (y) : ContDiff ℝ 1 (fun p => cubicDivergence (h p).first y) :=
    smooth_matrix _ _ (fun e => (he e).pow 3) y
  have hw : ContDiff ℝ 1 (fun p => (h p).third x) :=
    smooth_matrix _ _ (fun y => ((((hf y).neg.mul (hv y)).sub
      (((ha y).mul ((hu y).pow 2)).div_const 2)).add ((hc y).div_const 6)).add
      ((contDiff_const.mul ((hu y).pow 3)).div_const 6)) x
  let F (g : Field d N) (r : ℝ) := (pinnedAngularJet g μ r).third x
  change ContDiff ℝ 1 (Function.uncurry F) at hw
  exact (hw.fderiv_apply (g:=fun _ => s) (k:=fun _ => (1:ℝ))
    (n:=0) contDiff_const contDiff_const (by norm_num)).continuous

def massWindow (d : ℕ) {ι : ℕ → Type*} (F : LocalObservable d ι) : LocalObservable d ι :=
  fun {N} μ s i g => if 0<μ ∧ μ≤1 ∧ 1≤μ*N then F μ s i g else 0

theorem third_value_slope_moments (d : ℕ) (hd : 5≤d) (slope : Bool) :
    HasUniformEvenMoments (d:=d) (ι:=Site d) (massWindow d (fun μ s x g =>
      if slope then thirdAngleSlope g μ s x else (pinnedAngularJet g μ s).third x)) := by
  classical
  constructor
  · intro N μ s x
    change Continuous (fun g : Field d N => if 0<μ ∧ μ≤1 ∧ 1≤μ*N then
      (if slope then thirdAngleSlope g μ s x else (pinnedAngularJet g μ s).third x) else 0)
    by_cases hm : 0<μ ∧ μ≤1 ∧ 1≤μ*N
    · cases slope
      · simpa only [massWindow,if_pos hm,Bool.false_eq_true,if_false] using third_value_continuous μ s x
      · simpa only [massWindow,if_pos hm,if_true] using thirdAngleSlope_continuous μ s x
    · simpa only [massWindow,if_neg hm] using
        (continuous_const : Continuous (fun _ : Field d N => (0:ℝ)))
  · intro v
    obtain ⟨C,hC,H⟩ := thirdAngleBudget_moment d hd v
    refine ⟨C,hC,?_⟩
    intro N μ s x
    by_cases hm : 0<μ ∧ μ≤1 ∧ 1≤μ*N
    · apply le_trans _ (H hm.1 hm.2.1 hm.2.2 x)
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => by positivity))
        (integrable_continuous_square (by norm_num) ((thirdAngleBudget_continuous μ x).pow _))
      apply Filter.Eventually.of_forall
      intro g
      apply pow_le_pow_left₀ (abs_nonneg _)
      obtain ⟨ha,hb⟩ := thirdAngleBudget_bounds μ x g s
      cases slope
      · simpa [massWindow,hm] using ha
      · simpa [massWindow,hm,thirdAngleSlope] using hb
    · simpa [massWindow,hm] using hC

end
end RFHeisenberg
