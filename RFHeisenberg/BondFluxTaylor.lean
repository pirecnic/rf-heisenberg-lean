import RFHeisenberg.CurrentAverage
import RFHeisenberg.TorqueTaylor

/-! # Second-order expansion of the angularly averaged physical bond flux

The exact angular average of the linear and quadratic Taylor polynomial
is computed on every pinned edge slot. The displayed remainder bound
allows either localized or full endpoint corrections. -/
namespace RFHeisenberg
open Real Matrix MeasureTheory
open scoped Matrix
noncomputable section
variable {d N : ℕ}

private theorem mean_add {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h) :
    endpointMean (fun s => f s+h s) = endpointMean f+endpointMean h := by
  simp only [endpointMean,intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hh.intervalIntegrable _ _),add_div]

private theorem mean_mul (a : ℝ) (f : ℝ → ℝ) :
    endpointMean (fun s => a*f s) = a*endpointMean f := by
  simp only [endpointMean,intervalIntegral.integral_const_mul,mul_div_assoc]

private theorem first_smooth (g : Field d N) (μ : ℝ) (x : Site d N) :
    ContDiff ℝ 1 (fun s => (pinnedAngularJet g μ s).first x) := by
  simp only [firstAngular_response];fun_prop

private theorem second_cont (g : Field d N) (μ : ℝ) (x : Site d N) :
    Continuous (fun s => (pinnedAngularJet g μ s).second x) := by
  simp only [pinnedAngularJet,secondAngularSource,Matrix.mulVec,dotProduct,longitudinal,transverse]
  fun_prop

private theorem grad_cont (j : ℝ → Site d N → ℝ) (hj : ∀ x, Continuous (fun s => j s x))
    (e : PinnedEdgeSlot d N) : Continuous (fun s => pinnedGradient (j s) e) := by
  simp only [← pinnedIncidence_mulVec,Matrix.mulVec,dotProduct]
  exact continuous_finset_sum _ (fun y _ => continuous_const.mul (hj y))

theorem angularMean_firstGradient (g : Field d N) (μ : ℝ) (e : PinnedEdgeSlot d N) :
    endpointMean (fun s => pinnedGradient (pinnedAngularJet g μ s).first e) = 0 := by
  have h₁ (x : Site d N) : endpointMean (fun s => (pinnedAngularJet g μ s).first x) = 0 := by
    simp_rw [firstAngular_response]
    rw [mean_add (continuous_const.mul continuous_sin) (continuous_const.mul continuous_cos),
      mean_mul,mean_mul]
    simp [endpointMean,endpointPeriod,integral_sin,integral_cos]
  simp only [← pinnedIncidence_mulVec]
  rw [endpointMean_matrix _ _ (fun x => (first_smooth g μ x).continuous)]
  simp [h₁,Matrix.mulVec,dotProduct]

def fluxTaylor2 (g : Field d N) (μ t : ℝ) (e : PinnedEdgeSlot d N) (s : ℝ) :=
  let j := pinnedAngularJet g μ s
  t*pinnedGradient j.first e + t^2*(pinnedGradient j.second e +
    deriv (fun v => (pinnedAngularJet g μ v).first e.1) s*pinnedGradient j.first e)

theorem flux_data_cont (g : Field d N) (μ : ℝ) (e : PinnedEdgeSlot d N) :
    Continuous (fun s => pinnedGradient (pinnedAngularJet g μ s).first e) ∧
    Continuous (fun s => pinnedGradient (pinnedAngularJet g μ s).second e) ∧
    Continuous (deriv (fun s => (pinnedAngularJet g μ s).first e.1)) :=
  ⟨grad_cont _ (fun x => (first_smooth g μ x).continuous) e,
    grad_cont _ (second_cont g μ) e,(first_smooth g μ e.1).continuous_deriv (by simp)⟩

theorem angularMean_fluxTaylor2 (g : Field d N) (μ t : ℝ) (e : PinnedEdgeSlot d N) :
    endpointMean (fluxTaylor2 g μ t e) = t^2*secondBondCoefficient g μ e := by
  obtain ⟨hA,hB,hD⟩ := flux_data_cont g μ e
  unfold fluxTaylor2 secondBondCoefficient
  rw [mean_add (continuous_const.mul hA) (continuous_const.mul (hB.add (hD.mul hA))),
    mean_mul,mean_mul,angularMean_firstGradient,mean_add hB (hD.mul hA),mul_zero,zero_add]
  congr 2
  simp only [← pinnedIncidence_mulVec]
  exact endpointMean_matrix _ _ (second_cont g μ) e

/-- A uniform global bound suffices, even for unbounded endpoint increments. -/
private theorem sin_linear_error (x : ℝ) : |sin x-x| ≤ 2*|x|^3 := by
  by_cases hx : |x|≤1
  · have h₄ : |x|^4≤|x|^3 := pow_le_pow_of_le_one (abs_nonneg _) hx (by decide)
    have he : sin x-x = (sin x-(x-x^3/6))-x^3/6 := by ring
    rw [he]
    apply (abs_sub ..).trans
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6)]
    linarith only [Real.sin_bound hx,h₄,pow_nonneg (abs_nonneg x) 3]
  · have h : 1≤|x| := le_of_not_ge hx
    have hc : |x|≤|x|^3 := by simpa using pow_le_pow_right₀ h (show 1≤3 by decide)
    exact (abs_sub ..).trans (by linarith only [abs_sin_le_one x,h,hc])

def fluxRemainderBudget (t z D A B U : ℝ) :=
  (1+|D|)*(2*|z|^3)+|z-t*A-t^2*B|+|D-t*U| * |z|+|t*U| * |z-t*A|

theorem bond_flux_scalar_remainder (t z D A B U : ℝ) :
    |(1+D)*sin z-(t*A+t^2*(B+U*A))| ≤ fluxRemainderBudget t z D A B U := by
  have he : (1+D)*sin z-(t*A+t^2*(B+U*A)) =
      (1+D)*(sin z-z)+(z-t*A-t^2*B)+(D-t*U)*z+(t*U)*(z-t*A) := by ring
  rw [he]
  unfold fluxRemainderBudget
  apply (abs_add_le ..).trans
  apply add_le_add _ (le_of_eq (abs_mul ..))
  apply (abs_add_le ..).trans
  apply add_le_add _ (le_of_eq (abs_mul ..))
  apply (abs_add_le ..).trans
  apply add_le_add_right
  rw [abs_mul]
  exact mul_le_mul (by simpa using abs_add_le (1:ℝ) D) (sin_linear_error z)
    (abs_nonneg _) (by positivity)

theorem physical_bond_flux_remainder (g : Field d N) (μ t : ℝ) (e : PinnedEdgeSlot d N)
    (z D : ℝ → ℝ) (hz : Continuous z) (hD : Continuous D) :
    |endpointMean (fun s => (1+D s)*sin (z s))-t^2*secondBondCoefficient g μ e| ≤
      endpointMean (fun s => fluxRemainderBudget t (z s) (D s)
        (pinnedGradient (pinnedAngularJet g μ s).first e)
        (pinnedGradient (pinnedAngularJet g μ s).second e)
        (deriv (fun v => (pinnedAngularJet g μ v).first e.1) s)) := by
  obtain ⟨hA,hB,hU⟩ := flux_data_cont g μ e
  let R (s : ℝ) := (1+D s)*sin (z s)-fluxTaylor2 g μ t e s
  let b (s : ℝ) := fluxRemainderBudget t (z s) (D s)
    (pinnedGradient (pinnedAngularJet g μ s).first e)
    (pinnedGradient (pinnedAngularJet g μ s).second e)
    (deriv (fun v => (pinnedAngularJet g μ v).first e.1) s)
  have H (s) : |R s|≤b s := bond_flux_scalar_remainder .. 
  have hF : Continuous (fun s => (1+D s)*sin (z s)) :=
    (continuous_const.add hD).mul (continuous_sin.comp hz)
  have hP : Continuous (fluxTaylor2 g μ t e) := (continuous_const.mul hA).add
    (continuous_const.mul (hB.add (hU.mul hA)))
  have hb : Continuous b := by unfold b fluxRemainderBudget;fun_prop
  have hT : 0<endpointPeriod := by unfold endpointPeriod;positivity
  rw [← angularMean_fluxTaylor2 g μ t e]
  change |endpointMean _-endpointMean _| ≤ endpointMean b
  simp only [endpointMean,← sub_div,← intervalIntegral.integral_sub
    (hF.intervalIntegrable _ _) (hP.intervalIntegrable _ _),abs_div,abs_of_pos hT]
  apply div_le_div_of_nonneg_right _ hT.le
  exact intervalIntegral.norm_integral_le_of_norm_le (f:=R) (g:=b) hT.le
    (Filter.Eventually.of_forall (fun x _ => H x)) (hb.intervalIntegrable _ _)

end
end RFHeisenberg
