import RFHeisenberg.EdgeResidualSensitivity
import RFHeisenberg.FaceMomentDecay

/-! # The two terms in the field derivative of the residual edge flow -/
namespace RFHeisenberg
open MeasureTheory Matrix Real
open scoped Matrix
noncomputable section
variable {d N : ℕ}

theorem wedgeSiteVariation_abs (μ : ℝ) (z : Site d N) (k : Fin 2) (g : Field d N) (x : Site d N) :
    |wedgeSiteVariation μ z k g x| = |(angularOperator d N μ)⁻¹ x z| *
      |greenFieldComponent μ g (oppositeCoord k) x| := by
  fin_cases k <;> simp [wedgeSiteVariation,wedgeSourceColumn,oppositeCoord,abs_mul]

theorem wedgeSiteVariation_moment (hd : 5≤d) (μ : ℝ) (z : Site d N) (k : Fin 2) (x : Site d N) :
    (∫ g, |wedgeSiteVariation μ z k g x|^2 ∂squareFieldLaw (Site d N) 1) ≤
      (8*(4*exp 10.4))*|(angularOperator d N μ)⁻¹ x z|^2 := by
  simp_rw [wedgeSiteVariation_abs,mul_pow,sq_abs,integral_const_mul]
  have h := component_moment hd μ x (oppositeCoord k)
  rw [mul_comm (8*_)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact h.trans (by dsimp [componentBudget]; linarith only [exp_pos (10.4:ℝ)])

private theorem square_sum_kernel {ι : Type*} [Fintype ι] (X : ι → Field d N → ℝ) (b A : ι → ℝ)
    (K : ℝ) (hK : 0≤K) (hb : ∀ i, 0≤b i) (hc : ∀ i, Continuous (fun g => |X i g|))
    (hm : ∀ i, (∫ g, |X i g|^2 ∂squareFieldLaw (Site d N) 1) ≤ K*(b i)^2) :
    let Y := fun g => (∑ i, A i*X i g)^2
    (∫ g, Y g ∂squareFieldLaw (Site d N) 1) ≤ K*(∑ i, |A i| * b i)^2 := by
  let ν := squareFieldLaw (Site d N) 1
  let Z (i : ι) (g : Field d N) := |A i| * |X i g|
  let D := sqrt K
  let c (i : ι) := D*(|A i| * b i)
  have hD : 0≤D := sqrt_nonneg _
  have hD' : D^2=K := sq_sqrt hK
  have hZ (i) : Continuous (Z i) := continuous_const.mul (hc i)
  have hint (i) : Integrable (fun g => (Z i g)^2) ν :=
    integrable_continuous_square (by norm_num) ((hZ i).pow 2)
  have hI (i) : (∫ g, (Z i g)^2 ∂ν) ≤ (c i)^2 := by
    simp only [Z,c,mul_pow,integral_const_mul,hD']
    exact (mul_le_mul_of_nonneg_left (hm i) (sq_nonneg _)).trans_eq (by ring)
  have hsum := moment_sum_le ν 2 (by decide) Z c (fun i => mul_nonneg hD (mul_nonneg (abs_nonneg _) (hb i)))
    (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hint hI
  have hdom : Integrable (fun g => (∑ i, Z i g)^2) ν :=
    integrable_continuous_square (by norm_num) ((continuous_finset_sum _ (fun i _ => hZ i)).pow 2)
  have hp (g : Field d N) : (∑ i, A i*X i g)^2 ≤ (∑ i, Z i g)^2 := by
    rw [← sq_abs]
    have h := Finset.abs_sum_le_sum_abs (fun i => A i*X i g) Finset.univ
    simpa only [Z,abs_mul] using pow_le_pow_left₀ (abs_nonneg _) h 2
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hdom
    (Filter.Eventually.of_forall hp)).trans (hsum.trans_eq ?_)
  simp only [c,← Finset.mul_sum,mul_pow,hD']

def edgeSensitivityBudget (μ : ℝ) (e : PinnedEdgeSlot d N) (z : Site d N) :=
  (∑ f, |μ^2*(edgeMassOperator d N μ)⁻¹ e f| * |gradientColumn μ z f|) +
  (∑ y, |μ^2*gradientColumn μ y e| * |(angularOperator d N μ)⁻¹ y z|)

theorem edgeResidual_coordinate_square (hd : 5≤d) {μ : ℝ} (hμ : 0<μ)
    (e : PinnedEdgeSlot d N) (z : Site d N) (k : Fin 2) :
    (∫ g, (2*deriv (fun r => edgeResidual μ (perturbField g z k r) e) 0)^2 ∂squareFieldLaw (Site d N) 1) ≤
      (8*(4*exp 10.4))*(edgeSensitivityBudget μ e z)^2 := by
  let I := PinnedEdgeSlot d N ⊕ Site d N
  let X : I → Field d N → ℝ := Sum.elim (fun f g => physicalWedgeVariation μ z k g f)
    (fun y g => wedgeSiteVariation μ z k g y)
  let a : I → ℝ := Sum.elim (fun f => μ^2*(edgeMassOperator d N μ)⁻¹ e f) (fun y => -(μ^2*gradientColumn μ y e))
  let b : I → ℝ := Sum.elim (fun f => |gradientColumn μ z f|) (fun y => |(angularOperator d N μ)⁻¹ y z|)
  have hx (g : Field d N) : 2*deriv (fun r => edgeResidual μ (perturbField g z k r) e) 0 =
    ∑ i, a i*X i g := by
    rw [edgeResidual_derivative hμ]
    change _ = ∑ i : PinnedEdgeSlot d N ⊕ Site d N, a i*X i g
    rw [Fintype.sum_sum_type]
    simp only [a,X,Sum.elim_inl,Sum.elim_inr,Matrix.mulVec,dotProduct,
      neg_mul, Finset.sum_neg_distrib,gradientColumn,mul_assoc,← Finset.mul_sum]
    ring
  have hB : (∑ i, |a i| * b i)=edgeSensitivityBudget μ e z := by
    change (∑ i : PinnedEdgeSlot d N ⊕ Site d N, |a i| * b i) = _
    rw [Fintype.sum_sum_type]
    simp only [a,b,Sum.elim_inl,Sum.elim_inr,abs_neg,edgeSensitivityBudget]
  simp_rw [hx]
  rw [← hB]
  apply square_sum_kernel X b a _ (by positivity)
  · rintro (f|y) <;> exact abs_nonneg _
  · rintro (f|y)
    · change Continuous (fun g => |physicalWedgeVariation μ z k g f|)
      simp_rw [physicalWedgeVariation_abs]
      exact continuous_const.mul (endpoint_cont ..).abs
    · change Continuous (fun g => |wedgeSiteVariation μ z k g y|)
      simp_rw [wedgeSiteVariation_abs]
      exact continuous_const.mul (component_cont ..).abs
  · rintro (f|y)
    · exact physicalWedgeVariation_second_moment hd μ z k f
    · exact wedgeSiteVariation_moment hd μ z k y

end
end RFHeisenberg
