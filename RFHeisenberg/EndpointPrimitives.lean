import RFHeisenberg.EdgeSplitting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Periodic endpoint primitives and exact transformed-bond decomposition (Z.1)

Both endpoint primitives have zero circular average. The second is obtained
from the diagonal bond after subtracting its mean and the first primitive.
The diagonal derivative then recovers the other prescribed endpoint slope.
-/

namespace RFHeisenberg
noncomputable section
open MeasureTheory Function

def endpointPeriod : ℝ := 2*Real.pi

private theorem period_pos : 0 < endpointPeriod := by unfold endpointPeriod; positivity

def endpointMean (f : ℝ → ℝ) : ℝ := (∫ s in 0..endpointPeriod, f s) / endpointPeriod

def endpointCentered (f : ℝ → ℝ) (s : ℝ) : ℝ := f s - endpointMean f

def endpointSlope (T S T' : ℝ → ℝ) (s : ℝ) : ℝ := T' s*Real.sin (T s-S s)

def endpointFlux (T S T' : ℝ → ℝ) : ℝ := endpointMean (endpointSlope T S T')

def endpointBondMean (T S : ℝ → ℝ) : ℝ := endpointMean (fun s => transformedBond T S s s)

private def rawPrimitive (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ z in 0..s, endpointCentered f z

def leftEndpointPrimitive (T S T' : ℝ → ℝ) : ℝ → ℝ :=
  endpointCentered (rawPrimitive (endpointSlope T S T'))

def rightEndpointPrimitive (T S T' : ℝ → ℝ) (s : ℝ) : ℝ :=
  transformedBond T S s s - endpointBondMean T S - leftEndpointPrimitive T S T' s

private theorem integral_centered (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ s in 0..endpointPeriod, endpointCentered f s) = 0 := by
  unfold endpointCentered endpointMean
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [period_pos.ne']
  ring

private theorem centered_mean (f : ℝ → ℝ) (hf : Continuous f) :
    endpointMean (endpointCentered f) = 0 := by simp [endpointMean,integral_centered f hf]

private theorem centered_continuous {f : ℝ → ℝ} (hf : Continuous f) : Continuous (endpointCentered f) :=
  hf.sub (continuous_const (y := endpointMean f))

private theorem raw_deriv (f : ℝ → ℝ) (hf : Continuous f) (s : ℝ) :
    HasDerivAt (rawPrimitive f) (endpointCentered f s) s :=
  ((centered_continuous hf).integral_hasStrictDerivAt 0 s).hasDerivAt

private theorem raw_continuous (f : ℝ → ℝ) (hf : Continuous f) : Continuous (rawPrimitive f) :=
  continuous_iff_continuousAt.mpr (fun s => (raw_deriv f hf s).continuousAt)

private theorem raw_periodic (f : ℝ → ℝ) (hf : Continuous f) (hp : Periodic f endpointPeriod) :
    Periodic (rawPrimitive f) endpointPeriod := by
  have he : Periodic (endpointCentered f) endpointPeriod := fun s =>
    congrArg (· - endpointMean f) (hp s)
  intro s
  simpa [rawPrimitive,integral_centered f hf] using
    he.intervalIntegral_add_eq_add 0 s ((centered_continuous hf).intervalIntegrable)

private theorem lift_slope_periodic (T T' : ℝ → ℝ) (hT : ∀ s, HasDerivAt T (T' s) s)
    (hl : ∀ s, T (s+endpointPeriod) = T s+endpointPeriod) : Periodic T' endpointPeriod := by
  intro s
  have hshift : HasDerivAt (fun z => T (z+endpointPeriod)) (T' (s+endpointPeriod)) s := by
    simpa only [Function.comp_def, mul_one] using
      (hT (s+endpointPeriod)).comp s ((hasDerivAt_id s).add_const endpointPeriod)
  simp_rw [hl] at hshift
  exact hshift.unique ((hT s).add_const endpointPeriod)

/-- Derivatives, periods and means of both endpoint potentials, with no
smallness assumptions on the degree-one angular changes. -/
theorem endpoint_primitives_spec (T S T' S' : ℝ → ℝ)
    (hT : ∀ s, HasDerivAt T (T' s) s) (hS : ∀ s, HasDerivAt S (S' s) s)
    (hc : Continuous T') (hLT : ∀ s, T (s+endpointPeriod) = T s+endpointPeriod)
    (hLS : ∀ s, S (s+endpointPeriod) = S s+endpointPeriod) :
    Periodic (leftEndpointPrimitive T S T') endpointPeriod ∧
    Periodic (rightEndpointPrimitive T S T') endpointPeriod ∧
    endpointMean (leftEndpointPrimitive T S T') = 0 ∧ endpointMean (rightEndpointPrimitive T S T') = 0 ∧
    (∀ s, HasDerivAt (leftEndpointPrimitive T S T') (endpointSlope T S T' s-endpointFlux T S T') s) ∧
    (∀ s, HasDerivAt (rightEndpointPrimitive T S T')
      (-(S' s)*Real.sin (T s-S s)+endpointFlux T S T') s) ∧
    (∀ s, leftEndpointPrimitive T S T' s + rightEndpointPrimitive T S T' s =
      transformedBond T S s s - endpointBondMean T S) := by
  let f := endpointSlope T S T'
  have tc : Continuous T := continuous_iff_continuousAt.mpr (fun s => (hT s).continuousAt)
  have sc : Continuous S := continuous_iff_continuousAt.mpr (fun s => (hS s).continuousAt)
  have fc : Continuous f := hc.mul (Real.continuous_sin.comp (tc.sub sc))
  have kp : Periodic (fun s => transformedBond T S s s) endpointPeriod := by
    intro s; simp only [transformedBond,hLT,hLS,add_sub_add_right_eq_sub]
  have fp : Periodic f endpointPeriod := by
    intro s; simp only [f,endpointSlope,(lift_slope_periodic T T' hT hLT s),hLT,hLS,
      add_sub_add_right_eq_sub]
  have lp : Periodic (leftEndpointPrimitive T S T') endpointPeriod := fun s =>
    congrArg (· - endpointMean (rawPrimitive f)) (raw_periodic f fc fp s)
  have lc : Continuous (leftEndpointPrimitive T S T') := centered_continuous (raw_continuous f fc)
  have lm : endpointMean (leftEndpointPrimitive T S T') = 0 := centered_mean _ (raw_continuous f fc)
  have ld (s) : HasDerivAt (leftEndpointPrimitive T S T') (endpointSlope T S T' s-endpointFlux T S T') s :=
    (raw_deriv f fc s).sub_const _
  have kc : Continuous (fun s => transformedBond T S s s) := continuous_const.sub (Real.continuous_cos.comp (tc.sub sc))
  refine ⟨lp,?_,lm,?_,ld,?_,?_⟩
  · intro s
    unfold rightEndpointPrimitive
    rw [lp s]
    have hdiag : transformedBond T S (s+endpointPeriod) (s+endpointPeriod) =
        transformedBond T S s s := kp s
    rw [hdiag]
  · change endpointMean (fun s => endpointCentered (fun r => transformedBond T S r r) s -
        leftEndpointPrimitive T S T' s) = 0
    unfold endpointMean at lm ⊢
    rw [intervalIntegral.integral_sub ((centered_continuous kc).intervalIntegrable _ _) (lc.intervalIntegrable _ _),
      integral_centered _ kc,zero_sub,neg_div,lm,neg_zero]
  · intro s
    have hk := ((Real.hasDerivAt_cos _).comp s ((hT s).sub (hS s))).const_sub 1
    have he := (hk.sub_const (endpointBondMean T S)).sub (ld s)
    convert he using 1
    simp only [endpointSlope,Pi.sub_apply]
    ring
  · intro s; unfold rightEndpointPrimitive; ring

/-- Exact decomposition for arbitrary real representatives of both endpoints.
Taking v=u+β for the signed shortest difference gives the identity in (Z.1). -/
theorem transformed_bond_split (T S T' : ℝ → ℝ) (hT : Continuous T) (hS : Continuous S)
    (hc : Continuous T') (v u : ℝ) :
    transformedBond T S v u = endpointBondMean T S + leftEndpointPrimitive T S T' v +
      rightEndpointPrimitive T S T' u + endpointFlux T S T'*(v-u) + bondRemainder T S T' v u := by
  let f := endpointSlope T S T'
  have fc : Continuous f := hc.mul (Real.continuous_sin.comp (hT.sub hS))
  have hd (s) : HasDerivAt (leftEndpointPrimitive T S T') (endpointCentered f s) s :=
    (raw_deriv f fc s).sub_const _
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
    (fun s _ => hd s) ((centered_continuous fc).intervalIntegrable _ _)
  simp only [endpointCentered] at hi
  rw [intervalIntegral.integral_sub (fc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at hi
  change bondPrimitive T S T' u v - (v-u)*endpointFlux T S T' = _ at hi
  unfold rightEndpointPrimitive bondRemainder
  linarith

/-- The full identity and quadratic remainder estimates for the shortest
representative, with the same smallness hypotheses as the bond comparison. -/
theorem transformed_bond_Z1 (T S T' S' : ℝ → ℝ) {δ : ℝ} (hδ : δ ≤ 1)
    (hsmall : 5*δ ≤ 1/Real.pi^2) (hT : ∀ s, HasDerivAt T (T' s) s)
    (hS : ∀ s, HasDerivAt S (S' s) s) (hc : Continuous T') (ht : ∀ s, |T s-s| ≤ δ)
    (hs : ∀ s, |S s-s| ≤ δ) (ht' : ∀ s, |T' s-1| ≤ δ) (hs' : ∀ s, |S' s-1| ≤ δ)
    (v u : ℝ) (hvu : |v-u| ≤ Real.pi) :
    transformedBond T S v u = endpointBondMean T S + leftEndpointPrimitive T S T' v +
      rightEndpointPrimitive T S T' u + endpointFlux T S T'*(v-u) + bondRemainder T S T' v u ∧
    (v-u)^2/Real.pi^2 ≤ bondRemainder T S T' v u ∧
      bondRemainder T S T' v u ≤ (1/2+5*δ)*(v-u)^2 :=
  ⟨transformed_bond_split T S T' (continuous_iff_continuousAt.mpr (fun s => (hT s).continuousAt))
    (continuous_iff_continuousAt.mpr (fun s => (hS s).continuousAt)) hc v u,
    transformed_bond_coercive T S T' S' hδ hsmall hT hS hc ht hs ht' hs' v u hvu⟩

end
end RFHeisenberg
