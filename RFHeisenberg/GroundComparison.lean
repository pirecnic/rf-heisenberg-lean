import RFHeisenberg.Model
import RFHeisenberg.FieldMoments
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! # Exchange energy of physical ground states via a Dirichlet flow

The comparison with the constant pinned spin holds for all minimizers of a
given field. A finite flow with divergence equal to that field bounds the
exchange energy by twice its squared norm divided by the exchange coupling.
-/

noncomputable section

namespace RFHeisenberg

variable {d N : ℕ}

@[simp] theorem cleanEnergy_zero (J : ℝ) : cleanEnergy J (0 : Config d N) = 0 := by
  have hp (e : Option (Site d N)) : pinnedValue (0 : Config d N) e = 0 := by cases e <;> rfl
  simp [cleanEnergy, chordSquared, hp]

/-- Physical trial inequality, with the field energy at the pinned spin subtracted. -/
theorem ground_cleanEnergy_le_field_difference {J : ℝ} {g : Field d N} {U : Config d N}
    (hU : IsGroundState J g U) : cleanEnergy J U ≤ fieldPairing g U - fieldPairing g 0 := by
  have h := hU 0
  rw [hamiltonian, hamiltonian, cleanEnergy_zero] at h
  linarith

/-- Positive bonds (including the upper pins) and the extra lower pinned bonds.
On sites outside the lower face the gradient in the second slot is zero. -/
abbrev PinnedEdgeSlot (d N : ℕ) := Site d N × Fin d × Bool

/-- Discrete gradient, extended by zero outside the box. -/
def pinnedGradient (f : Site d N → ℝ) (e : PinnedEdgeSlot d N) : ℝ :=
  if e.2.2 then
    f e.1 - (nextSite e.1 e.2.1).elim 0 f
  else if (e.1 e.2.1).val = 0 then f e.1 else 0

/-- Euclidean spin displacement relative to the zero-angle exterior spin. -/
def spinDisplacement (U : Config d N) (x : Site d N) (k : Fin 2) : ℝ :=
  if k = 0 then (U x).cos - 1 else (U x).sin

theorem fieldPairing_sub_zero (g : Field d N) (U : Config d N) :
    fieldPairing g U - fieldPairing g 0 = ∑ x, ∑ k, g x k * spinDisplacement U x k := by
  simp only [fieldPairing, Pi.zero_apply, Real.Angle.cos_zero, Real.Angle.sin_zero, mul_one,
    mul_zero, add_zero, ← Finset.sum_sub_distrib, Fin.sum_univ_two, spinDisplacement]
  apply Finset.sum_congr rfl
  intro x _
  simp
  ring

/-- Pinned scalar gradients of the two spin coordinates reproduce the squared
physical chord on each bond, including both pinned bonds when `N=1`. -/
theorem cleanEnergy_eq_gradient_sum (J : ℝ) (U : Config d N) :
    cleanEnergy J U = J/2 * ∑ e : PinnedEdgeSlot d N, ∑ k : Fin 2,
      (pinnedGradient (fun x => spinDisplacement U x k) e)^2 := by
  unfold cleanEnergy
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  cases hp : nextSite x i <;> by_cases hl : (x i).val = 0 <;>
    simp [pinnedGradient, spinDisplacement, chordSquared, pinnedValue, hp, hl, Fin.sum_univ_two]
  all_goals ring

/-- Discrete divergence in weak form, tested on every scalar site function and
each independent field coordinate. -/
def HasPinnedDivergence (F : PinnedEdgeSlot d N → Fin 2 → ℝ) (g : Field d N) : Prop :=
  ∀ (f : Site d N → ℝ) (k : Fin 2),
    ∑ x, g x k * f x = ∑ e, F e k * pinnedGradient f e

def pinnedFlowEnergy (F : PinnedEdgeSlot d N → Fin 2 → ℝ) : ℝ := ∑ e, ∑ k, (F e k)^2

/-- The very same flow bounds the exchange energy of every ground state. -/
theorem ground_cleanEnergy_le_flow {J : ℝ} (hJ : 0 < J) {g : Field d N}
    (F : PinnedEdgeSlot d N → Fin 2 → ℝ) (hF : HasPinnedDivergence F g)
    (U : Config d N) (hU : IsGroundState J g U) :
    cleanEnergy J U ≤ (2 / J) * pinnedFlowEnergy F := by
  let D (e : PinnedEdgeSlot d N) (k : Fin 2) := pinnedGradient (fun x => spinDisplacement U x k) e
  have htrial := ground_cleanEnergy_le_field_difference hU
  rw [fieldPairing_sub_zero, Finset.sum_comm] at htrial
  have hid (k : Fin 2) := hF (fun x => spinDisplacement U x k) k
  simp_rw [hid] at htrial
  rw [Finset.sum_comm] at htrial
  have hE : cleanEnergy J U = J/2 * ∑ e, ∑ k, (D e k)^2 := cleanEnergy_eq_gradient_sum J U
  have hy (e : PinnedEdgeSlot d N) (k : Fin 2) :
      F e k * D e k ≤ (F e k)^2 / J + (J/4)*(D e k)^2 := by
    apply (mul_le_mul_iff_of_pos_right hJ).mp
    field_simp
    nlinarith [sq_nonneg (2*F e k - J*D e k)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun e _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun k _ => hy e k))
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hsum
  change cleanEnergy J U ≤ ∑ e, ∑ k, F e k * D e k at htrial
  change cleanEnergy J U ≤ (2/J) * ∑ e, ∑ k, (F e k)^2
  rw [show 2 / J * (∑ e, ∑ k, F e k ^ 2) = 2 * ((∑ e, ∑ k, F e k ^ 2) / J) by ring]
  linarith only [htrial.trans hsum, hE]

/-- Superpose scalar unit-source flows to obtain the two-coordinate flow for
the given realization of the field. For a Green kernel these columns are the
pinned gradients of its columns. -/
def inducedFlow (K : Site d N → PinnedEdgeSlot d N → ℝ) (g : Field d N)
    (e : PinnedEdgeSlot d N) (k : Fin 2) : ℝ := ∑ x, g x k * K x e

theorem inducedFlow_divergence (K : Site d N → PinnedEdgeSlot d N → ℝ)
    (hK : ∀ (x : Site d N) (f : Site d N → ℝ), ∑ e, K x e * pinnedGradient f e = f x)
    (g : Field d N) : HasPinnedDivergence (inducedFlow K g) g := by
  intro f k
  simp only [inducedFlow, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hK]

open MeasureTheory ProbabilityTheory

private theorem integral_field_coordinate {t : ℝ} (ht : 0 < t) (x : Site d N) (k : Fin 2) :
    (∫ g : Field d N, g x k ∂squareFieldLaw (Site d N) t) = 0 := by
  have hm := measurePreserving_fieldCoordinate (Site d N) ht x k
  have h := integral_id_fieldCoordinateLaw ht
  rw [← hm.map_eq, integral_map hm.aemeasurable (by fun_prop)] at h
  exact h

private theorem integral_field_product {t : ℝ} (ht : 0 < t) (x y : Site d N) (k : Fin 2) :
    (∫ g : Field d N, g x k * g y k ∂squareFieldLaw (Site d N) t) =
      if x = y then t^2 / 3 else 0 := by
  by_cases h : x = y
  · subst y
    have hm := measurePreserving_fieldCoordinate (Site d N) ht x k
    have hs := integral_sq_fieldCoordinateLaw ht
    rw [← hm.map_eq, integral_map hm.aemeasurable (by fun_prop)] at hs
    simpa [pow_two] using hs
  · have hi := ((iIndepFun_fieldSites (Site d N) ht).indepFun h).comp
      (measurable_pi_apply k) (measurable_pi_apply k)
    have hh := hi.integral_fun_mul_eq_mul_integral
      (measurePreserving_fieldCoordinate (Site d N) ht x k).measurable.aestronglyMeasurable
      (measurePreserving_fieldCoordinate (Site d N) ht y k).measurable.aestronglyMeasurable
    simpa [Function.comp_def, integral_field_coordinate ht, h] using hh

private theorem weighted_field_product_integrable {t : ℝ} (ht : 0 < t)
    (x y : Site d N) (k : Fin 2) (a : ℝ) :
    Integrable (fun g : Field d N => a*(g x k*g y k)) (squareFieldLaw (Site d N) t) := by
  letI := isProbabilityMeasure_squareFieldLaw (Site d N) ht
  apply Integrable.const_mul
  apply Integrable.of_bound (by fun_prop) (t*t)
  filter_upwards [ae_field_in_square (Site d N) ht] with g hg
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_le.mpr (hg x k)) (abs_le.mpr (hg y k)) (abs_nonneg _) ht.le

private theorem flow_coordinate_sq (K : Site d N → PinnedEdgeSlot d N → ℝ) (e : PinnedEdgeSlot d N)
    (k : Fin 2) (g : Field d N) :
    inducedFlow K g e k ^ 2 = ∑ x, ∑ y, (K x e*K y e)*(g x k*g y k) := by
  simp only [inducedFlow, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- The exact expected quadratic cost of a linear flow for the physical
square-uniform field, using scalar variance `t²/3` and both coordinates. -/
theorem integral_inducedFlow_energy (K : Site d N → PinnedEdgeSlot d N → ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ g : Field d N, pinnedFlowEnergy (inducedFlow K g) ∂squareFieldLaw (Site d N) t) =
      (2*t^2/3) * ∑ x, ∑ e, (K x e)^2 := by
  classical
  have hi (e : PinnedEdgeSlot d N) (k : Fin 2) (x y : Site d N) :=
    weighted_field_product_integrable ht x y k (K x e*K y e)
  simp only [pinnedFlowEnergy, flow_coordinate_sq]
  rw [integral_finset_sum _ (fun e _ => integrable_finset_sum _ (fun k _ =>
    integrable_finset_sum _ (fun x _ => integrable_finset_sum _ (fun y _ => hi e k x y))))]
  simp_rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun x _ =>
    integrable_finset_sum _ (fun y _ => hi _ k x y))),
    integral_finset_sum _ (fun x _ => integrable_finset_sum _ (fun y _ => hi _ _ x y)),
    integral_finset_sum _ (fun y _ => hi _ _ _ y), integral_const_mul, integral_field_product ht]
  simp [mul_ite, ← pow_two, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring_nf
  simp only [← Finset.sum_mul]
  ring

/-- Given scalar unit-source flows with squared energy at most `B` per column,
the displayed majorant bounds *all* minimizers at once. Its expectation per
site is at most `4 B t²/(3 J)`. For gradients of Dirichlet Green columns the
column energy equals `G_N(x,x)` by the unit-source identity tested at the
column potential, so uniformity requires `sup_{N,x} G_N(x,x) ≤ B`. -/
theorem ground_exchange_majorant_of_unit_flows {J t B : ℝ} (hJ : 0 < J) (ht : 0 < t)
    (K : Site d N → PinnedEdgeSlot d N → ℝ)
    (hK : ∀ (x : Site d N) (f : Site d N → ℝ), ∑ e, K x e * pinnedGradient f e = f x)
    (hdiag : ∀ x, ∑ e, (K x e)^2 ≤ B) :
    (∀ (g : Field d N) (U : Config d N), IsGroundState J g U →
      cleanEnergy J U ≤ (2/J) * pinnedFlowEnergy (inducedFlow K g)) ∧
    (∫ g : Field d N, (2/J) * pinnedFlowEnergy (inducedFlow K g) ∂squareFieldLaw (Site d N) t) ≤
      (4*B*t^2/(3*J)) * (N : ℝ)^d := by
  constructor
  · exact fun g U => ground_cleanEnergy_le_flow hJ _ (inducedFlow_divergence K hK g) U
  · rw [integral_const_mul, integral_inducedFlow_energy K ht]
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hdiag x)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
    have hc : Fintype.card (Site d N) = N^d := by simp [Site]
    rw [hc, Nat.cast_pow] at hb
    calc
      _ ≤ (2/J) * ((2*t^2/3) * ((N : ℝ)^d * B)) := by gcongr
      _ = _ := by ring

/-- The weak Dirichlet Green equation and an upper bound on the Green diagonal
are sufficient. The constant is uniform in the box size whenever `B` is. -/
theorem ground_exchange_majorant_of_green {J t B : ℝ} (hJ : 0 < J) (ht : 0 < t)
    (G : Site d N → Site d N → ℝ)
    (hG : ∀ (x : Site d N) (f : Site d N → ℝ),
      ∑ e, pinnedGradient (G x) e * pinnedGradient f e = f x)
    (hdiag : ∀ x, G x x ≤ B) :
    let M := fun g : Field d N => (2/J) * pinnedFlowEnergy (inducedFlow (fun x => pinnedGradient (G x)) g)
    (∀ (g : Field d N) (U : Config d N), IsGroundState J g U → cleanEnergy J U ≤ M g) ∧
      (∫ g, M g ∂squareFieldLaw (Site d N) t) ≤ (4*B*t^2/(3*J)) * (N : ℝ)^d := by
  apply ground_exchange_majorant_of_unit_flows hJ ht _ hG
  intro x
  simpa only [pow_two] using (hG x (G x)).le.trans (hdiag x)

end RFHeisenberg
