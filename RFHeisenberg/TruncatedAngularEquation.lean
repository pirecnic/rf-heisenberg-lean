import RFHeisenberg.PhysicalTorqueRemainder
import Mathlib.RingTheory.AdjoinRoot

/-! # The solved stationary equation in the truncated polynomial ring

Equality in the quotient is coefficientwise equality in degrees zero
through four. This allows differentiation in an external parameter while
keeping the source-strength variable formal.
-/

namespace RFHeisenberg
open Matrix Polynomial AdjoinRoot
open scoped Matrix
noncomputable section

abbrev FourthJetRing := AdjoinRoot ((X:ℝ[X])^5)
def jet4 : ℝ[X] →+* FourthJetRing := AdjoinRoot.mk ((X:ℝ[X])^5)

theorem jet4_ext (p q : ℝ[X]) : jet4 p=jet4 q ↔ ∀ i<5, p.coeff i=q.coeff i := by
  change AdjoinRoot.mk ((X:ℝ[X])^5) p=AdjoinRoot.mk _ q ↔ _
  rw [AdjoinRoot.mk_eq_mk,Polynomial.X_pow_dvd_iff]
  simp only [coeff_sub,sub_eq_zero]

theorem jet4_X_nilpotent : (jet4 X)^5=0 := by
  rw [← map_pow]; exact AdjoinRoot.mk_self

theorem jet4_const (a : ℝ) : jet4 (C a) = algebraMap ℝ FourthJetRing a := rfl

theorem jet4_source_equation {d N : ℕ} (hd : 0<d) (ξ : Field d N) {μ : ℝ} (hp : 0<μ)
    (s : ℝ) (x : Site d N) :
    jet4 (fourthAngleTorqueJet ξ μ s (pinnedAngularJet ξ μ s) (centeredAngularFourth ξ μ s) x) =
      (jet4 X)^4 * algebraMap ℝ FourthJetRing (meanFourthTorque μ s x) := by
  have h0 := (Polynomial.X_pow_dvd_iff.mpr (torqueTailPolynomial_low hd ξ hp s x))
  have h := AdjoinRoot.mk_eq_zero.mpr h0
  change jet4 (torqueTailPolynomial ξ μ s x)=0 at h
  rw [torqueTailPolynomial,map_sub,sub_eq_zero] at h
  rw [h,← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,jet4_const,mul_comm]

theorem jet4_differentiate (P Q : ℝ → ℝ[X]) (dP dQ : ℝ[X]) (t : ℝ)
    (hp : ∀ i<5, HasDerivAt (fun r => (P r).coeff i) (dP.coeff i) t)
    (hq : ∀ i<5, HasDerivAt (fun r => (Q r).coeff i) (dQ.coeff i) t)
    (h : ∀ r, jet4 (P r)=jet4 (Q r)) : jet4 dP=jet4 dQ := by
  apply (jet4_ext ..).mpr
  intro i hi
  have e : (fun r => (P r).coeff i) = fun r => (Q r).coeff i :=
    funext (fun r => (jet4_ext ..).mp (h r) i hi)
  have h1 := hp i hi
  rw [e] at h1
  exact h1.unique (hq i hi)

/-- A family of polynomials with the displayed derivatives of its low
coefficients. The two product rules coincide in the quotient. -/
def HasJetDerivAt (P : ℝ → ℝ[X]) (dP : ℝ[X]) (t : ℝ) : Prop :=
  ∀ i<5, HasDerivAt (fun r => (P r).coeff i) (dP.coeff i) t

theorem HasJetDerivAt.add {P Q : ℝ → ℝ[X]} {dP dQ : ℝ[X]} {t : ℝ}
    (hP : HasJetDerivAt P dP t) (hQ : HasJetDerivAt Q dQ t) :
    HasJetDerivAt (fun r => P r+Q r) (dP+dQ) t := by
  intro i hi
  simpa only [coeff_add,Pi.add_apply] using (hP i hi).add (hQ i hi)

theorem HasJetDerivAt.sub {P Q : ℝ → ℝ[X]} {dP dQ : ℝ[X]} {t : ℝ}
    (hP : HasJetDerivAt P dP t) (hQ : HasJetDerivAt Q dQ t) :
    HasJetDerivAt (fun r => P r-Q r) (dP-dQ) t := by
  intro i hi
  simpa only [coeff_sub,Pi.sub_apply] using (hP i hi).sub (hQ i hi)

theorem HasJetDerivAt.mul {P Q : ℝ → ℝ[X]} {dP dQ : ℝ[X]} {t : ℝ}
    (hP : HasJetDerivAt P dP t) (hQ : HasJetDerivAt Q dQ t) :
    HasJetDerivAt (fun r => P r*Q r) (dP*Q t+P t*dQ) t := by
  intro i hi
  simp only [coeff_add,coeff_mul,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro e he
  have h := Finset.mem_antidiagonal.mp he
  exact (hP e.1 (by omega)).mul (hQ e.2 (by omega))

theorem hasJetDerivAt_const (p : ℝ[X]) (t : ℝ) : HasJetDerivAt (fun _ => p) 0 t := by
  intro i _; simpa using hasDerivAt_const t (p.coeff i)

theorem hasJetDerivAt_monomial {c : ℝ → ℝ} {v t : ℝ} (hc : HasDerivAt c v t) (k : ℕ) :
    HasJetDerivAt (fun r => monomial k (c r)) (monomial k v) t := by
  intro i _
  by_cases h : k=i
  · simpa [coeff_monomial,h] using hc
  · simpa [coeff_monomial,h] using hasDerivAt_const t (0:ℝ)

theorem HasJetDerivAt.congr_value {P : ℝ → ℝ[X]} {p q : ℝ[X]} {t : ℝ}
    (hP : HasJetDerivAt P p t) (he : p=q) : HasJetDerivAt P q t := he ▸ hP

theorem HasJetDerivAt.pow {P : ℝ → ℝ[X]} {p : ℝ[X]} {t : ℝ}
    (hP : HasJetDerivAt P p t) (n : ℕ) :
    HasJetDerivAt (fun r => (P r)^n) (n*(P t)^(n-1)*p) t := by
  induction n with
  | zero => simpa using hasJetDerivAt_const (1:ℝ[X]) t
  | succ n ih =>
    simp only [pow_succ, Nat.add_one_sub_one]
    apply (ih.mul hP).congr_value
    cases n <;> simp [pow_succ] <;> ring

theorem hasJetDerivAt_sum {ι : Type*} [Fintype ι] (P : ι → ℝ → ℝ[X]) (p : ι → ℝ[X])
    (t : ℝ) (h : ∀ i, HasJetDerivAt (P i) (p i) t) :
    HasJetDerivAt (fun r => ∑ i, P i r) (∑ i, p i) t := by
  intro k hk
  simp only [finset_sum_coeff]
  exact HasDerivAt.fun_sum (fun i _ => h i k hk)

theorem hasJetDerivAt_C {c : ℝ → ℝ} {v t : ℝ} (hc : HasDerivAt c v t) :
    HasJetDerivAt (fun r => C (c r)) (C v) t := by
  simpa only [monomial_zero_left] using hasJetDerivAt_monomial hc 0

end
end RFHeisenberg
