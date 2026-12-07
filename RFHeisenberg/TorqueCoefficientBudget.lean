import RFHeisenberg.PhysicalTorqueRemainder

/-! Bounds on all Taylor coefficients of the true torque polynomial.
The bound at a site involves its four local angle coefficients and the
four differences on incident physical bonds. -/
namespace RFHeisenberg
open Polynomial Real
noncomputable section
variable {d N : ℕ}

theorem polynomialAbsMass_nonneg (p : ℝ[X]) : 0 ≤ polynomialAbsMass p :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

private theorem mass_over {p : ℝ[X]} {s : Finset ℕ} (h : p.support ⊆ s) :
    polynomialAbsMass p = ∑ i ∈ s, |p.coeff i| := by
  apply Finset.sum_subset h
  intro i _ hi
  simp [Polynomial.notMem_support_iff.mp hi]

theorem polynomialAbsMass_add (p q : ℝ[X]) : polynomialAbsMass (p+q) ≤ polynomialAbsMass p+polynomialAbsMass q := by
  classical
  rw [mass_over (s:=p.support ∪ q.support) support_add,
    mass_over (p:=p) Finset.subset_union_left,mass_over (p:=q) Finset.subset_union_right,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => by rw [coeff_add];exact abs_add_le ..)

theorem polynomialAbsMass_neg (p : ℝ[X]) : polynomialAbsMass (-p)=polynomialAbsMass p := by
  simp [polynomialAbsMass]

theorem polynomialAbsMass_sub (p q : ℝ[X]) : polynomialAbsMass (p-q) ≤ polynomialAbsMass p+polynomialAbsMass q := by
  simpa only [sub_eq_add_neg,polynomialAbsMass_neg] using polynomialAbsMass_add p (-q)

theorem polynomialAbsMass_monomial (i : ℕ) (a : ℝ) : polynomialAbsMass (monomial i a)=|a| := by
  rw [mass_over (support_monomial' i a)];simp

theorem polynomialAbsMass_sum {α : Type*} (s : Finset α) (p : α → ℝ[X]) :
    polynomialAbsMass (∑ i ∈ s, p i) ≤ ∑ i ∈ s, polynomialAbsMass (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomialAbsMass]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (polynomialAbsMass_add ..).trans (add_le_add_left ih _)

theorem polynomialAbsMass_mul (p q : ℝ[X]) : polynomialAbsMass (p*q) ≤ polynomialAbsMass p*polynomialAbsMass q := by
  have he : p*q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i+j) (p.coeff i*q.coeff j) := by
    simp only [← monomial_mul_monomial,←Finset.mul_sum,←Finset.sum_mul]
    exact congrArg₂ (·*·) (sum_monomial_eq p).symm (sum_monomial_eq q).symm
  rw [he]
  apply (polynomialAbsMass_sum ..).trans
  apply (Finset.sum_le_sum (fun i (_ : i∈p.support) =>
    polynomialAbsMass_sum q.support (fun j => monomial (i+j) (p.coeff i*q.coeff j)))).trans
  simp only [polynomialAbsMass_monomial,abs_mul]
  unfold polynomialAbsMass
  exact le_of_eq (by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i hi; rw [Finset.mul_sum])

theorem polynomialAbsMass_pow (p : ℝ[X]) (k : ℕ) : polynomialAbsMass (p^k) ≤ polynomialAbsMass p^k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact (polynomialAbsMass_monomial 0 1).le.trans (by norm_num)
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (polynomialAbsMass_mul ..).trans (mul_le_mul_of_nonneg_right ih (polynomialAbsMass_nonneg p))

def localJetSize (u v w q : ℝ) := |u|+|v|+|w|+|q|

private theorem jet_bound (u v w q : ℝ) : polynomialAbsMass (jetPolynomial u v w+monomial 4 q) ≤
    localJetSize u v w q := by
  unfold jetPolynomial localJetSize
  have h₁ := polynomialAbsMass_add (monomial 1 u) (monomial 2 v)
  have h₂ := polynomialAbsMass_add (monomial 1 u+monomial 2 v) (monomial 3 w)
  have h₃ := polynomialAbsMass_add (monomial 1 u+monomial 2 v+monomial 3 w) (monomial 4 q)
  simp only [polynomialAbsMass_monomial] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

private theorem mass_C_mul (a : ℝ) (p : ℝ[X]) :
    polynomialAbsMass (C a*p) ≤ |a| * polynomialAbsMass p := by
  simpa only [←monomial_zero_left,polynomialAbsMass_monomial] using polynomialAbsMass_mul (C a) p

def jetSineBudget (b : ℝ) := b+b^3/6
def jetFieldBudget (a f b : ℝ) := |a| + |f| * b + |a| /2*b^2 + |f| /6*b^3

private theorem sine_budget {p : ℝ[X]} {b : ℝ} (hp : polynomialAbsMass p ≤ b) :
    polynomialAbsMass (p-C (1/6:ℝ)*p^3) ≤ jetSineBudget b := by
  have h := (polynomialAbsMass_pow p 3).trans (pow_le_pow_left₀ (polynomialAbsMass_nonneg _) hp 3)
  have H := polynomialAbsMass_sub p (C (1/6:ℝ)*p^3)
  have h₁ := mass_C_mul (1/6:ℝ) (p^3)
  norm_num at h₁
  unfold jetSineBudget
  linarith only [hp,H,h₁,h]

private theorem field_budget (f a : ℝ) {p : ℝ[X]} {b : ℝ} (hp : polynomialAbsMass p ≤ b) :
    polynomialAbsMass (monomial 1 1*(C a-C f*p-C (a/2)*p^2+C (f/6)*p^3)) ≤ jetFieldBudget a f b := by
  let P := C a-C f*p
  let Q := P-C (a/2)*p^2
  let H := Q+C (f/6)*p^3
  have h0 := polynomialAbsMass_mul (monomial 1 (1:ℝ)) H
  have h1 := polynomialAbsMass_add Q (C (f/6)*p^3)
  have h2 := polynomialAbsMass_sub P (C (a/2)*p^2)
  have h3 := polynomialAbsMass_sub (C a) (C f*p)
  have hc : polynomialAbsMass (C a)=|a| := by simpa only [monomial_zero_left] using polynomialAbsMass_monomial 0 a
  have l₁ := (mass_C_mul f p).trans (mul_le_mul_of_nonneg_left hp (abs_nonneg f))
  have l₂ := (mass_C_mul (a/2) (p^2)).trans (mul_le_mul_of_nonneg_left
    ((polynomialAbsMass_pow p 2).trans (pow_le_pow_left₀ (polynomialAbsMass_nonneg _) hp 2)) (abs_nonneg _))
  have l₃ := (mass_C_mul (f/6) (p^3)).trans (mul_le_mul_of_nonneg_left
    ((polynomialAbsMass_pow p 3).trans (pow_le_pow_left₀ (polynomialAbsMass_nonneg _) hp 3)) (abs_nonneg _))
  norm_num only [polynomialAbsMass_monomial,abs_one,one_mul] at h0
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at l₂
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<6)] at l₃
  rw [hc] at h3
  change polynomialAbsMass (monomial 1 1*H) ≤ _
  dsimp only [jetFieldBudget]
  change polynomialAbsMass P ≤ _ at h3
  change polynomialAbsMass Q ≤ _ at h2
  change polynomialAbsMass H ≤ _ at h1
  linarith only [h0,h1,h2,h3,l₁,l₂,l₃]

def torqueCoefficientBudget (g : Field d N) (μ s : ℝ) (x : Site d N) :=
  let h := pinnedAngularJet g μ s
  let q := centeredAngularFourth g μ s
  let b := localJetSize (h.first x) (h.second x) (h.third x) (q x)
  let e := fun j => localJetSize (pinnedGradient h.first j) (pinnedGradient h.second j)
    (pinnedGradient h.third j) (pinnedGradient q j)
  (∑ j, |pinnedIncidence d N j x| * jetSineBudget (e j)) +
    μ^2*jetSineBudget b+jetFieldBudget (transverse g s x) (longitudinal g s x) b

theorem fourthTorquePolynomial_budget (g : Field d N) (μ s : ℝ) (x : Site d N) :
    polynomialAbsMass (fourthAngleTorqueJet g μ s (pinnedAngularJet g μ s)
      (centeredAngularFourth g μ s) x) ≤ torqueCoefficientBudget g μ s x := by
  let h := pinnedAngularJet g μ s
  let q := centeredAngularFourth g μ s
  let p := jetPolynomial (h.first x) (h.second x) (h.third x)+monomial 4 (q x)
  let e := fun j => jetPolynomial (pinnedGradient h.first j) (pinnedGradient h.second j) (pinnedGradient h.third j)+
    monomial 4 (pinnedGradient q j)
  let S := fun p : ℝ[X] => p-C (1/6:ℝ)*p^3
  let a := transverse g s x
  let f := longitudinal g s x
  let F := monomial 1 1*(C a-C f*p-C (a/2)*p^2+C (f/6)*p^3)
  let B := ∑ j, C (pinnedIncidence d N j x)*S (e j)
  have hB := polynomialAbsMass_sum Finset.univ (fun j => C (pinnedIncidence d N j x)*S (e j))
  have he (j) := (mass_C_mul (pinnedIncidence d N j x) (S (e j))).trans
    (mul_le_mul_of_nonneg_left (sine_budget (jet_bound ..)) (abs_nonneg _))
  have h₂ := polynomialAbsMass_sub (B+C (μ^2)*S p) F
  have h₃ := polynomialAbsMass_add B (C (μ^2)*S p)
  have hm := (mass_C_mul (μ^2) (S p)).trans (mul_le_mul_of_nonneg_left (sine_budget (jet_bound ..)) (abs_nonneg _))
  rw [abs_of_nonneg (sq_nonneg μ)] at hm
  have hF := field_budget f a (jet_bound (h.first x) (h.second x) (h.third x) (q x))
  change polynomialAbsMass F ≤ _ at hF
  have hb := hB.trans (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => he j))
  change polynomialAbsMass B ≤ _ at hb
  change polynomialAbsMass (B+C (μ^2)*S p-F) ≤ _
  unfold torqueCoefficientBudget
  linarith only [h₂,h₃,hm,hF,hb]

theorem polynomialAbsMass_erase (p : ℝ[X]) (k : ℕ) :
    polynomialAbsMass (p-monomial k (p.coeff k)) ≤ polynomialAbsMass p := by
  let q := p-monomial k (p.coeff k)
  have hs : q.support ⊆ p.support := by
    intro i hi
    by_contra! hh
    have hi' := Polynomial.mem_support_iff.mp hi
    by_cases hik : k=i <;> simp [q,coeff_monomial,hik,Polynomial.notMem_support_iff.mp hh] at hi'
  rw [mass_over hs]
  unfold polynomialAbsMass
  apply Finset.sum_le_sum
  intro i hi
  change |(p-monomial k (p.coeff k)).coeff i| ≤ |p.coeff i|
  by_cases hik : k=i
  · subst i;simp [coeff_monomial]
  · simp [coeff_monomial,hik]

theorem torqueTailPolynomial_budget (hd : 0<d) (g : Field d N) (μ s : ℝ) (x : Site d N) :
    polynomialAbsMass (torqueTailPolynomial g μ s x) ≤ torqueCoefficientBudget g μ s x := by
  unfold torqueTailPolynomial
  rw [←fourthAngleTorqueJet_centered hd g μ s x]
  exact (polynomialAbsMass_erase _ 4).trans (fourthTorquePolynomial_budget ..)

theorem meanFourthTorque_sample_bound (hd : 0<d) (g : Field d N) (μ s : ℝ) (x : Site d N) :
    |meanFourthTorque μ s x| ≤ torqueCoefficientBudget g μ s x := by
  let p := fourthAngleTorqueJet g μ s (pinnedAngularJet g μ s) (centeredAngularFourth g μ s) x
  rw [←fourthAngleTorqueJet_centered hd g μ s x]
  change |p.coeff 4|≤_
  apply le_trans _ (fourthTorquePolynomial_budget g μ s x)
  by_cases h : 4∈p.support
  · exact Finset.single_le_sum (fun i _ => abs_nonneg (p.coeff i)) h
  · rw [Polynomial.notMem_support_iff.mp h,abs_zero]
    exact polynomialAbsMass_nonneg _

end
end RFHeisenberg
