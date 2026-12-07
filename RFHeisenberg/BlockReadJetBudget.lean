import RFHeisenberg.BlockDiagonalExpansion
import RFHeisenberg.PhysicalAngularCutoffTail
import RFHeisenberg.TorqueNeighborhood

/-! A uniform angular majorant of the four finite-read diagonal-energy
coefficients for the square law. -/
namespace RFHeisenberg
noncomputable section
open Real MeasureTheory Filter
variable {d N : ℕ}

theorem readJetSize_majorized :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {d N : ℕ}, 5 ≤ d → ∀ (μ s : ℝ) (r : ℕ) (x : Site d N) (g : Field d N),
      localJetSize (blockReadJet 1 μ r g s x) (blockReadJet 2 μ r g s x)
        (blockReadJet 3 μ r g s x) (blockReadJet 4 μ r g s x) ≤ localAngleBudget A μ r x g := by
  obtain ⟨A,hA,H⟩ := siteJet_bound
  refine ⟨A,hA,?_⟩
  intro d N hd μ s r x g
  let ν := squareFieldLaw (Site d N) 1
  let F (i : ℕ) (h : Field d N) := physicalResponseOfOrder (readBallField x r g h) μ s i x
  let B (h : Field d N) := rawAngleBudget A μ x (readBallField x r g h)
  have hr : Continuous (readBallField x r g) := by
    apply continuous_pi
    intro y;by_cases hy : responseRadius x y ≤ r <;> simp [readBallField,hy,continuous_const,continuous_apply]
  have hc (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 4) : Continuous (F i) := by
    rcases (show (i=1 ∨ i=2) ∨ i=3 ∨ i=4 by omega) with hi|hi
    · exact (lowResponse_field_cont hd hi μ s x).comp hr
    · exact (fixedResponse_continuous hi μ s x).comp hr
  have hi (i : ℕ) (h : 1 ≤ i ∧ i ≤ 4) : Integrable (fun z => |F i z|) ν :=
    integrable_continuous_square (by norm_num) (hc i h).abs
  have h1 := hi 1 (by decide)
  have h2 := hi 2 (by decide)
  have h3 := hi 3 (by decide)
  have h4 := hi 4 (by decide)
  have hb : Integrable B ν := integrable_continuous_square (by norm_num) ((rawAngleBudget_continuous hd A μ x).comp hr)
  have bounds (j : ℕ) : |blockReadJet j μ r g s x| ≤ ∫ h, |F j h| ∂ν := by
    exact abs_integral_le_integral_abs
  have Hs : (∫ h, localJetSize (F 1 h) (F 2 h) (F 3 h) (F 4 h) ∂ν) ≤ ∫ h, B h ∂ν :=
    integral_mono (((h1.add h2).add h3).add h4) hb (fun h => H (readBallField x r g h) μ s x)
  have eq : (∫ h, localJetSize (F 1 h) (F 2 h) (F 3 h) (F 4 h) ∂ν) =
      (((∫ h, |F 1 h| ∂ν)+(∫ h, |F 2 h| ∂ν))+(∫ h, |F 3 h| ∂ν))+(∫ h, |F 4 h| ∂ν) := by
    calc
      _ = _ := integral_add ((h1.add h2).add h3) h4
      _ = _ := congrArg (·+(∫ h, |F 4 h| ∂ν)) (integral_add (h1.add h2) h3)
      _ = _ := congrArg (fun c => c+(∫ h, |F 3 h| ∂ν)+(∫ h, |F 4 h| ∂ν)) (integral_add h1 h2)
  rw [eq] at Hs
  exact (add_le_add (add_le_add (add_le_add (bounds 1) (bounds 2)) (bounds 3)) (bounds 4)).trans Hs

private theorem diagonalJet_mass (u v w z : ℝ) : polynomialAbsMass (diagonalJet u v w z) ≤ localJetSize u v w z := by
  unfold diagonalJet jetPolynomial localJetSize
  exact (polynomialAbsMass_add ..).trans (add_le_add
    ((polynomialAbsMass_add ..).trans (add_le_add
      ((polynomialAbsMass_add ..).trans (add_le_add (polynomialAbsMass_monomial ..).le
        (polynomialAbsMass_monomial ..).le)) (polynomialAbsMass_monomial ..).le))
    (polynomialAbsMass_monomial ..).le)

private theorem diagonal_const_mass (a : ℝ) : polynomialAbsMass (Polynomial.C a)=|a| := by
  simpa only [Polynomial.monomial_zero_left] using polynomialAbsMass_monomial 0 a

private theorem diagonal_power_bound (u : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    let p := diagonalJet (u 1) (u 2) (u 3) (u 4)
    let K := localJetSize (u 1) (u 2) (u 3) (u 4)
    polynomialAbsMass (Polynomial.C c*p^j) ≤ |c| *K^j := by
  intro p K
  exact (polynomialAbsMass_mul ..).trans (mul_le_mul (diagonal_const_mass _).le
    ((polynomialAbsMass_pow p j).trans (pow_le_pow_left₀ (polynomialAbsMass_nonneg _) (diagonalJet_mass ..) _))
    (polynomialAbsMass_nonneg _) (abs_nonneg _))

theorem readBondTaylorBudget_le (u : ℕ → ℝ) (K : ℝ) (hK : localJetSize (u 1) (u 2) (u 3) (u 4) ≤ K) :
    readBondTaylorBudget u ≤ 4*(1+K)^6 := by
  let b := localJetSize (u 1) (u 2) (u 3) (u 4)
  let p := diagonalJet (u 1) (u 2) (u 3) (u 4)
  have hb : 0 ≤ b := by dsimp [b,localJetSize];positivity
  have hk : 1 ≤ 1+K := by linarith
  have power (i : ℕ) (hi : i ≤ 6) : b^i ≤ (1+K)^6 :=
    (pow_le_pow_left₀ hb (by linarith) i).trans (pow_le_pow_right₀ hk hi)
  have hm := polynomialAbsMass_sub (Polynomial.C (1/2:ℝ)*p^2) (Polynomial.C (1/24:ℝ)*p^4)
  have h₂ := diagonal_power_bound u (1/2:ℝ) 2
  have h₄ := diagonal_power_bound u (1/24:ℝ) 4
  change polynomialAbsMass (Polynomial.C (1/2:ℝ)*p^2) ≤ _ * b^2 at h₂
  change polynomialAbsMass (Polynomial.C (1/24:ℝ)*p^4) ≤ _ * b^4 at h₄
  norm_num at h₂ h₄
  change 3*b^6+polynomialAbsMass (Polynomial.C (1/2:ℝ)*p^2-Polynomial.C (1/24:ℝ)*p^4) ≤ _
  linarith only [power 2 (by decide),power 4 (by decide),power 6 (by decide),h₂,h₄,hm,pow_nonneg (by linarith : 0≤1+K) 6]

theorem readSiteTaylorBudget_le (u : ℕ → ℝ) (f a K : ℝ)
    (hK : localJetSize (u 1) (u 2) (u 3) (u 4) ≤ K) :
    readSiteTaylorBudget f a u ≤ 6*(|f|+|a|)*(1+K)^5 := by
  let b := localJetSize (u 1) (u 2) (u 3) (u 4)
  let p := diagonalJet (u 1) (u 2) (u 3) (u 4)
  let C := Polynomial.C (R:=ℝ)
  let D := C (-f)+C (-a)*p
  let E := D+C (f/2)*p^2
  let F := E+C (a/6)*p^3
  have hb : 0 ≤ b := by dsimp [b,localJetSize];positivity
  have hk : 1 ≤ 1+K := by linarith
  have power (i : ℕ) (hi : i ≤ 5) : b^i ≤ (1+K)^5 :=
    (pow_le_pow_left₀ hb (by linarith) i).trans (pow_le_pow_right₀ hk hi)
  have h₁ : polynomialAbsMass (C (-a)*p) ≤ |a| * b := by simpa [C] using diagonal_power_bound u (-a) 1
  have h₂ : polynomialAbsMass (C (f/2)*p^2) ≤ |f|/2*b^2 := by simpa [C,abs_div] using diagonal_power_bound u (f/2) 2
  have h₃ : polynomialAbsMass (C (a/6)*p^3) ≤ |a|/6*b^3 := by simpa [C,abs_div] using diagonal_power_bound u (a/6) 3
  have hD : polynomialAbsMass D ≤ |f|+polynomialAbsMass (C (-a)*p) := by
    simpa only [D,C,diagonal_const_mass,abs_neg] using polynomialAbsMass_add (C (-f)) (C (-a)*p)
  have hE : polynomialAbsMass E ≤ polynomialAbsMass D+polynomialAbsMass (C (f/2)*p^2) := polynomialAbsMass_add .. 
  have hF : polynomialAbsMass F ≤ polynomialAbsMass E+polynomialAbsMass (C (a/6)*p^3) := polynomialAbsMass_add ..
  have hX : polynomialAbsMass (Polynomial.X*F) ≤ polynomialAbsMass F := by
    simpa only [←Polynomial.monomial_one_one_eq_X,polynomialAbsMass_monomial,abs_one,one_mul] using
      polynomialAbsMass_mul (Polynomial.X) F
  have Hf i (hi : i≤5) := mul_le_mul_of_nonneg_left (power i hi) (abs_nonneg f)
  have Ha i (hi : i≤5) := mul_le_mul_of_nonneg_left (power i hi) (abs_nonneg a)
  change 3*|f| *b^4+3*|a| *b^5+polynomialAbsMass (Polynomial.X*F) ≤ _
  nlinarith only [hD,hE,hF,hX,h₁,h₂,h₃,Hf 0 (by decide),Ha 1 (by decide),Hf 2 (by decide),Ha 3 (by decide),
    Hf 4 (by decide),Ha 5 (by decide),mul_nonneg (abs_nonneg f) (pow_nonneg (by linarith : 0≤1+K) 5),
    mul_nonneg (abs_nonneg a) (pow_nonneg (by linarith : 0≤1+K) 5)]

private theorem weighted_read_budget (d : ℕ) (hd : 5 ≤ d) {A : ℝ} (hA : 0 ≤ A) (v : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N → ∀ (r : ℕ) (w : Site d N → ℝ),
      (∀ x, 0 ≤ w x) → (∑ x,w x) ≤ 2 →
      (∫ g, (24*(1+∑ x,w x*localAngleBudget A μ r x g)^6)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ C := by
  let n := 2*v+2
  let q := 6*n
  have hq : 0 < q := by dsimp [n,q];omega
  have hq' : q=2*(6*v+5)+2 := by dsimp [n,q];omega
  obtain ⟨b,hb,H⟩ := localAngleBudget_moment d hd hA (6*v+5)
  let c := max 1 b
  have hc : 1 ≤ c := le_max_left ..
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hbc : b ≤ c^q := (le_max_right 1 b).trans (by simpa only [pow_one] using pow_le_pow_right₀ hc hq)
  refine ⟨24^n*(2^q*(1+(2*c)^q)),by positivity,?_⟩
  intro N μ hm hμ hN r w hw htot
  let ν := squareFieldLaw (Site d N) 1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  let B (x : Site d N) := localAngleBudget A μ r x
  let F (g : Field d N) := ∑ x,w x*B x g
  have hB (x : Site d N) : Continuous (B x) := readBall_mean_continuous x r _ (rawAngleBudget_continuous hd A μ x)
  have hB₀ x g : 0 ≤ B x g := integral_nonneg fun _ => rawAngleBudget_nonneg hA ..
  have hF : Continuous F := continuous_finset_sum _ fun x _ => continuous_const.mul (hB x)
  have hF₀ g : 0 ≤ F g := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (hB₀ x g)
  have hs := moment_sum_le ν q hq (fun x g => w x*B x g) (fun x => w x*c) (fun x => mul_nonneg (hw x) hc₀)
    (fun x g => mul_nonneg (hw x) (hB₀ x g))
    (fun x => integrable_continuous_square (by norm_num) ((continuous_const.mul (hB x)).pow q))
    (fun x => by
      simp only [mul_pow,integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hw x) q)
      exact (by rw [hq'];exact H hm hμ hN r x : (∫ g, (B x g)^q ∂ν) ≤ b).trans hbc)
  rw [←Finset.sum_mul] at hs
  have hIF : (∫ g,(F g)^q ∂ν) ≤ (2*c)^q := hs.trans
    (pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun x _ => hw x) hc₀) (mul_le_mul_of_nonneg_right htot hc₀) q)
  have hI : (∫ g,(1+F g)^q ∂ν) ≤ 2^q*(1+(2*c)^q) := by
    rw [hq'] at hIF ⊢
    exact budget_sum_moment (6*v+5) (by norm_num : (0:ℝ)≤1) (by positivity)
      (fun _ => zero_le_one) hF₀ (integrable_const _) (integrable_continuous_square (by norm_num) (hF.pow _))
      (by simp) hIF
  change (∫ g, (24*(1+F g)^6)^n ∂ν) ≤ _
  simp only [mul_pow,integral_const_mul,←pow_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_pow] using hI) (by positivity)

private theorem square_rotated_bound (g : Field d N) (x : Site d N) (s : ℝ) (hg : ∀ i, |g x i|≤1) :
    |longitudinal g s x| + |transverse g s x| ≤ 4 := by
  have term {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
    rw [abs_mul];simpa using mul_le_mul ha hb (abs_nonneg _) zero_le_one
  have h₁ := abs_add_le (g x 0*cos s) (g x 1*sin s)
  have h₂ := abs_add_le (-(g x 0)*sin s) (g x 1*cos s)
  dsimp [longitudinal,transverse]
  linarith only [h₁,h₂,term (hg 0) (abs_cos_le_one s),term (hg 1) (abs_sin_le_one s),
    term (a:= -(g x 0)) (by simpa using hg 0) (abs_sin_le_one s),term (hg 1) (abs_cos_le_one s)]

/-- The same constant bounds every fixed even moment of each of the two
angular-uniform Taylor majorants, uniformly in volume, read radius, mass,
site and bond throughout the physical mass window. -/
theorem readDiagonalTaylor_uniform_moments (d : ℕ) (hd : 5 ≤ d) (v : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N → ∀ r : ℕ,
      (∀ x : Site d N, ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g,0≤Y g) ∧
        (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ C ∧
        ∀ᵐ g ∂squareFieldLaw (Site d N) 1, ∀ s, readSiteTaylorBudget (longitudinal g s x) (transverse g s x)
          (fun j => blockReadJet j μ r g s x) ≤ Y g) ∧
      (∀ e : PinnedEdgeSlot d N, ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g,0≤Y g) ∧
        (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ C ∧
        ∀ g s, readBondTaylorBudget (fun j => pinnedGradient (blockReadJet j μ r g s) e) ≤ Y g) := by
  obtain ⟨A,hA,HA⟩ := readJetSize_majorized
  obtain ⟨C,hC,H⟩ := weighted_read_budget d hd hA v
  refine ⟨C,hC,?_⟩
  intro N μ hm hμ hN r
  let B (x : Site d N) := localAngleBudget A μ r x
  have hB (x : Site d N) : Continuous (B x) := readBall_mean_continuous x r _ (rawAngleBudget_continuous hd A μ x)
  have hB₀ x g : 0 ≤ B x g := integral_nonneg fun _ => rawAngleBudget_nonneg hA ..
  constructor
  · intro x
    refine ⟨fun g => 24*(1+B x g)^6,continuous_const.mul ((continuous_const.add (hB x)).pow 6),fun _ => by positivity,?_,?_⟩
    · simpa [B,ite_mul] using H hm hμ hN r (fun y => if y=x then 1 else 0) (fun y => by by_cases h:y=x <;> simp [h]) (by simp)
    · filter_upwards [ae_field_in_square (Site d N) (by norm_num : 0<(1:ℝ))] with g hg
      intro s
      apply (readSiteTaylorBudget_le _ _ _ _ (HA hd μ s r x g)).trans
      have hf := square_rotated_bound g x s (fun i => abs_le.mpr (hg x i))
      have hk : 1 ≤ 1+B x g := le_add_of_nonneg_right (hB₀ x g)
      have hp := pow_le_pow_right₀ hk (by decide : 5 ≤ 6)
      have hz := mul_le_mul_of_nonneg_right hf (pow_nonneg (zero_le_one.trans hk) 5)
      nlinarith only [hz,hp]
  · intro e
    let K (g : Field d N) := bondJetAmplitude (fun y => B y g) e
    have hcK : Continuous K := continuous_finset_sum _ fun y _ => continuous_const.mul (hB y)
    refine ⟨fun g => 24*(1+K g)^6,continuous_const.mul ((continuous_const.add hcK).pow 6),fun _ => by positivity,?_,?_⟩
    · exact H hm hμ hN r (fun y => |pinnedIncidence d N e y|) (fun _ => abs_nonneg _) (pinnedIncidence_row_mass e)
    · intro g s
      have h := bondJet_bound _ _ _ _ _ (fun y => HA hd μ s r y g) e
      exact (readBondTaylorBudget_le _ _ h).trans (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 24) (by positivity))

end
end RFHeisenberg
