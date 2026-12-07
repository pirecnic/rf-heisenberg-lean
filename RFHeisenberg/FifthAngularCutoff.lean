import RFHeisenberg.PhysicalAngularCutoffTail

/-! Fifth-order payment for rejecting the local angular correction in NF.3. -/
namespace RFHeisenberg
open Real MeasureTheory Filter Set
noncomputable section

theorem physical_fifth_cutoff_error (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
    ∀ (r : ℕ) (x : Site d N), ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g,0≤Y g) ∧
      (∀ g s,
        |acceptedLocalCorrection μ t δ r x g s-localAngleCorrection μ t r x g s| ≤ t^5*Y g ∧
        |deriv (acceptedLocalCorrection μ t δ r x g) s-deriv (localAngleCorrection μ t r x g) s| ≤ t^5*Y g) ∧
      (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C := by
  obtain ⟨A,hA,H⟩ := localAngleCorrection_majorized
  obtain ⟨b,hb,hB⟩ := localAngleBudget_moment d hd hA (5*v+4)
  let n := 2*v+2
  let c := (2/δ)^4
  have hc : 0≤c := pow_nonneg (by positivity) 4
  refine ⟨c^n*b,by positivity,?_⟩
  intro N μ t hm h₁ hN ht ht₁ r x
  let B := localAngleBudget A μ r x
  have h₀ (g) : 0≤B g := integral_nonneg fun _ => rawAngleBudget_nonneg hA ..
  have hcont : Continuous B := readBall_mean_continuous x r _ (rawAngleBudget_continuous hd A μ x)
  refine ⟨fun g => c*(B g)^5,continuous_const.mul (hcont.pow 5),fun g => mul_nonneg hc (pow_nonneg (h₀ g) _),?_,?_⟩
  · intro g s
    classical
    unfold acceptedLocalCorrection
    split_ifs with hg
    · simp only [sub_self,abs_zero]
      have hy := mul_nonneg (pow_nonneg ht 5) (mul_nonneg hc (pow_nonneg (h₀ g) 5))
      exact ⟨hy,hy⟩
    · have hgt : δ≤2*(t*B g) := by
        by_contra! hh
        apply hg
        exact ⟨t*B g,t*B g,fun s => (H hd μ ht ht₁ r x g s).1,
          fun s => (H hd μ ht ht₁ r x g s).2,by linarith only [hh]⟩
      have hone : (1:ℝ)≤(2/δ)*(t*B g) := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hδ,one_mul]
        exact hgt
      have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=4) hone) (mul_nonneg ht (h₀ g))
      have hp : t*B g ≤ t^5*(c*(B g)^5) := by
        simpa only [mul_one] using hh.trans_eq (by dsimp [c];ring)
      simpa only [zero_sub,abs_neg,deriv_const] using
        And.intro ((H hd μ ht ht₁ r x g s).1.trans hp) ((H hd μ ht ht₁ r x g s).2.trans hp)
  · have hn : 5*n = 2*(5*v+4)+2 := by dsimp [n];omega
    change (∫ g, (c*(B g)^5)^n ∂_)≤_
    simp only [mul_pow,← pow_mul,hn,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hB hm h₁ hN r x) (pow_nonneg hc _)


end
end RFHeisenberg
