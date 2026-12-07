import RFHeisenberg.PinnedMeanAbsorption

/-! Final comparison for the physical Hamiltonian. Inputs are the local
angular displacement, the energy comparison with the zero-label trial, and
the per-block exceptional probabilities. The maximum over all minimizers
is taken *inside* the field integral. -/

namespace RFHeisenberg.Wall
open MeasureTheory Set
open scoped Classical
noncomputable section
variable {d N : ℕ}

private theorem integrable_siteMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Site d N → Ω → ℝ) (hi : ∀ x, Integrable (f x) μ) :
    Integrable (fun g => siteMean (fun x => f x g)) μ :=
  (integrable_finset_sum _ (fun x _ => hi x)).div_const _

private theorem integrable_exceptionalFraction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {w : ℕ} (bad : Cell d N w → Set Ω)
    (hm : ∀ j, MeasurableSet (bad j)) :
    Integrable (fun g => exceptionalFraction (fun j => g ∈ bad j)) μ :=
  (integrable_finset_sum _ (fun j _ =>
    (integrable_const (blockVolume j)).indicator (hm j))).div_const _

/-- All error functions may depend jointly on the entire field. The
exceptional event for a prescribed block covers all of the sample's global
minimizers. No random maximizer or inverse chart must be selected measurably. -/
theorem expected_ground_angle_of_local_bounds {J t : ℝ} (hJ : 0 < J) (ht : 0 < t)
    (hs : t/J ≤ 1) (hN : wallWidth (t/J) ≤ N)
    (M b : Site d N → Field d N → ℝ) (R : Field d N → ℝ)
    (bad : Cell d N (wallWidth (t/J)) → Set (Field d N))
    (mb : ∀ j, MeasurableSet (bad j)) {CM CR CP CB : ℝ}
    (hM : ∀ x, Integrable (fun g => M x g ^ 2) (squareFieldLaw (Site d N) t))
    (hb : ∀ x, Integrable (fun g => b x g ^ 2) (squareFieldLaw (Site d N) t))
    (hR : Integrable R (squareFieldLaw (Site d N) t))
    (hM2 : ∀ x, (∫ g, M x g ^ 2 ∂squareFieldLaw (Site d N) t) ≤ CM)
    (hb2 : ∀ x, (∫ g, b x g ^ 2 ∂squareFieldLaw (Site d N) t) ≤ CB*(t/J)^2)
    (hRmean : (∫ g, R g ∂squareFieldLaw (Site d N) t) ≤ CR*(t/J)^6)
    (hbad : ∀ j, (squareFieldLaw (Site d N) t).real (bad j) ≤ CP*(t/J)^2)
    (hlabels : ∀ᵐ g ∂squareFieldLaw (Site d N) t,
      ∀ U : Config d N, IsGroundState J g U → ∃ a : Config d N,
        (∀ x, dist (U x) (a x) ≤ b x g) ∧
        (∀ j, g ∉ bad j → (∑ k : Shape j, dist (a (embed j k)) 0 ^ 2) <
          blockVolume j * (Real.pi/8)^2) ∧
        correctedEnergyDensity a (t/J) ≤ (t/J)^5 *
          siteMean (fun x => M x g * dist (a x) 0) + R g) :
    let K := 128*(d:ℝ)+2
    (∫ g, groundMax J g ∂squareFieldLaw (Site d N) t) ≤
      (2*K^2*CM+4*K*CR+4*Real.pi^2*CP+2*CB)*(t/J)^2 := by
  let ν := squareFieldLaw (Site d N) t
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ ht
  let lam := t/J
  let K := 128*(d:ℝ)+2
  let m (g : Field d N) := siteMean (fun x => M x g ^ 2)
  let B (g : Field d N) := siteMean (fun x => b x g ^ 2)
  let F (g : Field d N) := exceptionalFraction (fun j => g ∈ bad j)
  have hl : 0 < lam := div_pos ht hJ
  have hw := (wallWidth_bounds hl hs).1
  have hNp := hw.trans_le hN
  have hmi : Integrable m ν := integrable_siteMean ν _ hM
  have hbi : Integrable B ν := integrable_siteMean ν _ hb
  have hfi : Integrable F ν := integrable_exceptionalFraction ν bad mb
  have hki : 0 ≤ K := by dsimp [K]; positivity
  have hpoint : ∀ᵐ g ∂ν, groundMax J g ≤
      (2*(K*lam)^2)*m g + (4*K/lam^4)*R g + (4*Real.pi^2)*F g + 2*B g := by
    filter_upwards [hlabels] with g hg
    obtain ⟨U,hU,he,_⟩ := exists_worstGroundState J g
    obtain ⟨a,hdist,hgood,henergy⟩ := hg U hU
    have ha := sample_mean_absorption hl hs hN a (fun x => M x g) (R g)
      (fun j => g ∈ bad j) hgood henergy
    have ht' : meanSquaredAngle U ≤ 2*meanSquaredAngle a + 2*B g := by
      have hsite (x) : dist (U x) 0^2 ≤ 2*dist (a x) 0^2+2*(b x g)^2 := by
        have h := (dist_triangle (U x) (a x) 0).trans (add_le_add_right (hdist x) _)
        nlinarith only [pow_le_pow_left₀ dist_nonneg h 2,sq_nonneg (dist (a x) 0 - b x g)]
      have h := siteMean_mono hsite
      unfold siteMean at h
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc] at h
      exact h
    change meanSquaredAngle a ≤ (K*lam)^2*m g + (2*K/lam^4)*R g + 2*Real.pi^2*F g at ha
    rw [← he, show 4*K/lam^4 = 2*(2*K/lam^4) by ring]
    linarith only [ha,ht']
  have hm' := integral_siteMean_le ν hNp _ hM hM2
  have hb' := integral_siteMean_le ν hNp _ hb hb2
  have hf' := integral_exceptionalFraction_le ν hw hN bad mb hbad
  have hi₁ := hmi.const_mul (2*(K*lam)^2)
  have hi₂ := hR.const_mul (4*K/lam^4)
  have hi₃ := hfi.const_mul (4*Real.pi^2)
  have hi₄ := hbi.const_mul 2
  have hh := integral_mono_ae (integrable_groundMax J ν) (((hi₁.add hi₂).add hi₃).add hi₄) hpoint
  have h₁₂ : Integrable (fun g => 2*(K*lam)^2*m g + (4*K/lam^4)*R g) ν := hi₁.add hi₂
  have h₁₂₃ : Integrable (fun g => 2*(K*lam)^2*m g + (4*K/lam^4)*R g + 4*Real.pi^2*F g) ν :=
    h₁₂.add hi₃
  simp only [Pi.add_apply] at hh
  rw [integral_add h₁₂₃ hi₄, integral_add h₁₂ hi₃, integral_add hi₁ hi₂] at hh
  simp only [integral_const_mul] at hh
  have H := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2*(K*lam)^2 by positivity))
    (mul_le_mul_of_nonneg_left hRmean (show 0 ≤ 4*K/lam^4 by positivity)))
    (mul_le_mul_of_nonneg_left hf' (show 0 ≤ 4*Real.pi^2 by positivity)))
    (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 2))
  apply (hh.trans H).trans_eq
  change 2*(K*lam)^2*CM + (4*K/lam^4)*(CR*lam^6) + 4*Real.pi^2*(CP*lam^2) +
    2*(CB*lam^2) = _
  change _ = (2*K^2*CM+4*K*CR+4*Real.pi^2*CP+2*CB)*lam^2
  field_simp

end
end RFHeisenberg.Wall
