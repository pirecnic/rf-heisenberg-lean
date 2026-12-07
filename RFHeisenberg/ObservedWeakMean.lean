import RFHeisenberg.ObservedGoodBlock
import RFHeisenberg.PhysicalAngularCutoffTail

/-! The weak mean estimate (W.6) for the actual observed blocks. -/
namespace RFHeisenberg.Collar
open MeasureTheory
open scoped Classical
noncomputable section
variable {d N w : ℕ}

/-- Average the good-block estimate with its exact dependence on the seed threshold.
The exceptional fraction is weighted by the true volume of each final block. -/
theorem observed_label_mean (hd : 2≤d) (hw : 0<w) (hN : w≤N) (τ J μ ε δ t : ℝ)
    (r : ℕ) {κ : ℝ} (hκ : 0≤κ) (hτ : τ≤κ*(w:ℝ)^(d-2)) (g : Field d N)
    (a : Config d N) (hg : IsGroundState J g (correctedConfig μ ε δ r g a)) :
    meanSquaredAngle a ≤ (32*(d:ℝ)+2)*κ+Real.pi^2*Wall.exceptionalFraction
      (fun o => g∈measurableObservedBad t hw hN o τ J μ ε δ r) := by
  classical
  let bad (o : Wall.Cell d N w) := g∈measurableObservedBad t hw hN o τ J μ ε δ r
  let L := (32*(d:ℝ)+2)*κ
  have hL : 0≤L := by dsimp [L]; positivity
  have hb (o : Wall.Cell d N w) : (∑ z : Wall.Shape o, dist (a (Wall.embed o z)) 0^2) ≤
      Wall.blockVolume o*L+Real.pi^2*(if bad o then Wall.blockVolume o else 0) := by
    by_cases h : bad o
    · rw [if_pos h]
      have hu := Finset.sum_le_sum (s:=Finset.univ) (fun z hz =>
        pow_le_pow_left₀ dist_nonneg (dist_angle_zero_le_pi (a (Wall.embed o z))) 2)
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hu
      change _ ≤ Wall.blockVolume o*Real.pi^2 at hu
      rw [mul_comm (Real.pi^2)]
      exact hu.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hL))
    · rw [if_neg h,mul_zero,add_zero]
      apply (good_observed_label_at_scale hd hw hN o τ J μ ε δ r g hκ hτ _ a hg).le
      exact fun he => h ((measurableObservedBad_spec t hw hN o τ J μ ε δ r).1 he)
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun o _ => hb o)
  rw [Wall.sum_blocks hw hN (fun x => dist (a x) 0^2)] at H
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,Wall.sum_blockVolume hw hN] at H
  have hvol : 0<(N:ℝ)^d := pow_pos (Nat.cast_pos.mpr (hw.trans_le hN)) d
  change (∑ x, dist (a x) 0^2)/(N:ℝ)^d ≤ L+Real.pi^2*((∑ o, if bad o then Wall.blockVolume o else 0)/(N:ℝ)^d)
  apply (div_le_iff₀ hvol).2
  convert H using 1
  field_simp

/-- The weak density bound uses an arbitrary observed exceptional probability and
the mean squared correction displacement. Its ground-state maximum is samplewise. -/
theorem expected_ground_angle_weak (hd : 2≤d) (hw : 0<w) (hN : w≤N)
    (τ J μ ε δ t : ℝ) (ht : 0<t) (hδ : δ<1) (r : ℕ) {κ ρ D : ℝ}
    (hκ : 0≤κ) (hτ : τ≤κ*(w:ℝ)^(d-2)) (Y : Field d N → ℝ) :
    let ν := squareFieldLaw (Site d N) t
    (∀ o : Wall.Cell d N w, ν.real (observedBad hw hN o τ J μ ε δ r)≤ρ) →
    Integrable Y ν → (∫ g, Y g ∂ν)≤D →
    (∀ᵐ g ∂ν, ∀ a : Config d N,
      (∑ x, dist (correctedConfig μ ε δ r g a x) (a x)^2)/(N:ℝ)^d≤Y g) →
    (∫ g, groundMax J g ∂ν) ≤ 2*((32*(d:ℝ)+2)*κ)+2*Real.pi^2*ρ+2*D := by
  classical
  intro ν hbad hY hD hdisp
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ ht
  let bad (o : Wall.Cell d N w) := measurableObservedBad t hw hN o τ J μ ε δ r
  let F (g : Field d N) := Wall.exceptionalFraction (fun o => g∈bad o)
  let L := (32*(d:ℝ)+2)*κ
  let f₀ : Field d N → ℝ := fun _ => 2*L
  let f₁ : Field d N → ℝ := fun g => 2*Real.pi^2*F g
  let f₂ : Field d N → ℝ := fun g => 2*Y g
  have hm o : MeasurableSet (bad o) := (measurableObservedBad_spec t hw hN o τ J μ ε δ r).2.1
  have hprob o : ν.real (bad o)≤ρ :=
    (congrArg ENNReal.toReal (measurableObservedBad_spec t hw hN o τ J μ ε δ r).2.2).le.trans (hbad o)
  have hF : Integrable F ν := (integrable_finset_sum _ (fun o _ =>
    (integrable_const (Wall.blockVolume o)).indicator (hm o))).div_const _
  have hFmean := Wall.integral_exceptionalFraction_le ν hw hN bad hm hprob
  have hpoint : ∀ᵐ g ∂ν, groundMax J g≤(f₀+f₁+f₂) g := by
    filter_upwards [hdisp] with g hdisp
    obtain ⟨U,hground,hmax,_⟩ := exists_worstGroundState J g
    obtain ⟨a,rfl⟩ := (correctedConfig_bijective (d:=d) (by omega) μ ε hδ r g).surjective U
    have ha := observed_label_mean hd hw hN τ J μ ε δ t r hκ hτ g a hground
    change meanSquaredAngle a≤L+Real.pi^2*F g at ha
    let U := correctedConfig μ ε δ r g a
    have hx (x) : dist (U x) 0^2≤2*dist (a x) 0^2+2*dist (U x) (a x)^2 := by
      have h := dist_triangle (U x) (a x) 0
      nlinarith only [pow_le_pow_left₀ dist_nonneg h 2,sq_nonneg (dist (U x) (a x)-dist (a x) 0)]
    have h := Wall.siteMean_mono hx
    unfold Wall.siteMean at h
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,add_div,mul_div_assoc] at h
    change meanSquaredAngle U ≤ 2*meanSquaredAngle a+2*((∑ x, dist (U x) (a x)^2)/(N:ℝ)^d) at h
    rw [← hmax]
    have hd' := mul_le_mul_of_nonneg_left (hdisp a) (by norm_num : (0:ℝ)≤2)
    have hu := h.trans (add_le_add_left hd' (2*meanSquaredAngle a))
    have hfinal : meanSquaredAngle U≤2*L+2*Real.pi^2*F g+2*Y g := by
      nlinarith only [hu,ha]
    simpa [f₀,f₁,f₂] using hfinal
  have hi₀ : Integrable (fun _ : Field d N => 2*L) ν := integrable_const _
  have hi₁ := hF.const_mul (2*Real.pi^2)
  have hi₂ := hY.const_mul 2
  have hh := integral_mono_ae (integrable_groundMax J ν) ((hi₀.add hi₁).add hi₂) hpoint
  change (∫ g, groundMax J g ∂ν) ≤ (∫ g, (f₀+f₁) g+f₂ g ∂ν) at hh
  rw [integral_add (hi₀.add hi₁) hi₂] at hh
  change (∫ g, groundMax J g ∂ν) ≤
    (∫ g, f₀ g+f₁ g ∂ν) + (∫ g, f₂ g ∂ν) at hh
  rw [integral_add hi₀ hi₁] at hh
  simp only [f₂,integral_const_mul] at hh
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at hh
  change (∫ g, F g ∂ν)≤ρ at hFmean
  exact hh.trans (add_le_add (add_le_add_left
    (mul_le_mul_of_nonneg_left hFmean (by positivity : 0≤2*Real.pi^2)) (2*L))
    (mul_le_mul_of_nonneg_left hD (by norm_num : 0≤(2:ℝ))))

/-- Order-`λ²` block and correction inputs give the corresponding quantitative
T.2 estimate for the physical ground-state maximum. -/
theorem expected_ground_angle_weak_quadratic (hd : 2≤d) (hw : 0<w) (hN : w≤N)
    (τ J μ ε δ t : ℝ) (ht : 0<t) (hδ : δ<1) (r : ℕ) {κ ρ D lam Aκ Aρ AD : ℝ}
    (hκ : 0≤κ) (hτ : τ≤κ*(w:ℝ)^(d-2))
    (hκrate : κ≤Aκ*lam^2) (hρrate : ρ≤Aρ*lam^2) (hDrate : D≤AD*lam^2)
    (Y : Field d N → ℝ) :
    let ν := squareFieldLaw (Site d N) t
    (∀ o : Wall.Cell d N w, ν.real (observedBad hw hN o τ J μ ε δ r)≤ρ) →
    Integrable Y ν → (∫ g, Y g ∂ν)≤D →
    (∀ᵐ g ∂ν, ∀ a : Config d N,
      (∑ x, dist (correctedConfig μ ε δ r g a x) (a x)^2)/(N:ℝ)^d≤Y g) →
    (∫ g, groundMax J g ∂ν) ≤
      (2*(32*(d:ℝ)+2)*Aκ+2*Real.pi^2*Aρ+2*AD)*lam^2 := by
  intro ν hbad hY hD hdisp
  have h := expected_ground_angle_weak hd hw hN τ J μ ε δ t ht hδ r hκ hτ Y hbad hY hD hdisp
  calc
    _ ≤ 2*((32*(d:ℝ)+2)*κ)+2*Real.pi^2*ρ+2*D := h
    _ ≤ 2*((32*(d:ℝ)+2)*(Aκ*lam^2))+2*Real.pi^2*(Aρ*lam^2)+2*(AD*lam^2) := by
      gcongr
    _ = (2*(32*(d:ℝ)+2)*Aκ+2*Real.pi^2*Aρ+2*AD)*lam^2 := by ring

/-- The aggregate displacement hypothesis in the weak-block comparison is
provided by the physical finite-read correction theorem with its natural
choice of mass `lam²` and wall width `ceil(lam⁻²)`. -/
theorem expected_ground_angle_weak_of_physical_correction (hd : 5≤d) (N : ℕ)
    {lam : ℝ} (hlam : 0<lam) (hlam₁ : lam≤1) (hN : wallWidth lam≤N)
    (τ δ : ℝ) (r : ℕ) (hδ : δ<1) {κ ρ : ℝ} (hκ : 0≤κ)
    (hτ : τ≤κ*(wallWidth lam:ℝ)^(d-2))
    (hbad : ∀ o : Wall.Cell d N (wallWidth lam),
      (squareFieldLaw (Site d N) 1).real
        (observedBad (Wall.wallWidth_bounds hlam hlam₁).1 hN o τ 1 (lam^2) lam δ r)≤ρ) :
    ∃ C : ℝ, 0≤C ∧
      (∫ g, groundMax 1 g ∂squareFieldLaw (Site d N) 1) ≤
        2*((32*(d:ℝ)+2)*κ)+2*Real.pi^2*ρ+2*C*lam^2 := by
  obtain ⟨C,hC,HC⟩ := correctedConfig_mean_displacement d hd
  have hμ : 0<lam^2 := sq_pos_of_pos hlam
  have hμ₁ : lam^2≤1 := by nlinarith
  have hceil : (lam⁻¹)^2≤(wallWidth lam:ℝ) := by
    change (lam⁻¹)^2≤(⌈(lam⁻¹)^2⌉₊:ℝ)
    exact Nat.le_ceil _
  have hμN : 1≤lam^2*(N:ℝ) := by
    have hwN : (wallWidth lam:ℝ)≤N := by exact_mod_cast hN
    have hh := mul_le_mul_of_nonneg_left (hceil.trans hwN) (sq_nonneg lam)
    have hinv : lam^2*(lam⁻¹)^2=1 := by field_simp
    rw [hinv] at hh
    exact hh
  obtain ⟨Y,hYcont,hYpos,hdisp,hYmean⟩ :=
    HC hμ hμ₁ hμN (le_of_lt hlam) hlam₁ δ r
  have hYi : Integrable Y (squareFieldLaw (Site d N) 1) :=
    integrable_continuous_square (by norm_num) hYcont
  have hw' := (Wall.wallWidth_bounds hlam hlam₁).1
  have h := expected_ground_angle_weak (by omega : 2≤d) hw' hN τ 1 (lam^2) lam δ 1
    (by norm_num : (0:ℝ)<1) hδ r hκ hτ Y hbad hYi hYmean (Filter.Eventually.of_forall hdisp)
  refine ⟨C,hC,?_⟩
  calc
    _ ≤ 2*((32*(d:ℝ)+2)*κ)+2*Real.pi^2*ρ+2*(C*lam^2) := h
    _ = _ := by ring

end
end RFHeisenberg.Collar
