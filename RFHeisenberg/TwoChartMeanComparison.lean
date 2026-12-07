import RFHeisenberg.ObservedGoodBlock
import RFHeisenberg.PhysicalAngularCutoffTail
import RFHeisenberg.FullBoxZeroTrial
import RFHeisenberg.WallLocalizationScales

/-! The observed block uses a finite read. The energy comparison can use a
different correction of the same physical minimizer, including the full read. -/
namespace RFHeisenberg.Collar
open MeasureTheory
noncomputable section
variable {d N w : ℕ}

private theorem correction_distance_le (μ t : ℝ) {δ : ℝ} (hδ : 0≤δ) (r : ℕ)
    (g : Field d N) (a : Config d N) (x : Site d N) :
    dist (correctedConfig μ t δ r g a x) (a x) ≤ δ := by
  rw [dist_eq_norm]
  simp only [correctedConfig,angularChange,add_sub_cancel_left]
  apply QuotientAddGroup.norm_mk_le_norm.trans
  classical
  change |acceptedLocalCorrection μ t δ r x g _| ≤ δ
  unfold acceptedLocalCorrection
  split_ifs with h
  · obtain ⟨b,c,hb,hc,hbc⟩ := h
    exact (hb _).trans (by linarith only [hbc,hc 0,abs_nonneg (deriv (localAngleCorrection μ t r x g) 0)])
  · simpa using hδ

/-- The seed threshold and the two cutoffs give an explicit bound on the
full-read label's squared distance to the pinned axis on any good block. -/
theorem good_block_after_chart_change (hd : 2≤d) (hw : 0<w) (hN : w≤N)
    (o : Wall.Cell d N w) (τ J μ t : ℝ) {δ : ℝ} (hδ : 0≤δ) (hδ₁ : δ<1) (r : ℕ)
    (μ' t' : ℝ) {δ' : ℝ} (hδ' : 0≤δ') (r' : ℕ) {κ : ℝ} (hκ : 0≤κ)
    (hτ : τ≤κ*(w:ℝ)^(d-2)) (g : Field d N)
    (hg : g∉observedBad hw hN o τ J μ t δ r) (a : Config d N)
    (hground : IsGroundState J g (correctedConfig μ' t' δ' r' g a)) :
    (∑ z : Wall.Shape o, dist (a (Wall.embed o z)) 0^2) <
      Wall.blockVolume o*(2*((32*(d:ℝ)+2)*κ)+2*(δ+δ')^2) := by
  let U := correctedConfig μ' t' δ' r' g a
  obtain ⟨b,hb⟩ := (correctedConfig_bijective (by omega : 0<d) μ t hδ₁ r g).surjective U
  have hgood := good_observed_label_at_scale hd hw hN o τ J μ t δ r g hκ hτ hg b
    (hb ▸ hground)
  have hsite (x : Site d N) : dist (a x) 0^2 ≤ 2*dist (b x) 0^2+2*(δ+δ')^2 := by
    have hu : dist (a x) (U x) ≤ δ' := by
      rw [dist_comm]
      exact correction_distance_le μ' t' hδ' r' g a x
    have hv := correction_distance_le μ t hδ r g b x
    rw [hb] at hv
    have hab := (dist_triangle (a x) (U x) (b x)).trans (add_le_add hu hv)
    have hh := (dist_triangle (a x) (b x) 0).trans (add_le_add_right hab _)
    nlinarith only [pow_le_pow_left₀ dist_nonneg hh 2, sq_nonneg (dist (b x) 0-(δ+δ'))]
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun z _ => hsite (Wall.embed o z))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at H
  unfold Wall.blockVolume at *
  linarith only [H,hgood]

/-- Each site has a continuous displacement majorant, uniform in the angle
and in the read radius, with the second moment needed by the mean comparison. -/
theorem correction_site_displacement_moment (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
      ∀ (δ : ℝ) (r : ℕ), ∃ b : Site d N → Field d N → ℝ,
        (∀ x, Integrable (fun g => b x g^2) (squareFieldLaw (Site d N) 1)) ∧
        (∀ x, (∫ g, b x g^2 ∂squareFieldLaw (Site d N) 1) ≤ C*t^2) ∧
        ∀ (g : Field d N) (a : Config d N) (x : Site d N),
          dist (correctedConfig μ t δ r g a x) (a x) ≤ b x g := by
  obtain ⟨A,hA,H⟩ := localAngleCorrection_majorized
  obtain ⟨C,hC,HC⟩ := localAngleBudget_moment d hd hA 0
  refine ⟨C,hC,?_⟩
  intro N μ t hm hm₁ hmN ht ht₁ δ r
  let b (x : Site d N) (g : Field d N) := t*localAngleBudget A μ r x g
  refine ⟨b,?_,?_,?_⟩
  · intro x
    have hc := readBall_mean_continuous x r _ (rawAngleBudget_continuous hd A μ x)
    exact integrable_continuous_square (by norm_num) ((continuous_const.mul hc).pow 2)
  · intro x
    simp only [b,mul_pow,integral_const_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (HC hm hm₁ hmN r x) (sq_nonneg t)
  · intro g a x
    rw [dist_eq_norm]
    simp only [correctedConfig,angularChange,add_sub_cancel_left]
    apply QuotientAddGroup.norm_mk_le_norm.trans
    classical
    change |acceptedLocalCorrection μ t δ r x g _| ≤ b x g
    unfold acceptedLocalCorrection
    split_ifs
    · exact (H hd μ ht ht₁ r x g _).1
    · simpa only [abs_zero] using mul_nonneg ht
        (integral_nonneg (fun h => rawAngleBudget_nonneg hA μ x (readBallField x r g h)))

/-- For the physical unit-square input the observed Hamiltonian has coupling
`1/λ`. Compare its finite-read chart with the full-box chart of mass `λ²`.
Only the observed probability, the full-box energy inequality, and the
moments of the two energy errors are inputs. -/
theorem expected_ground_angle_two_charts (d : ℕ) (hd : 5≤d) :
    ∃ CB : ℝ, 0≤CB ∧ ∀ {N : ℕ} {lam : ℝ} (hl : 0<lam) (hl₁ : lam≤1)
      (hN : wallWidth lam≤N) (τ μ : ℝ) {δ δ' κ : ℝ} (r : ℕ)
      (M : Site d N → Field d N → ℝ) (R : Field d N → ℝ) (CM CR CP : ℝ),
      let hw := (Wall.wallWidth_bounds hl hl₁).1
      let ν := squareFieldLaw (Site d N) 1
      0≤δ → δ<1 → 0≤δ' → δ'<1 → 0≤κ →
      τ≤κ*(wallWidth lam:ℝ)^(d-2) →
      2*((32*(d:ℝ)+2)*κ)+2*(δ+δ')^2≤(Real.pi/8)^2 →
      (∀ o : Wall.Cell d N (wallWidth lam), ν.real (observedBad hw hN o τ lam⁻¹ μ lam δ r)
        ≤CP*lam^2) →
      (∀ x, Integrable (fun g => M x g^2) ν) → Integrable R ν →
      (∀ x, (∫ g, M x g^2 ∂ν) ≤ CM) → (∫ g, R g ∂ν) ≤ CR*lam^6 →
      (∀ᵐ g ∂ν, ∀ a : Config d N, IsGroundState 1 (multiplyField lam g)
        (correctedConfig (lam^2) lam δ' N g a) →
        Wall.correctedEnergyDensity a lam ≤ lam^5*Wall.siteMean (fun x => M x g*dist (a x) 0)+R g) →
      let K := 128*(d:ℝ)+2
      (∫ g, groundMax 1 (multiplyField lam g) ∂ν) ≤
        (2*K^2*CM+4*K*CR+4*Real.pi^2*CP+2*CB)*lam^2 := by
  obtain ⟨CB,hCB,HB⟩ := correction_site_displacement_moment d hd
  refine ⟨CB,hCB,?_⟩
  intro N lam hl hl₁ hN τ μ δ δ' κ r M R CM CR CP hw ν hδ hδ₁ hδ' hδ'₁ hκ hτ hmargin
    hprob hM hR hM₂ hR₁ henergy
  have hJ := inv_pos.mpr hl
  have hratio : 1/lam⁻¹=lam := by simp
  have hmN : 1≤lam^2*N := by
    have hceil : lam⁻¹^2≤(N:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
    calc
      1 = lam^2*lam⁻¹^2 := by field_simp
      _ ≤ lam^2*N := mul_le_mul_of_nonneg_left hceil (sq_nonneg _)
  obtain ⟨b,hbi,hb₂,hdisp⟩ := HB (sq_pos_of_pos hl) (pow_le_one₀ hl.le hl₁) hmN hl.le hl₁ δ' N
  let bad (o : Wall.Cell d N (wallWidth lam)) := measurableObservedBad 1 hw hN o τ lam⁻¹ μ lam δ r
  have hbad (o) : MeasurableSet (bad o) := (measurableObservedBad_spec 1 hw hN o τ lam⁻¹ μ lam δ r).2.1
  have hp (o) : ν.real (bad o)≤CP*lam^2 :=
    (congrArg ENNReal.toReal (measurableObservedBad_spec 1 hw hN o τ lam⁻¹ μ lam δ r).2.2).le.trans
      (hprob o)
  have hunit (g : Field d N) : multiplyField 1 g = g := by
    funext x i
    exact one_mul _
  have he (g : Field d N) (U : Config d N) :
      hamiltonian lam⁻¹ g U = lam⁻¹*hamiltonian 1 (multiplyField lam g) U := by
    simpa only [hunit,hratio] using hamiltonian_in_units hJ.ne' 1 g U
  have huv (g : Field d N) : groundMax lam⁻¹ g = groundMax 1 (multiplyField lam g) := by
    simpa only [hunit,hratio] using groundMax_in_units hJ 1 g
  have hc := Wall.expected_ground_angle_of_local_bounds (d:=d) (N:=N) hJ (by norm_num : 0<(1:ℝ))
  rw [hratio] at hc
  have hh := hc hl₁ hN M b R bad hbad hM hbi hR hM₂ hb₂ hR₁ hp
  simp_rw [← huv]
  apply hh
  filter_upwards [henergy] with g hg
  intro U hU
  obtain ⟨a,ha⟩ := (correctedConfig_bijective (by omega : 0<d) (lam^2) lam hδ'₁ N g).surjective U
  have hfull : IsGroundState lam⁻¹ g (correctedConfig (lam^2) lam δ' N g a) := ha ▸ hU
  have hnorm : IsGroundState 1 (multiplyField lam g) U := by
    intro V
    have H := hU V
    rwa [he,he,mul_le_mul_iff_right₀ hJ] at H
  refine ⟨a,fun x => ha ▸ hdisp g a x,?_,hg a (ha ▸ hnorm)⟩
  intro o ho
  have ho' : g∉observedBad hw hN o τ lam⁻¹ μ lam δ r :=
    fun H => ho ((measurableObservedBad_spec 1 hw hN o τ lam⁻¹ μ lam δ r).1 H)
  exact (good_block_after_chart_change (by omega) hw hN o τ lam⁻¹ μ lam hδ hδ₁ r (lam^2) lam hδ' N
    hκ hτ g ho' a hfull).trans_le (mul_le_mul_of_nonneg_left hmargin (Nat.cast_nonneg _))

/-- The quadratic bound for the physical maximizer now only needs the
exceptional probability for each observed block in the finite-read chart. -/
theorem expected_ground_angle_of_observed_probability (d : ℕ) (hd : 5≤d)
    {δ δ' κ : ℝ} (hδ : 0≤δ) (hδ₁ : δ<1) (hδ' : 0<δ') (hδ'₁ : δ'<1)
    (hsmall : 5*δ'≤1/Real.pi^2) (hκ : 0≤κ)
    (hmargin : 2*((32*(d:ℝ)+2)*κ)+2*(δ+δ')^2≤(Real.pi/8)^2) {CP : ℝ} (hCP : 0≤CP) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {lam : ℝ} (hl : 0<lam) (hl₁ : lam≤1) (hN : wallWidth lam≤N)
      (τ μ : ℝ) (r : ℕ), τ≤κ*(wallWidth lam:ℝ)^(d-2) →
      (∀ o : Wall.Cell d N (wallWidth lam), (squareFieldLaw (Site d N) 1).real
        (observedBad (Wall.wallWidth_bounds hl hl₁).1 hN o τ lam⁻¹ μ lam δ r) ≤ CP*lam^2) →
      (∫ g, groundMax 1 (multiplyField lam g) ∂squareFieldLaw (Site d N) 1) ≤ C*lam^2 := by
  obtain ⟨CB,hCB,H⟩ := expected_ground_angle_two_charts d hd
  obtain ⟨CM,CR,hCM,hCR,HE⟩ := Wall.full_box_ground_energy_errors d hd hδ' hδ'₁.le hsmall
  let K := 128*(d:ℝ)+2
  let C := 2*K^2*CM+4*K*CR+4*Real.pi^2*CP+2*CB
  have hK : 0≤K := by dsimp [K]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨C+1,by positivity,?_⟩
  intro N lam hl hl₁ hN τ μ r hτ hp
  obtain ⟨M,R,hM,hR,hM₂,hR₁,hen⟩ := HE hl hl₁ hN
  exact (H hl hl₁ hN τ μ r M R CM CR CP hδ hδ₁ hδ'.le hδ'₁ hκ hτ hmargin hp
    hM hR hM₂ hR₁ hen).trans (mul_le_mul_of_nonneg_right (by linarith : C≤C+1) (sq_nonneg _))

/-- A fixed-threshold exceptional-block bound in the wall chart implies
the physical `ContinuousT2` statement for every positive coupling. -/
theorem continuousT2_of_observed_probability
    (H : ∀ d : ℕ, 5≤d → ∃ δ δ' κ CP l₀ : ℝ,
      0<δ ∧ δ<1 ∧ 0<δ' ∧ δ'<1 ∧ 5*δ'≤1/Real.pi^2 ∧ 0<κ ∧ 0≤CP ∧ 0<l₀ ∧
      2*((32*(d:ℝ)+2)*κ)+2*(δ+δ')^2≤(Real.pi/8)^2 ∧
      ∀ {N : ℕ} {lam : ℝ} (hl : 0<lam) (_ : lam≤l₀) (hl₁ : lam≤1)
        (hN : wallWidth lam≤N) (o : Wall.Cell d N (wallWidth lam)),
        (squareFieldLaw (Site d N) 1).real (observedBad (Wall.wallWidth_bounds hl hl₁).1 hN o
          (κ*(wallWidth lam:ℝ)^(d-2)) lam⁻¹ (wallMass lam) lam δ (wallReadRadius lam)) ≤ CP*lam^2) :
    ContinuousT2 := by
  apply continuousT2_of_unit_fields
  intro d hd
  obtain ⟨δ,δ',κ,CP,l₀,hδ,hδ₁,hδ',hδ'₁,hs,hκ,hCP,hl₀,hm,hP⟩ := H d hd
  obtain ⟨C,hC,HC⟩ := expected_ground_angle_of_observed_probability d hd hδ.le hδ₁ hδ' hδ'₁ hs hκ.le hm hCP
  refine ⟨C,hC,min l₀ 1,lt_min hl₀ zero_lt_one,?_⟩
  intro lam hl hsmall N hN
  have hl₁ := hsmall.trans (min_le_right l₀ 1)
  exact HC hl hl₁ hN _ (wallMass lam) (wallReadRadius lam) le_rfl
    (hP hl (hsmall.trans (min_le_left ..)) hl₁ hN)

end
end RFHeisenberg.Collar
