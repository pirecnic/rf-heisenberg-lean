import RFHeisenberg.RawBondFluxMoments
import RFHeisenberg.FullReadBondFlux

/-! Cubic remainder in the actual endpoint flux, with uniform even moments.
The order-two coefficient includes the pinned endpoints. -/
namespace RFHeisenberg
noncomputable section
open Real MeasureTheory
variable {d N : ℕ}

private theorem raw_jet_envelope (d : ℕ) (hd : 5≤d) {A B : ℝ}
    (hA : 0≤A) (hB : 0≤B) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N → ∀ e : PinnedEdgeSlot d N,
      let K := fun g => 1+rawAngleBudget B μ e.1 g+bondJetAmplitude (fun y => rawAngleBudget A μ y g) e
      (∫ g, (7*(K g)^4)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C := by
  let n := 2*v+2
  let q := 4*n
  have hq : 0<q := by dsimp [q,n];omega
  have hq' : q=2*(4*v+3)+2 := by dsimp [q,n];omega
  obtain ⟨a,ha,HA⟩ := rawAngleBudget_moment d hd hA (4*v+3)
  obtain ⟨b,hb,HB⟩ := rawAngleBudget_moment d hd hB (4*v+3)
  let c := max 1 a
  have hc : 1≤c := le_max_left ..
  have hc₀ := zero_le_one.trans hc
  have hac : a≤c^q := (le_max_right 1 a).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hc hq)
  refine ⟨7^n*(2^q*((2^q*(1+b))+(2*c)^q)),by positivity,?_⟩
  intro N μ hm hμ hN e K
  let ν := squareFieldLaw (Site d N) 1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  let w y := |pinnedIncidence d N e y|
  let F (g : Field d N) := bondJetAmplitude (fun y => rawAngleBudget A μ y g) e
  let D := rawAngleBudget B μ e.1
  have hFc : Continuous F := continuous_finset_sum _ fun y _ => continuous_const.mul (rawAngleBudget_continuous hd A μ y)
  have hDc : Continuous D := rawAngleBudget_continuous hd B μ _
  have hF₀ g : 0≤F g := Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (rawAngleBudget_nonneg hA ..)
  have hD₀ g : 0≤D g := rawAngleBudget_nonneg hB .. 
  have hs := moment_sum_le ν q hq (fun y g => w y*rawAngleBudget A μ y g) (fun y => w y*c)
    (fun y => mul_nonneg (abs_nonneg _) hc₀) (fun y g => mul_nonneg (abs_nonneg _) (rawAngleBudget_nonneg hA ..))
    (fun y => integrable_continuous_square (by norm_num) ((continuous_const.mul (rawAngleBudget_continuous hd A μ y)).pow q))
    (fun y => by
      simp only [mul_pow,integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg _) q)
      rw [hq'] at *
      exact (HA hm hμ hN y).trans hac)
  have hIF : (∫ g, (F g)^q ∂ν)≤(2*c)^q := by
    rw [←Finset.sum_mul] at hs
    exact hs.trans (pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hc₀)
      (mul_le_mul_of_nonneg_right (pinnedIncidence_row_mass e) hc₀) q)
  have hID : (∫ g, (D g)^q ∂ν) ≤ b := by rw [hq'];exact HB hm hμ hN e.1
  have h1 : (∫ g : Field d N, (1:ℝ)^q ∂ν)≤1 := by simp
  have h1D : (∫ g, (1+D g)^q ∂ν)≤2^q*(1+b) := by
    rw [hq'] at h1 hID ⊢
    exact budget_sum_moment (4*v+3) zero_le_one hb (fun _ => zero_le_one) hD₀
      (integrable_const _) (integrable_continuous_square (by norm_num) (hDc.pow _)) h1 hID
  have hi : (∫ g, (K g)^q ∂ν) ≤ 2^q*(2^q*(1+b)+(2*c)^q) := by
    rw [hq'] at h1D hIF ⊢
    exact budget_sum_moment (4*v+3) (by positivity) (by positivity) (fun g => add_nonneg zero_le_one (hD₀ _)) hF₀
      (integrable_continuous_square (by norm_num) ((continuous_const.add hDc).pow _))
      (integrable_continuous_square (by norm_num) (hFc.pow _)) h1D hIF
  simp only [mul_pow,integral_const_mul,←pow_mul]
  simp only [mul_pow] at hi
  exact mul_le_mul_of_nonneg_left hi (by positivity)

/-- Taylor expansion for the physical full *uncut* flux with a single
sample-dependent error bound, common to all angle lifts. -/
theorem raw_bond_cubic (d : ℕ) (hd : 5≤d) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
      ∀ e : PinnedEdgeSlot d N, ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g, 0≤Y g) ∧
        (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C ∧
        ∀ g, |correctionBondFlux (fun x => rawAngleCorrection μ t x g) e-
          t^2*secondBondCoefficient g μ e|≤t^3*Y g := by
  obtain ⟨A,hA,HA⟩ := siteJet_bound
  obtain ⟨B,hB,HB⟩ := angle_slope_jet
  obtain ⟨C,hC,H⟩ := raw_jet_envelope d hd hA hB v
  refine ⟨C,hC,?_⟩
  intro N μ t hm hμ hN ht ht₁ e
  let K (g : Field d N) := 1+rawAngleBudget B μ e.1 g+bondJetAmplitude (fun y => rawAngleBudget A μ y g) e
  have hKc : Continuous K := (continuous_const.add (rawAngleBudget_continuous hd B μ _)).add
    (continuous_finset_sum _ fun y _ => continuous_const.mul (rawAngleBudget_continuous hd A μ y))
  refine ⟨fun g => 7*(K g)^4,continuous_const.mul (hKc.pow 4),fun _ => by positivity,H hm hμ hN e,?_⟩
  intro g
  let T (x : Site d N) := rawAngleCorrection μ t x g
  let z (s : ℝ) := pinnedGradient (fun x => T x s) e
  let D := deriv (T e.1)
  have hc (x) : ContDiff ℝ 1 (T x) := by
    dsimp [T]
    rw [← localAngleCorrection_full_box μ t x (le_refl N) g]
    exact localAngleCorrection_C1 (by omega) ..
  have hz : Continuous z := by
    dsimp only [z]
    simp only [←pinnedIncidence_mulVec,Matrix.mulVec,dotProduct]
    exact continuous_finset_sum _ fun x _ => continuous_const.mul (hc x).continuous
  have hD : Continuous D := (hc e.1).continuous_deriv (by norm_num)
  obtain ⟨h₁,h₂,h₃⟩ := flux_data_cont g μ e
  have hT : Continuous (fluxTaylor2 g μ t e) := (continuous_const.mul h₁).add
    (continuous_const.mul (h₂.add (h₃.mul h₁)))
  rw [← angularMean_fluxTaylor2 g μ t e]
  change |endpointMean (fun s => (1+D s)*sin (z s))-endpointMean _| ≤ _
  apply flux_mean_bound _ _ ((continuous_const.add hD).mul (continuous_sin.comp hz)) hT
  intro s
  let j := pinnedAngularJet g μ s
  let f := centeredAngularFourth g μ s
  let a (i : ℕ) := deriv (fun v => physicalResponseOfOrder g μ v i e.1) s
  let B₀ := rawAngleBudget B μ e.1 g
  let A₀ := bondJetAmplitude (fun y => rawAngleBudget A μ y g) e
  have hp : 0≤A₀ := Finset.sum_nonneg (fun y _ => mul_nonneg (abs_nonneg _) (rawAngleBudget_nonneg hA ..))
  have hb : 0≤B₀ := rawAngleBudget_nonneg hB ..
  have hg := bondJet_bound j.first j.second j.third f _ (HA g μ s) e
  have hs := HB g μ s e.1
  have hK : 1≤K g := by change _≤1+B₀+A₀;linarith
  have hk1 : A₀≤K g := by change _≤1+B₀+A₀;linarith
  have hk2 : B₀≤K g := by change _≤1+B₀+A₀;linarith
  have he := fluxRemainderBudget_quartic ht ht₁ hK _ _ _ _ _ _ _ _ (hg.trans hk1) (hs.trans hk2)
  have hz' : z s=quarticAngleValue t (pinnedGradient j.first e) (pinnedGradient j.second e)
    (pinnedGradient j.third e) (pinnedGradient f e) := quartic_pinnedGradient t j f e
  have hd' : D s=quarticAngleValue t (a 1) (a 2) (a 3) (a 4) := raw_slope_polynomial g μ s t e.1
  have h := bond_flux_scalar_remainder t (z s) (D s) (pinnedGradient j.first e)
    (pinnedGradient j.second e) (a 1)
  change |(1+D s)*sin (z s)-(t*pinnedGradient j.first e+t^2*(pinnedGradient j.second e+a 1*pinnedGradient j.first e))| ≤ _
  apply h.trans
  rw [hz',hd']
  exact he.trans_eq (by ring)

/-- Full NF.7 per-bond remainder after both the angular cutoff and the finite
read. With a full read the exponential term is exactly zero. -/
theorem physical_bond_cubic (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
    ∀ (r : ℕ) (e : PinnedEdgeSlot d N), ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g, 0≤Y g) ∧
      (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C ∧
      ∀ g, |physicalCorrectedBondFlux μ t δ r e g-t^2*secondBondCoefficient g μ e| ≤
        (t^3+if N≤r then 0 else t*exp (-(μ/256*r)))*Y g := by
  obtain ⟨a,ha,H⟩ := raw_bond_cubic d hd v
  obtain ⟨b,hb,B⟩ := physical_full_read_bond_flux_error d hd hδ v
  refine ⟨2^(2*v+2)*(a+b),by positivity,?_⟩
  intro N μ t hm hμ hN ht ht₁ r e
  obtain ⟨X,hX,X₀,hXI,HX⟩ := H hm hμ hN ht ht₁ e
  obtain ⟨W,hW,W₀,HW,hWI⟩ := B hm hμ hN ht ht₁ r e
  refine ⟨fun g => X g+W g,hX.add hW,fun g => add_nonneg (X₀ _) (W₀ _),
    budget_sum_moment v ha hb X₀ W₀ (integrable_continuous_square (by norm_num) (hX.pow _))
      (integrable_continuous_square (by norm_num) (hW.pow _)) hXI hWI,?_⟩
  intro g
  let E := if N≤r then (0:ℝ) else t*exp (-(μ/256*r))
  have hE : 0≤E := by dsimp [E];split <;> positivity
  have h5 : t^5≤t^3 := pow_le_pow_of_le_one ht ht₁ (by decide)
  have hh := (abs_sub_le (physicalCorrectedBondFlux μ t δ r e g) _ (t^2*secondBondCoefficient g μ e)).trans
    (add_le_add (HW g) (HX g))
  apply hh.trans
  change (t^5+E)*W g+t^3*X g ≤ (t^3+E)*(X g+W g)
  nlinarith only [mul_le_mul_of_nonneg_right h5 (W₀ g),mul_nonneg hE (X₀ g)]

end
end RFHeisenberg
