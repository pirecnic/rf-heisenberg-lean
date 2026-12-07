import RFHeisenberg.WallNormalMark

/-! The subtraction of the angular mean of the site potential in the common
block baseline. Its deterministic part can depend on the position relative
to the pinned boundary. -/
namespace RFHeisenberg.Collar
open Wall Real MeasureTheory
noncomputable section
variable {d N : ℕ}

theorem endpointMean_distance_le {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h)
    {b : ℝ} (H : ∀ s, |f s-h s|≤b) : |endpointMean f-endpointMean h|≤b := by
  have hp : 0<endpointPeriod := by unfold endpointPeriod;positivity
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=endpointPeriod)
    (f:=fun s => f s-h s) (fun s _ => by simpa using H s)
  simp only [sub_zero,abs_of_pos hp,Real.norm_eq_abs] at h
  unfold endpointMean
  rw [←sub_div,←intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hh.intervalIntegrable _ _),
    abs_div,abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr h

def blockPotentialMean (P : Finset (Site d N)) (μ t δ : ℝ) (r : ℕ) (g : Field d N) : ℝ :=
  ∑ x ∈ P, endpointMean (sitePotential g t (fun y => acceptedLocalCorrection μ t δ r y g) x)

def blockWellMean (P : Finset (Site d N)) (μ t : ℝ) : ℝ :=
  ∑ x ∈ P, endpointMean (axisPotential (t^4*massiveFourthCoefficient d N (μ^2) x))

/-- The actual random potential correction subtracted in the block
baseline has a deterministic center and a single local error mark. -/
theorem wall_baseline_potential (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (q : ℕ) (hq : 0<q) :
    ∃ D : ℝ, 0≤D ∧ ∀ {N : ℕ} {t : ℝ} (ht : 0<t) (ht₁ : t≤1)
      (hN : wallWidth t≤N) (_ : wallReadRadius t<wallWidth t),
      let hw := (wallWidth_bounds ht ht₁).1
      let P := blockSites (rectangularOwner (d:=d) hw hN)
      let W := (wallWidth t:ℝ)^(d-2)
      ∃ Z : Seed.Cell d → Field d N → ℝ,
        (∀ v, Continuous (Z v)) ∧ (∀ v g, 0≤Z v g) ∧
        (∀ v g h, (∀ y∈rectMarkReads hw hN v 1, g y=h y) → Z v g=Z v h) ∧
        (∀ v, (∫ g,(Z v g)^q ∂squareFieldLaw (Site d N) 1)≤(D*t^(1/2:ℝ))^q) ∧
        ∀ v g, (∀ x j, |g x j|≤1) →
          |blockPotentialMean (P v) (wallMass t) t δ (wallReadRadius t) g-
           blockWellMean (P v) (wallMass t) t|≤W*Z v g := by
  obtain ⟨A,hA,H⟩ := local_potential_value d hd hδ (q-1)
  let K : ℝ := 2^d
  have hK : 0≤K := by dsimp [K];positivity
  refine ⟨12*K*(1+A),by positivity,?_⟩
  intro N t ht ht₁ hN hr hw P W
  let μ := wallMass t
  let r := wallReadRadius t
  obtain ⟨hm,hm₁,hmN⟩ := wall_mass_window ht ht₁ hN
  choose X hXc hX₀ hXr hXI hX using H hm hm₁ hmN ht.le ht₁ r
  let z := siteTorqueErrorScale N r μ t
  have hz : 0≤z := by dsimp [z,siteTorqueErrorScale];split <;> positivity
  have hw' : 0<(wallWidth t:ℝ) := Nat.cast_pos.mpr hw
  have hW : 0<W := pow_pos hw' _
  let Z v (g : Field d N) := (∑ x∈P v, z*X x g)/W
  refine ⟨Z,fun v => (continuous_finset_sum _ fun x _ => continuous_const.mul (hXc x)).div_const W,
    fun v g => div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg hz (hX₀ x g)) hW.le,?_,?_,?_⟩
  · intro v g h Hread
    apply congrArg (·/W);apply Finset.sum_congr rfl;intro x hx
    apply congrArg (z*·);apply hXr
    intro y hy
    have he : rectOwner hw hN x=v := (Finset.mem_filter.mp hx).2
    apply Hread;rw [←he]
    exact mem_rectMarkReads_of_responseRadius hw hN hy (by dsimp [r];omega)
  · intro v
    have hcard : ((P v).card:ℝ)≤K*(wallWidth t:ℝ)^d := by
      have h : ((P v).card:ℝ)≤(2*(wallWidth t:ℝ))^d := by exact_mod_cast rect_block_sites_card (d:=d) hw hN v
      simpa [mul_pow,K] using h
    have hwidth : t^2*(wallWidth t:ℝ)≤2 := by simpa [wallWidth] using (ceiling_wall_scale ht ht₁).2
    have hsize := wall_sum_moment (P v) q hq X hXc hX₀ (by positivity : 0≤1+A)
      (fun x => lower_power_moment hq _ (hXc x) hA (by simpa only [show 2*(q-1)+2=2*q by omega] using hXI x))
      hz hw' hK ht hwidth hcard (by omega : 2≤d)
    apply hsize.trans; apply pow_le_pow_left₀ (by positivity)
    have hs : z≤3*t^(9/2:ℝ) := (wall_local_error_scales ht ht₁ N).1
    have he : t^(9/2:ℝ)=t^(1/2:ℝ)*t^4 := by rw [←rpow_natCast t 4,←rpow_add ht];norm_num
    rw [he] at hs
    apply (div_le_iff₀ (pow_pos ht 4)).mpr
    exact (mul_le_mul_of_nonneg_left hs (by positivity : 0≤4*K*(1+A))).trans_eq (by ring)
  · intro v g hg
    let u := fun y => acceptedLocalCorrection μ t δ r y g
    have hcont (x : Site d N) : Continuous (sitePotential g t u x) := continuous_iff_continuousAt.mpr
      fun s => ((physical_sitePotential_derivative g t u (fun y => acceptedLocalCorrection_C1 (by omega) ..)
        (fun y => acceptedCorrection_periodic μ t δ r y g) x).2 s).continuousAt
    have hx x := endpointMean_distance_le (hcont x) (h:=axisPotential (t^4*massiveFourthCoefficient d N (μ^2) x))
      (by unfold axisPotential;fun_prop) (hX x g (hg x))
    unfold blockPotentialMean blockWellMean
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply (Finset.sum_le_sum fun x (_ : x∈P v) => hx x).trans_eq
    dsimp only [Z,z,W,μ];field_simp

end
end RFHeisenberg.Collar
