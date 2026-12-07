import RFHeisenberg.TorqueNeighborhood

/-! Pointwise fourth-order torque estimate, before conditioning and cutoff.
At every site one and the same random majorant works for all angles. -/
namespace RFHeisenberg
open Real MeasureTheory
noncomputable section
variable {d N : ℕ}

private theorem loc_nonneg (u v w z : ℝ) : 0≤localJetSize u v w z := by
  unfold localJetSize;positivity

theorem scaledQuartic_bound {t : ℝ} (ht : 0≤t) (h1 : t≤1) (u v w z : ℝ) :
    |quarticAngleValue t u v w z| ≤ t*localJetSize u v w z := by
  have hP (i : ℕ) (hi : 1 ≤ i) (a : ℝ) : |t^i*a| ≤ t*|a| := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg ht _)]
    exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using pow_le_pow_of_le_one ht h1 hi) (abs_nonneg _)
  have h₁ : |t*u|≤t*|u| := by rw [abs_mul,abs_of_nonneg ht]
  unfold quarticAngleValue localJetSize
  linarith only [abs_add_le (t*u) (t^2*v),abs_add_le (t*u+t^2*v) (t^3*w),
    abs_add_le (t*u+t^2*v+t^3*w) (t^4*z),h₁,hP 2 (by decide) v,hP 3 (by decide) w,hP 4 (by decide) z]

theorem squareField_components_le_two (g : Field d N) (x : Site d N)
    (hg : ∀ i, |g x i|≤1) (s : ℝ) : |transverse g s x|≤2 ∧ |longitudinal g s x|≤2 := by
  have prod {u v : ℝ} (hu : |u|≤1) (hv : |v|≤1) : |u*v|≤1 := by
    rw [abs_mul];simpa using mul_le_mul hu hv (abs_nonneg v) zero_le_one
  have h₀ := prod (u:= -(g x 0)) (by simpa using hg 0) (abs_sin_le_one s)
  have h₁ := prod (hg 1) (abs_cos_le_one s)
  have h₂ := prod (hg 0) (abs_cos_le_one s)
  have h₃ := prod (hg 1) (abs_sin_le_one s)
  exact ⟨(abs_add_le ..).trans (by linarith only [h₀,h₁]),
    (abs_add_le ..).trans (by linarith only [h₂,h₃])⟩

theorem sum_incident_bound (x : Site d N) {a : PinnedEdgeSlot d N → ℝ} {K : ℝ}
    (hK : 0≤K) (ha : ∀ e, pinnedIncidence d N e x≠0 → a e≤K) :
    ∑ e, |pinnedIncidence d N e x| * a e ≤ (3*(d:ℝ))*K := by
  have h (e) : |pinnedIncidence d N e x| * a e ≤ |pinnedIncidence d N e x| * K := by
    by_cases he : pinnedIncidence d N e x=0
    · simp [he]
    · exact mul_le_mul_of_nonneg_left (ha e he) (abs_nonneg _)
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => h e)
  rw [←Finset.sum_mul] at H
  exact H.trans (mul_le_mul_of_nonneg_right (pinnedIncidence_column_mass x) hK)

private theorem pow_cap {a B : ℝ} (ha : 0≤a) (hab : a≤B) (hB : 1≤B) {k : ℕ} (hk : k≤5) :
    a^k ≤ B^5 := (pow_le_pow_left₀ ha hab _).trans (pow_le_pow_right₀ hB hk)

private theorem sine_cap {a B : ℝ} (ha : 0≤a) (hab : a≤B) (hB : 1≤B) :
    jetSineBudget a ≤ 2*B^5 := by
  have h₁ := pow_cap ha hab hB (show 1≤5 by decide)
  rw [pow_one] at h₁
  unfold jetSineBudget
  linarith only [h₁,pow_cap ha hab hB (show 3≤5 by decide),pow_nonneg ha 3]

private theorem field_cap {a f b B : ℝ} (ha : |a|≤2) (hf : |f|≤2)
    (hb : 0≤b) (hbB : b≤B) (hB : 1≤B) : jetFieldBudget a f b ≤ 8*B^5 := by
  have B5 := one_le_pow₀ hB (n:=5)
  have b1 : b≤B^5 := by simpa only [pow_one] using pow_cap hb hbB hB (show 1≤5 by decide)
  have p1 := mul_le_mul hf b1 hb (by norm_num : (0:ℝ)≤2)
  have p2 := mul_le_mul (show |a|/2≤1 by linarith only [ha])
    (pow_cap hb hbB hB (show 2≤5 by decide)) (sq_nonneg b) zero_le_one
  have p3 := mul_le_mul (show |f|/6≤1 by linarith only [hf])
    (pow_cap hb hbB hB (show 3≤5 by decide)) (pow_nonneg hb 3) zero_le_one
  unfold jetFieldBudget
  linarith only [B5,ha,p1,p2,p3]

theorem torqueCoefficientBudget_cap {μ : ℝ} (hm : 0≤μ) (hm₁ : μ≤1) (g : Field d N) (s : ℝ) (x : Site d N)
    (hg : ∀ i, |g x i|≤1) {B : ℝ} (hB : 1≤B)
    (hs : let h:=pinnedAngularJet g μ s; localJetSize (h.first x) (h.second x) (h.third x) (centeredAngularFourth g μ s x)≤B)
    (he : ∀ e, pinnedIncidence d N e x≠0 → let h:=pinnedAngularJet g μ s
      localJetSize (pinnedGradient h.first e) (pinnedGradient h.second e) (pinnedGradient h.third e)
        (pinnedGradient (centeredAngularFourth g μ s) e)≤B) :
    torqueCoefficientBudget g μ s x ≤ (6*(d:ℝ)+10)*B^5 := by
  let h := pinnedAngularJet g μ s
  let q := centeredAngularFourth g μ s
  let b := localJetSize (h.first x) (h.second x) (h.third x) (q x)
  let e := fun j => localJetSize (pinnedGradient h.first j) (pinnedGradient h.second j)
    (pinnedGradient h.third j) (pinnedGradient q j)
  have hB₀ := zero_le_one.trans hB
  have hI := sum_incident_bound x (a:=fun j => jetSineBudget (e j)) (K:=2*B^5)
    (by positivity) (fun j hj => sine_cap (loc_nonneg ..) (he j hj) hB)
  have hm2 : μ^2≤1 := by nlinarith only [mul_nonneg hm (sub_nonneg.mpr hm₁),hm₁]
  have hb₀ : 0≤b := loc_nonneg ..
  have hmB := mul_le_mul hm2 (sine_cap hb₀ hs hB) (show 0≤jetSineBudget b by unfold jetSineBudget;positivity) zero_le_one
  obtain ⟨h₁,h₂⟩ := squareField_components_le_two g x hg s
  have hf := field_cap h₁ h₂ hb₀ hs hB
  change (∑ j, |pinnedIncidence d N j x| * jetSineBudget (e j))+μ^2*jetSineBudget b+
    jetFieldBudget _ _ b ≤ _
  linarith only [hI,hmB,hf]

theorem quarticTrigBudget_cap {μ t : ℝ} (hm : 0≤μ) (hm₁ : μ≤1) (ht : 0≤t) (ht₁ : t≤1)
    (g : Field d N) (s : ℝ) (x : Site d N) (h : AngularJet d N) (q : Site d N → ℝ)
    (hg : ∀ i, |g x i|≤1) {B : ℝ} (hB : 1≤B)
    (hs : localJetSize (h.first x) (h.second x) (h.third x) (q x)≤B)
    (he : ∀ e, pinnedIncidence d N e x≠0 →
      localJetSize (pinnedGradient h.first e) (pinnedGradient h.second e) (pinnedGradient h.third e) (pinnedGradient q e)≤B) :
    quarticTrigBudget g μ s t h q x ≤ t^5*((9*(d:ℝ)+15)*B^5) := by
  let v := quarticAngleAt t h q
  have hB₀ := zero_le_one.trans hB
  have hv : |v x|≤t*B := (scaledQuartic_bound ht ht₁ ..).trans (mul_le_mul_of_nonneg_left hs ht)
  have hx (e) (hb : pinnedIncidence d N e x≠0) : |pinnedGradient v e|≤t*B := by
    dsimp only [v];rw [quartic_pinnedGradient]
    exact (scaledQuartic_bound ht ht₁ ..).trans (mul_le_mul_of_nonneg_left (he e hb) ht)
  have power {z : ℝ} (hh : |z|≤t*B) (k : ℕ) : |z|^k≤t^k*B^k := by
    simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg z) hh k
  have hI := sum_incident_bound x (a:=fun e => 3*|pinnedGradient v e|^5) (K:=3*(t^5*B^5)) (by positivity)
    (fun e hh => mul_le_mul_of_nonneg_left (power (hx e hh) 5) (by norm_num))
  have hm2 : μ^2≤1 := by nlinarith only [mul_nonneg hm (sub_nonneg.mpr hm₁),hm₁]
  have h5 := power hv 5
  have h4 := (power hv 4).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (show 4≤5 by decide)) (pow_nonneg ht _))
  have hmass := mul_le_mul hm2 (mul_le_mul_of_nonneg_left h5 (by norm_num : (0:ℝ)≤3))
    (by positivity : 0≤3*|v x|^5) zero_le_one
  obtain ⟨ha,hf⟩ := squareField_components_le_two g x hg s
  have m4 := mul_le_mul ha (mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ)≤3))
    (by positivity : 0≤3*|v x|^4) (by norm_num : (0:ℝ)≤2)
  have m5 := mul_le_mul hf (mul_le_mul_of_nonneg_left h5 (by norm_num : (0:ℝ)≤3))
    (by positivity : 0≤3*|v x|^5) (by norm_num : (0:ℝ)≤2)
  have hf' := mul_le_mul_of_nonneg_left (add_le_add m4 m5) ht
  have h6 : t^6*B^5≤t^5*B^5 := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one ht ht₁ (show 5≤6 by decide)) (pow_nonneg hB₀ _)
  unfold quarticTrigBudget
  rw [abs_of_nonneg ht]
  change (∑ e, |pinnedIncidence d N e x| * (3*|pinnedGradient v e|^5)) + μ^2*(3*|v x|^5)+_ ≤ _
  linarith only [hI,hmass,hf',h6]

end
end RFHeisenberg
