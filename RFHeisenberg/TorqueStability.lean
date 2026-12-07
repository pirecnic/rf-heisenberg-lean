import RFHeisenberg.PhysicalRawTorqueMoments

/-! Sitewise stability of the physical massless torque when endpoint
corrections are changed in one and the same sample. -/
namespace RFHeisenberg
open Real Set MeasureTheory
noncomputable section
variable {d N : ℕ}

private theorem trig_lipschitz (a b : ℝ) : |sin a-sin b|≤|a-b| ∧ |cos a-cos b|≤|a-b| := by
  constructor
  · simpa only [Real.norm_eq_abs,one_mul] using
      (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le (f:=sin)
      (fun z _ => differentiableAt_sin) (C:=1)
      (fun z _ => by simpa [(hasDerivAt_sin z).deriv] using abs_cos_le_one z)
      (Set.mem_univ b) (Set.mem_univ a)
  · simpa only [Real.norm_eq_abs,one_mul] using
      (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le (f:=cos)
      (fun z _ => differentiableAt_cos) (C:=1)
      (fun z _ => by simpa [(hasDerivAt_cos z).deriv] using abs_sin_le_one z)
      (Set.mem_univ b) (Set.mem_univ a)

private theorem transverse_lipschitz (g : Field d N) (x : Site d N) (hg : ∀ i, |g x i|≤1) (a b : ℝ) :
    |transverse g a x-transverse g b x| ≤ 2*|a-b| := by
  obtain ⟨hs,hc⟩ := trig_lipschitz a b
  have he : transverse g a x-transverse g b x =
      -(g x 0)*(sin a-sin b)+g x 1*(cos a-cos b) := by unfold transverse;ring
  rw [he]
  apply (abs_add_le ..).trans
  simp only [abs_mul,abs_neg]
  have h₁ := mul_le_mul (hg 0) hs (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul (hg 1) hc (abs_nonneg _) zero_le_one
  linarith only [h₁,h₂]

def torqueReplacementWeight (x y : Site d N) := incidentNeighborWeight x y + (if y=x then (2:ℝ) else 0)

theorem torqueReplacementWeight_nonneg (x y : Site d N) : 0 ≤ torqueReplacementWeight x y :=
  add_nonneg (incidentNeighborWeight_nonneg x y) (by split <;> norm_num)

theorem torqueReplacementWeight_mass (x : Site d N) : ∑ y, torqueReplacementWeight x y ≤ 6*(d:ℝ)+2 := by
  simpa [torqueReplacementWeight,Finset.sum_add_distrib] using add_le_add_right (incidentNeighborWeight_mass x) 2

theorem massless_torque_replacement (g : Field d N) (x : Site d N) (hg : ∀ i, |g x i|≤1)
    {t : ℝ} (ht : |t|≤1) (s : ℝ) (u v : Site d N → ℝ) :
    |masslessAngularStationarity g t s u x-masslessAngularStationarity g t s v x| ≤
      ∑ y, torqueReplacementWeight x y * |u y-v y| := by
  let Δ (y : Site d N) := |u y-v y|
  let D (e : PinnedEdgeSlot d N) := sin (pinnedGradient u e)-sin (pinnedGradient v e)
  have he (e) : |D e|≤∑ y, |pinnedIncidence d N e y| * Δ y := by
    apply (trig_lipschitz _ _).1.trans
    simp only [←pinnedIncidence_mulVec,Matrix.mulVec,dotProduct,←Finset.sum_sub_distrib,←mul_sub,Δ,←abs_mul]
    exact Finset.abs_sum_le_sum_abs _ _
  have hB : |∑ e, pinnedIncidence d N e x*D e|≤∑ y, incidentNeighborWeight x y*Δ y := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp only [incidentNeighborWeight,Finset.sum_mul,mul_assoc,abs_mul]
    rw [Finset.sum_comm (s:=Finset.univ (α:=Site d N))]
    simp only [←Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (he e) (abs_nonneg _)
  have hF := transverse_lipschitz g x hg (s+u x) (s+v x)
  rw [add_sub_add_left_eq_sub] at hF
  have hfield := mul_le_mul ht hF (abs_nonneg _) zero_le_one
  have eqn : masslessAngularStationarity g t s u x-masslessAngularStationarity g t s v x =
      (∑ e, pinnedIncidence d N e x * D e)-t*(transverse g (s+u x) x-transverse g (s+v x) x) := by
    simp only [masslessAngularStationarity,D,mul_sub,Finset.sum_sub_distrib];ring
  rw [eqn]
  apply (abs_sub ..).trans
  rw [abs_mul]
  simp only [torqueReplacementWeight,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,one_mul] at ⊢ hfield
  exact add_le_add hB hfield

theorem local_weighted_moments (x : Site d N) (v : ℕ) (Y : Site d N → Field d N → ℝ)
    (hy : ∀ y, Continuous (Y y)) (hY : ∀ y g, 0≤Y y g) {C : ℝ} (hC : 0≤C)
    (H : ∀ y, (∫ g, (Y y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C) :
    (∫ g, (∑ y, torqueReplacementWeight x y * Y y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤
      ((6*(d:ℝ)+2)*max 1 C)^(2*v+2) := by
  let n := 2*v+2
  have hn : 0<n := by dsimp [n];omega
  let w := torqueReplacementWeight x
  let K := max 1 C
  have hK : 1≤K := le_max_left .. 
  have hK₀ := zero_le_one.trans hK
  have hCK : C≤K^n := (le_max_right 1 C).trans (by simpa only [pow_one] using pow_le_pow_right₀ hK hn)
  have h (y) : (∫ g, (w y*Y y g)^n ∂squareFieldLaw (Site d N) 1)≤(w y*K)^n := by
    simp only [mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((H y).trans hCK) (pow_nonneg (torqueReplacementWeight_nonneg ..) _)
  have hs := moment_sum_le (squareFieldLaw (Site d N) 1) n hn (fun y g => w y*Y y g)
    (fun y => w y*K) (fun y => mul_nonneg (torqueReplacementWeight_nonneg ..) hK₀)
    (fun y g => mul_nonneg (torqueReplacementWeight_nonneg ..) (hY y g))
    (fun y => integrable_continuous_square (by norm_num) ((continuous_const.mul (hy y)).pow n)) h
  rw [← Finset.sum_mul] at hs
  exact hs.trans (pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun y _ => torqueReplacementWeight_nonneg x y) hK₀)
    (mul_le_mul_of_nonneg_right (torqueReplacementWeight_mass x) hK₀) n)

end
end RFHeisenberg
