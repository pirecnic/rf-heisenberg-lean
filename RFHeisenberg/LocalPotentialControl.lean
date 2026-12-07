import RFHeisenberg.PhysicalPotentialEstimate
import RFHeisenberg.LocalFieldIndependence

/-! The NF.3 and NF.4 majorants can be chosen to read only a ball of
radius r+1. Conditional averaging is applied to a continuous majorant;
the physical angular cutoff itself need not be continuous in the field. -/
namespace RFHeisenberg
noncomputable section
open Real Function MeasureTheory Metric Set
variable {d N : ℕ}

theorem readRadius_self (x : Site d N) : responseRadius x x=0 := by
  simp [responseRadius,gridRadius]
  exact Nat.le_zero.mp (Finset.sup_le (fun _ _ => le_rfl))

theorem readRadius_adjacent {x y : Site d N} {i : Fin d} (h : nextSite x i=some y) :
    responseRadius x y≤1 ∧ responseRadius y x≤1 := by
  unfold nextSite at h
  split at h
  · cases h
    constructor <;> unfold responseRadius gridRadius <;> apply Finset.sup_le <;> intro j hj <;>
      by_cases hji : j=i
    all_goals first | subst j; simp [KilledWalk.gridSite] | simp [KilledWalk.gridSite,Function.update_of_ne hji]
  · contradiction

private theorem radius_edge {e : PinnedEdgeSlot d N} {z : Site d N} (he : edgeNext e=some z) :
    responseRadius e.1 z≤1 ∧ responseRadius z e.1≤1 := by
  unfold edgeNext at he
  split at he
  · exact readRadius_adjacent he
  · contradiction

/-- Physical potential as an entire angular function, including the primitives
from incoming bonds, when two fields agree on the enlarged read ball. -/
theorem sitePotential_reads (μ t δ : ℝ) (r : ℕ) (x : Site d N) (g h : Field d N)
    (he : ∀ y, responseRadius x y≤r+1 → g y=h y) :
    sitePotential g t (fun y => acceptedLocalCorrection μ t δ r y g) x =
    sitePotential h t (fun y => acceptedLocalCorrection μ t δ r y h) x := by
  let U := fun y => acceptedLocalCorrection μ t δ r y g
  let V := fun y => acceptedLocalCorrection μ t δ r y h
  have hv (y) (hy : responseRadius x y≤1) : U y=V y := by
    apply acceptedLocalCorrection_reads
    intro z hz
    apply he
    have := responseRadius_triangle x y z
    omega
  have hx : U x=V x := hv x (by rw [readRadius_self];omega)
  have hg := he x (by rw [readRadius_self];omega)
  have hE (e : PinnedEdgeSlot d N) (s : ℝ) : endpointOnSite U e x s=endpointOnSite V e x s := by
    by_cases ha : e.1=x ∨ edgeNext e=some x
    · have hu : U e.1=V e.1 := by
        rcases ha with h|h
        · simpa only [h] using hx
        · exact hv _ (radius_edge h).2
      have hl : otherLift U e=otherLift V e := by
        funext z
        cases H : edgeNext e with
        | none => simp [otherLift,H]
        | some y =>
          have hy : U y=V y := by
            rcases ha with h|h
            · apply hv
              simpa only [← h] using (radius_edge H).1
            · rw [H,Option.some.injEq] at h
              simpa only [h] using hx
          simp [otherLift,H,hy]
      have hsite : siteLift U e.1=siteLift V e.1 := by funext a;simp only [siteLift,hu]
      simp only [endpointOnSite,hsite,hl,hu]
    · have h₁ : e.1≠x := fun h => ha (Or.inl h)
      have h₂ : edgeNext e≠some x := fun h => ha (Or.inr h)
      simp [endpointOnSite,h₁,h₂]
  have hraw (s) : sitePotentialRaw g t U x s=sitePotentialRaw h t V x s := by
    simp only [sitePotentialRaw,siteLift,longitudinal,hg,hx,hE]
  funext s
  change sitePotential g t U x s = sitePotential h t V x s
  unfold sitePotential
  simp only [hraw]

/-- The enlarged ball supplies a continuous finite-read, volume-uniform
majorant for the centered physical force at every angle simultaneously. -/
theorem local_potential_force (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
    ∀ (r : ℕ) (x : Site d N), ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g,0≤Y g) ∧
      (∀ g h, (∀ y, responseRadius x y≤r+1 → g y=h y) → Y g=Y h) ∧
      (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C ∧
      ∀ (g : Field d N), (∀ i, |g x i|≤1) → ∀ s,
        |deriv (sitePotential g t (fun y => acceptedLocalCorrection μ t δ r y g) x) s -
          t^4*massiveFourthCoefficient d N (μ^2) x*sin (4*s)| ≤
        siteTorqueErrorScale N r μ t*Y g := by
  obtain ⟨C,hC,H⟩ := physical_potential_force d hd hδ v
  refine ⟨C,hC,?_⟩
  intro N μ t hm hμ hN ht ht₁ r x
  obtain ⟨W,hW,hW₀,hforce,hI⟩ := H hm hμ hN ht ht₁ r x
  let ν := squareFieldLaw (Site d N) 1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  let mix := readBallField x (r+1)
  let Y (g : Field d N) := ∫ k, W (mix g k) ∂ν
  refine ⟨Y,readBall_mean_continuous x (r+1) W hW,fun g => integral_nonneg (fun k => hW₀ _),?_,
    (readBall_nonnegative_moment x (r+1) (2*v+2) W hW hW₀).trans hI,?_⟩
  · intro g h he
    have eq k : mix g k=mix h k := by
      funext y
      by_cases hy : responseRadius x y≤r+1 <;> simp [mix,readBallField,hy,he]
    simp only [Y,eq]
  · intro g hg s
    let R := siteTorqueErrorScale N r μ t
    let F (j : Field d N) := deriv (sitePotential j t (fun y => acceptedLocalCorrection μ t δ r y j) x) s
    let a := t^4*massiveFourthCoefficient d N (μ^2) x*sin (4*s)
    have he (k : Field d N) (y) (hy : responseRadius x y≤r+1) : mix g k y=g y := by
      simp [mix,readBallField,hy]
    have hi (k : Field d N) : |F g-a|≤R*W (mix g k) := by
      have hx := he k x (by rw [readRadius_self];omega)
      have Hk := hforce (mix g k) (by simpa only [hx] using hg) s
      simpa only [F,a,R,sitePotential_reads μ t δ r x (mix g k) g (he k)] using Hk
    have hc : Continuous (fun k => W (mix g k)) := by
      apply hW.comp
      apply continuous_pi
      intro y
      by_cases hy : responseRadius x y≤r+1 <;> simp [mix,readBallField,hy,continuous_const,continuous_apply]
    have HH := integral_mono (μ:=ν) (integrable_const |F g-a|)
      ((integrable_continuous_square (by norm_num) hc).const_mul R) hi
    simpa [Y,integral_const_mul] using HH

private theorem axisPotential_periodic (a : ℝ) : Periodic (axisPotential a) (2*π) := by
  intro s
  rw [axisPotential,axisPotential, mul_add,show (4:ℝ)*(2*π)=2*π+2*π+2*π+2*π by ring]
  simp [← add_assoc,Real.cos_add_two_pi]

private theorem axisPotential_at_axis (a : ℝ) (i : Fin 4) :
    axisPotential a (i.val*(π/2))=0 := by
  have h : (4:ℝ)*(i.val*(π/2))=i.val*(2*π) := by ring
  simp [axisPotential,h]

private theorem four_axis_estimate (V : ℝ → ℝ) (a ε : ℝ)
    (hP : Periodic V (2*π)) (hD : ∀ s, DifferentiableAt ℝ V s)
    (hF : ∀ s, |deriv V s-a*sin (4*s)|≤ε)
    (hZ : (∑ i : Fin 4, V (i.val*(π/2)))=0) (s : ℝ) :
    |V s-axisPotential a s|≤3*π*ε := by
  let E (z : ℝ) := V z-axisPotential a z
  have hε : 0≤ε := (abs_nonneg _).trans (hF 0)
  have hder z : HasDerivAt E (deriv V z-a*sin (4*z)) z :=
    (hD z).hasDerivAt.sub (axisPotential_deriv a z)
  have hbase (z : ℝ) : |E z-E 0| ≤ ε*|z| := by
    have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f:=E) (fun y _ => (hder y).differentiableAt) (C:=ε)
      (fun y _ => by rw [(hder y).deriv,Real.norm_eq_abs];exact hF y)
      (x:=0) (y:=z) (mem_univ _) (mem_univ _)
    simpa only [Real.norm_eq_abs,sub_zero] using h
  have hax (i : Fin 4) : |E (i.val*(π/2))-E 0|≤ε*(2*π) := by
    apply (hbase _).trans
    apply mul_le_mul_of_nonneg_left _ hε
    rw [abs_of_nonneg (by positivity)]
    have hi : (i.val:ℝ)≤4 := by exact_mod_cast i.isLt.le
    nlinarith only [mul_le_mul_of_nonneg_right hi Real.pi_pos.le]
  have hsum : (∑ i : Fin 4, E (i.val*(π/2)))=0 := by
    simpa only [E,axisPotential_at_axis,sub_zero] using hZ
  have hzero : |E 0|≤ε*(2*π) := by
    have hh := (Finset.abs_sum_le_sum_abs (fun i : Fin 4 => E (i.val*(π/2))-E 0) Finset.univ).trans
      (Finset.sum_le_sum fun i _ => hax i)
    simp only [Finset.sum_sub_distrib,hsum,zero_sub,abs_neg,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,abs_mul] at hh
    norm_num only [abs_of_pos (by norm_num : 0<(4:ℝ))] at hh
    linarith
  have hPer : Periodic E (2*π) := hP.sub (axisPotential_periodic a)
  let z := (s:Real.Angle).toReal
  have hz : E z=E s := by
    obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.coe_toReal (s:Real.Angle))
    rw [show z=s+(k:ℝ)*(2*π) by dsimp only [z];linarith,hPer.int_mul k s]
  have hs := (hbase z).trans (mul_le_mul_of_nonneg_left (Real.Angle.abs_toReal_le_pi _) hε)
  change |E s|≤_
  rw [← hz]
  calc
    |E z| = |(E z-E 0)+E 0| := by rw [sub_add_cancel]
    _ ≤ |E z-E 0|+|E 0| := abs_add_le _ _
    _ ≤ ε*π+ε*(2*π) := add_le_add hs hzero
    _ = _ := by ring

/-- NF.4 for the actual four-axis-centered site potential. The same random
majorant controls all candidate labels and reads only the enlarged ball. -/
theorem local_potential_value (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
    ∀ (r : ℕ) (x : Site d N), ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g,0≤Y g) ∧
      (∀ g h, (∀ y, responseRadius x y≤r+1 → g y=h y) → Y g=Y h) ∧
      (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C ∧
      ∀ (g : Field d N), (∀ i, |g x i|≤1) → ∀ s,
        |sitePotential g t (fun y => acceptedLocalCorrection μ t δ r y g) x s-
          axisPotential (t^4*massiveFourthCoefficient d N (μ^2) x) s| ≤
        siteTorqueErrorScale N r μ t*Y g := by
  obtain ⟨C,hC,H⟩ := local_potential_force d hd hδ v
  refine ⟨(3*π)^(2*v+2)*C,by positivity,?_⟩
  intro N μ t hm hμ hN ht ht₁ r x
  obtain ⟨W,hW,hW₀,hread,hI,hF⟩ := H hm hμ hN ht ht₁ r x
  refine ⟨fun g => (3*π)*W g,continuous_const.mul hW,fun g => mul_nonneg (by positivity) (hW₀ _),
    fun g h he => congrArg _ (hread g h he),?_,?_⟩
  · simp only [mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hI (by positivity)
  · intro g hg s
    let u y := acceptedLocalCorrection μ t δ r y g
    let V := sitePotential g t u x
    have H := physical_sitePotential_derivative g t u
      (fun y => acceptedLocalCorrection_C1 (by omega) ..) (fun y => acceptedCorrection_periodic μ t δ r y g) x
    have hZ : (∑ i : Fin 4, V (i.val*(π/2)))=0 := by
      simp only [V,sitePotential,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring
    exact (four_axis_estimate V _ _ H.1 (fun z => (H.2 z).differentiableAt) (hF g hg) hZ s).trans_eq (by ring)

end
end RFHeisenberg
