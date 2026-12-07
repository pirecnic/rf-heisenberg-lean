import RFHeisenberg.MassiveHeatKernel

/-! # Massive Green estimates for signed lattice differences

Split the Laplace transform at half the spatial distance. The Gaussian
integral in the long-time term gains one inverse distance for each bond
difference, including two differences along the same axis.
-/

namespace RFHeisenberg.KilledWalk
open Real MeasureTheory Set
noncomputable section
variable {d : ℕ}

private theorem split_heat_integral {r p μ B A : ℝ} (hr : 0 < r) (hp : 1 < p)
    (hB : 0 ≤ B) (f : ℝ → ℝ)
    (hshort : ∀ τ, 0 < τ → τ ≤ r/2 → |f τ| ≤ A*exp (-r/16))
    (hlong : ∀ τ, 0 < τ → r ≤ 2*τ → |f τ| ≤
      B*exp (-μ*r/8)*(τ^(-p)*exp (-(r^2/32)/τ))) :
    |∫ τ in Ioi 0, f τ| ≤ r/2*(A*exp (-r/16)) +
      B*exp (-μ*r/8)*((32/r^2)^(p-1)*Gamma (p-1)) := by
  let R := r^2/32
  let g (τ : ℝ) := τ^(-p)*exp (-R/τ)
  let S := Ioc (0:ℝ) (r/2)
  let a := S.indicator (fun _ => A*exp (-r/16))
  let b := B*exp (-μ*r/8)
  have hR : 0 < R := by dsimp [R]; positivity
  have hb : 0 ≤ b := mul_nonneg hB (exp_pos _).le
  have hg : IntegrableOn g (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    change (∫ τ in Ioi 0, τ^(-p)*exp (-R/τ)) ≠ 0
    rw [inverse_gaussian_integral hp hR]
    exact (mul_pos (rpow_pos_of_pos (by positivity) _) (Gamma_pos_of_pos (sub_pos.mpr hp))).ne'
  have ha : IntegrableOn a (Ioi 0) := by
    apply Integrable.integrableOn
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact integrableOn_const (by simp [Real.volume_Ioc])
  have h : |∫ τ in Ioi 0, f τ| ≤ ∫ τ in Ioi 0, a τ + b*g τ := by
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun τ => abs_nonneg (f τ))) (ha.add (hg.const_mul b)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ ht
    have hτ : 0 < τ := ht
    by_cases hlt : τ ≤ r/2
    · rw [show a τ = A*exp (-r/16) from indicator_of_mem (show τ ∈ S from ⟨hτ,hlt⟩) _]
      exact (hshort τ hτ hlt).trans (le_add_of_nonneg_right (mul_nonneg hb (by dsimp [g]; positivity)))
    · rw [show a τ = 0 from indicator_of_notMem (show τ ∉ S from fun h => hlt h.2) _,zero_add]
      exact hlong τ hτ (by linarith [lt_of_not_ge hlt])
  have ha' : (∫ τ in Ioi 0, a τ) = r/2*(A*exp (-r/16)) := by
    rw [show (∫ τ in Ioi 0, a τ) = ∫ τ in Ioi 0 ∩ S, A*exp (-r/16) from setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (show S ⊆ Ioi 0 from fun _ hx => hx.1),setIntegral_const,
      Real.volume_real_Ioc_of_le (by positivity : 0 ≤ r/2),sub_zero,smul_eq_mul]
  rw [integral_add ha (hg.const_mul b),ha',integral_const_mul] at h
  change _ ≤ r/2*(A*exp (-r/16)) + b*(∫ τ in Ioi 0, τ^(-p)*exp (-R/τ)) at h
  rwa [inverse_gaussian_integral hp hR,show 1/R = 32/r^2 by dsimp [R]; ring] at h

private theorem greenDiff_uniform (hd : 2 < d) :
    ∃ U : ℝ, 0 < U ∧ ∀ {μ : ℝ}, 0 < μ → μ ≤ 1 → ∀ (hs : List (Grid d)) (z : Grid d),
      |latticeGreenDiff (μ^2) hs z| ≤ 2^hs.length * U := by
  obtain ⟨U,hU,hG⟩ := latticeMassiveGreen_M7 d hd
  refine ⟨U,hU,?_⟩
  intro μ hμ h₁ hs
  induction hs with
  | nil =>
    intro z
    let r := ‖fun i => (z i : ℝ)‖
    have hp : 0 ≤ latticeMassiveGreen (μ^2) 0 z := by
      unfold latticeMassiveGreen
      exact mul_nonneg (by positivity) (tsum_nonneg (fun n => mul_nonneg (by positivity) (freeProbability_nonneg ..)))
    have h := hG hμ h₁ z
    have he : exp (-μ*r/8) ≤ 1 := exp_le_one_iff.mpr (by
      have hr : 0 ≤ r := norm_nonneg _
      nlinarith [mul_nonneg hμ.le hr])
    have hd' : (2:ℝ) < d := by exact_mod_cast hd
    have hrp : (1+r)^(2-(d:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (fun i => (z i : ℝ))]) (by linarith)
    simp only [latticeGreenDiff,List.length_nil,pow_zero,one_mul,abs_of_nonneg hp]
    exact h.trans ((mul_le_of_le_one_right (mul_nonneg hU.le (rpow_nonneg (by positivity) _)) he).trans
      (mul_le_of_le_one_right hU.le hrp))
  | cons s hs ih =>
    intro z
    calc
      _ ≤ _ := abs_sub (latticeGreenDiff (μ^2) hs (z+s)) (latticeGreenDiff (μ^2) hs z)
      _ ≤ _ := (add_le_add (ih _) (ih z)).trans_eq (by rw [List.length_cons,pow_succ]; ring)

private theorem package_decay (D : ℕ) (hD : 2 < D) (A B U : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ r g : ℝ}, 0 < μ → μ ≤ 1 → 0 ≤ r → g ≤ U →
      (4 ≤ r → g ≤ r/2*(A*exp (-r/16)) +
        B*exp (-μ*r/8)*((32/r^2)^((D:ℝ)/2-1)*Gamma ((D:ℝ)/2-1))) →
      g ≤ C*(1+r)^(2-(D:ℝ))*exp (-μ*r/32) := by
  let q := (D:ℝ)/2-1
  let e := 2-(D:ℝ)
  let a := A*(32:ℝ)^D * D.factorial
  let b := B*((32:ℝ)^q * Gamma q)
  have hD' : (2:ℝ)<D := by exact_mod_cast hD
  have hq : 0 < q := by dsimp [q]; linarith
  have he : e ≤ 0 := by dsimp [e]; linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let Cfar := (a+b)*(2:ℝ)^(-e)
  let Cnear := U*((5:ℝ)^e * exp (-1))⁻¹
  refine ⟨1+max Cnear Cfar,by
    have hf : 0 ≤ Cfar := by dsimp [Cfar]; positivity
    linarith [le_max_right Cnear Cfar],?_⟩
  intro μ r g hμ h₁ hr hg hs
  have hall : 0 ≤ (1+r)^e * exp (-μ*r/32) := by positivity
  have monotone (C : ℝ) (h : C ≤ max Cnear Cfar) :
      C*((1+r)^e*exp (-μ*r/32)) ≤ (1+max Cnear Cfar)*(1+r)^e*exp (-μ*r/32) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hall
  change g ≤ _*(1+r)^e*exp (-μ*r/32)
  by_cases hfar : 4 ≤ r
  · have hr' : 0 < r := by linarith
    have h1r : 1 ≤ r := by linarith
    have hshort : r/2*(A*exp (-r/16)) ≤ a*r^e*exp (-μ*r/32) := by
      have ht := Real.pow_div_factorial_le_exp (r/32) (by positivity) D
      have hp : r^(D-2)*(r/2) ≤ r^D := by
        calc
          _ ≤ r^(D-2)*r := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = r^(D-2+1) := (pow_succ _ _).symm
          _ ≤ _ := pow_le_pow_right₀ h1r (by omega)
      have hA' : r^D ≤ (32:ℝ)^D * D.factorial * exp (r/32) := by
        rw [div_pow] at ht
        field_simp at ht
        linarith
      have he' : r^e = (r^(D-2))⁻¹ := by
        rw [show e = -((D-2:ℕ):ℝ) by dsimp [e]; rw [Nat.cast_sub (by omega)]; norm_num,
          Real.rpow_neg hr'.le,Real.rpow_natCast]
      have hmid : r/2 ≤ ((32:ℝ)^D * D.factorial)*r^e*exp (r/32) := by
        rw [he', show ((32:ℝ)^D * D.factorial)*(r^(D-2))⁻¹ * exp (r/32) =
          ((32:ℝ)^D*D.factorial*exp (r/32))/r^(D-2) by ring]
        exact (le_div_iff₀' (pow_pos hr' (D-2))).mpr (hp.trans hA')
      calc
        _ ≤ (((32:ℝ)^D * D.factorial)*r^e*exp (r/32))*(A*exp (-r/16)) :=
          mul_le_mul_of_nonneg_right hmid (by positivity)
        _ = a*r^e*exp (-r/32) := by
          rw [show -r/32 = r/32+(-r/16) by ring,exp_add]
          dsimp [a]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right h₁ hr])) (by positivity)
    have hlong : B*exp (-μ*r/8)*((32/r^2)^q*Gamma q) ≤ b*r^e*exp (-μ*r/32) := by
      have hpow : (32/r^2)^q = (32:ℝ)^q * r^e := by
        rw [Real.div_rpow (by norm_num) (sq_nonneg r),← Real.rpow_natCast_mul hr,
          div_eq_mul_inv,← Real.rpow_neg hr]
        congr 2
        dsimp [e,q]; ring
      rw [hpow]
      calc
        _ = b*r^e*exp (-μ*r/8) := by dsimp [b]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [mul_pos hμ hr'])) (by positivity)
    have hp : r^e ≤ (2:ℝ)^(-e)*(1+r)^e := by
      have hh := Real.rpow_le_rpow_of_nonpos (show 0 < 1+r by linarith)
        (show 1+r ≤ 2*r by linarith) he
      rw [Real.mul_rpow (by norm_num) hr] at hh
      rw [Real.rpow_neg (by norm_num),← div_eq_inv_mul]
      exact (le_div_iff₀' (by positivity)).mpr hh
    apply (hs hfar).trans
    apply (add_le_add hshort hlong).trans
    apply le_trans _ (monotone Cfar (le_max_right _ _))
    calc
      _ = (a+b)*r^e*exp (-μ*r/32) := by ring
      _ ≤ (a+b)*((2:ℝ)^(-e)*(1+r)^e)*exp (-μ*r/32) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        exact mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by dsimp [Cfar]; ring
  · have hw : (5:ℝ)^e*exp (-1) ≤ (1+r)^e * exp (-μ*r/32) :=
      mul_le_mul (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) he)
        (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right h₁ hr])) (exp_pos _).le
        (by positivity)
    apply hg.trans
    apply le_trans _ (monotone Cnear (le_max_left _ _))
    have hpos : 0 < (5:ℝ)^e*exp (-1) := by positivity
    calc
      U = Cnear*((5:ℝ)^e*exp (-1)) := by dsimp [Cnear]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (by dsimp [Cnear]; positivity)

/-- Integrating the two time ranges gives an explicit bound for the
actual iterated resolvent difference at a specified lattice site. -/
theorem latticeGreenDiff_spatial (hd : 2 < d) {μ : ℝ} (hμ : 0 < μ) (ss : List (Direction d))
    (hn : ss.length ≤ 2) (z : Grid d) (j : Fin d) (hr : 4 ≤ |(z j : ℝ)|) :
    let r := |(z j : ℝ)|
    let p := ((d:ℝ)+ss.length)/2
    |latticeGreenDiff (μ^2) (ss.map (step 0)) z| ≤
      r/2*((2:ℝ)^ss.length*exp (-r/16)) + (16:ℝ)^ss.length*(√(π/8))^d * exp (-μ*r/8) *
        ((32/r^2)^(p-1)*Gamma (p-1)) := by
  let r := |(z j : ℝ)|
  let p := ((d:ℝ)+ss.length)/2
  have hd' : (2:ℝ)<d := by exact_mod_cast hd
  have hp : 1 < p := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) ss.length]
  rw [latticeGreenDiff_laplace (sq_pos_of_pos hμ) (by omega)]
  apply split_heat_integral (by linarith only [hr]) hp (by positivity)
  · intro τ hτ ht
    rw [abs_mul,abs_of_pos (exp_pos _)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg μ)) hτ.le))).trans
    exact latticeHeatDiff_short j hτ ss hn z hr ht
  · intro τ hτ ht
    rw [abs_mul,abs_of_pos (exp_pos _)]
    simpa only [p,neg_div] using latticeHeatDiff_long_mass (μ := μ) j hτ ss hn z ht

private theorem greenDiff_fixed_order (d : ℕ) (hd : 2 < d) (k : ℕ) (hk : k ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ}, 0 < μ → μ ≤ 1 → ∀ (ss : List (Direction d)), ss.length = k →
      ∀ z : Grid d, let r := ‖fun i => (z i : ℝ)‖
      |latticeGreenDiff (μ^2) (ss.map (step 0)) z| ≤ C*(1+r)^(2-(d:ℝ)-k)*exp (-μ*r/32) := by
  obtain ⟨U,hU,huni⟩ := greenDiff_uniform (d := d) hd
  obtain ⟨C,hC,hpack⟩ := package_decay (d+k) (by omega) (2^k)
    (16^k*(√(π/8))^d) (2^k*U) (by positivity) (by positivity) (by positivity)
  refine ⟨C,hC,?_⟩
  intro μ hμ h₁ ss hlen z
  let r := ‖fun i => (z i : ℝ)‖
  have huni' := huni hμ h₁ (ss.map (step 0)) z
  rw [List.length_map,hlen] at huni'
  change _ ≤ C*(1+r)^(2-(d:ℝ)-k)*exp (-μ*r/32)
  rw [show 2-(d:ℝ)-k = 2-((d+k:ℕ):ℝ) by push_cast; ring]
  apply hpack hμ h₁ (norm_nonneg _) huni'
  intro hfar
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |(z i : ℝ)|)
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have hrj : r = |(z j : ℝ)| := le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (fun i => hj i (Finset.mem_univ _)))
    (norm_le_pi_norm (fun i => (z i : ℝ)) j)
  have h := latticeGreenDiff_spatial hd hμ ss (hlen.trans_le hk) z j (hrj ▸ hfar)
  simpa only [Nat.cast_add,← hrj,hlen] using h

/-- A single dimension-dependent constant works for all first and second
signed differences in (M.7), as well as for the undifferentiated kernel.
The estimate includes zero displacement, opposite axes and repeated axes. -/
theorem latticeGreenDiff_M7 (d : ℕ) (hd : 2 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ}, 0 < μ → μ ≤ 1 → ∀ (ss : List (Direction d)),
      ss.length ≤ 2 → ∀ z : Grid d, let r := ‖fun i => (z i : ℝ)‖
      |latticeGreenDiff (μ^2) (ss.map (step 0)) z| ≤
        C*(1+r)^(2-(d:ℝ)-ss.length)*exp (-μ*r/32) := by
  have h (k : Fin 3) := greenDiff_fixed_order d hd k.val (by omega)
  choose C hp hb using h
  let S := ∑ k : Fin 3, C k
  have hle (k : Fin 3) : C k ≤ S := Finset.single_le_sum (fun l _ => (hp l).le) (Finset.mem_univ k)
  refine ⟨S,(hp 0).trans_le (hle 0),?_⟩
  intro μ hμ h₁ ss hn z
  let k : Fin 3 := ⟨ss.length,by omega⟩
  apply (hb k hμ h₁ ss rfl z).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hle k) (by positivity)) (exp_pos _).le

end
end RFHeisenberg.KilledWalk
