import RFHeisenberg.SecondResponseMoments

/-! # Three angular samples control all derivatives of a second harmonic -/

namespace RFHeisenberg
open Real MeasureTheory
noncomputable section

theorem harmonic_sample_moment {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (f : Ω → ℝ → ℝ) (k n : ℕ) (M : ℝ)
    (hform : ∀ g s, f g s = (f g 0+f g (π/2))/2+(f g 0-f g (π/2))/2*cos (2*s) +
      (2*f g (π/4)-f g 0-f g (π/2))/2*sin (2*s))
    (hm : ∀ t, Measurable (fun g => f g t))
    (hi : ∀ t, Integrable (fun g => |f g t|^n) ν)
    (hM : ∀ t, (∫ g, |f g t|^n ∂ν) ≤ M) :
    let S := fun g => ⨆ s : ℝ, |iteratedDeriv k (f g) s|
    Integrable (fun g => (S g)^n) ν ∧ (∫ g, (S g)^n ∂ν) ≤ 3*(4*(2:ℝ)^k)^n*M := by
  let s : Fin 3 → ℝ := ![0,π/2,π/4]
  let m (g : Ω) := Finset.univ.sup' Finset.univ_nonempty (fun i => |f g (s i)|)
  let A (g : Ω) := (f g 0+f g (π/2))/2
  let B (g : Ω) := (f g 0-f g (π/2))/2
  let C (g : Ω) := (2*f g (π/4)-f g 0-f g (π/2))/2
  let b := 4*(2:ℝ)^k
  let S (g : Ω) := ⨆ t : ℝ, |iteratedDeriv k (f g) t|
  have hfun (g) : f g = fun t => A g+B g*cos (2*t)+C g*sin (2*t) := funext (hform g)
  have hder (g) := congrArg (iteratedDeriv k) (hfun g) |>.trans (harmonic_deriv k (A g) (B g) (C g))
  have hma : Measurable A := ((hm 0).add (hm _)).div_const _
  have hmb : Measurable B := ((hm 0).sub (hm _)).div_const _
  have hmc : Measurable C := (((measurable_const.mul (hm _)).sub (hm _)).sub (hm _)).div_const _
  have hc (g) : Continuous (fun t => |iteratedDeriv k (f g) t|) := by rw [hder]; fun_prop
  have hmeas (t : ℝ) : Measurable (fun g => |iteratedDeriv k (f g) t|) := by
    simp only [congrFun (hder _) t]
    by_cases hk : k=0 <;> simp only [hk,if_true,if_false,zero_add]
      <;> fun_prop
  have hmax (g) (i : Fin 3) : |f g (s i)| ≤ m g :=
    Finset.le_sup' (fun j => |f g (s j)|) (Finset.mem_univ i)
  have hnon (g) : 0 ≤ m g := (abs_nonneg _).trans (hmax g 0)
  have hbound (g t) : |iteratedDeriv k (f g) t| ≤ b*m g := by
    have a := abs_le.mp (hmax g 0)
    have c := abs_le.mp (hmax g 1)
    have e := abs_le.mp (hmax g 2)
    change -m g ≤ f g 0 ∧ f g 0 ≤ m g at a
    change -m g ≤ f g (π/2) ∧ f g (π/2) ≤ m g at c
    change -m g ≤ f g (π/4) ∧ f g (π/4) ≤ m g at e
    have ha : |if k=0 then A g else 0| ≤ m g := by
      split_ifs
      · rw [abs_le]; dsimp [A]; constructor <;> linarith
      · simpa using hnon g
    have hb : |B g| ≤ m g := by rw [abs_le]; dsimp [B]; constructor <;> linarith
    have hC : |C g| ≤ 2*m g := by rw [abs_le]; dsimp [C]; constructor <;> linarith
    let a := 2*t+(k:ℝ)*(π/2)
    have htr := (abs_add_le (B g*cos a) (C g*sin a)).trans (show
        |B g*cos a|+|C g*sin a| ≤ m g*1+(2*m g)*1 by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul hb (abs_cos_le_one _) (abs_nonneg _) (hnon g))
        (mul_le_mul hC (abs_sin_le_one _) (abs_nonneg _) (by linarith [hnon g])))
    rw [hder]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (pow_nonneg (by norm_num : 0≤(2:ℝ)) k)]
    apply (add_le_add ha (mul_le_mul_of_nonneg_left htr (pow_nonneg (by norm_num : 0≤(2:ℝ)) k))).trans
    dsimp only [b]
    nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=k)) (hnon g)]
  have hSm : Measurable S := by
    have he (g) : S g = ⨆ t : ℚ, |iteratedDeriv k (f g) (t:ℝ)| := by
      have hbq : BddAbove (Set.range (fun t : ℚ => |iteratedDeriv k (f g) (t:ℝ)|)) :=
        ⟨_,Set.forall_mem_range.mpr (fun t => hbound g (t:ℝ))⟩
      apply le_antisymm
      · apply ciSup_le
        have hcl := isClosed_le (hc g) (continuous_const (y:=⨆ t : ℚ, |iteratedDeriv k (f g) (t:ℝ)|))
        intro t
        apply hcl.closure_subset_iff.mpr _ (Rat.denseRange_cast t)
        rintro _ ⟨u,rfl⟩
        exact le_ciSup hbq u
      · apply ciSup_le; intro t
        exact le_ciSup ⟨_,Set.forall_mem_range.mpr (hbound g)⟩ (t:ℝ)
    rw [show S = _ from funext he]
    exact Measurable.iSup (fun t : ℚ => hmeas t)
  have hs (g) : 0 ≤ S g := (abs_nonneg _).trans
    (le_ciSup ⟨_,Set.forall_mem_range.mpr (hbound g)⟩ (0:ℝ))
  have hpay (g) : (S g)^n ≤ b^n * ∑ i, |f g (s i)|^n := by
    obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |f g (s i)|)
    have h := pow_le_pow_left₀ (hs g) (ciSup_le (hbound g)) n
    change (S g)^n ≤ (b*m g)^n at h
    rw [mul_pow,show m g = _ from he] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (s:=Finset.univ)
      (fun j _ => pow_nonneg (abs_nonneg (f g (s j))) n) (Finset.mem_univ i)) (by dsimp [b]; positivity))
  have hI := (integrable_finset_sum Finset.univ (fun i _ => hi (s i))).const_mul (b^n)
  have hsI : Integrable (fun g => S g^n) ν := hI.mono' (hSm.pow_const n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => by
      change ‖S g^n‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hs g) n)]
      exact hpay g)
  refine ⟨hsI,(integral_mono hsI hI hpay).trans ?_⟩
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => hi (s i))]
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hM (s i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at H
  calc _ ≤ b^n*(3*M) := mul_le_mul_of_nonneg_left H (by dsimp [b]; positivity)
       _ = _ := by dsimp [b]; ring

end
end RFHeisenberg
