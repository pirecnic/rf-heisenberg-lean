import RFHeisenberg.SquarePolynomialMoments
import RFHeisenberg.QuarticTorqueField
import RFHeisenberg.SecondResponse
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Uniform moments of the physical quadratic angular response in (NF.2) -/

namespace RFHeisenberg
open MeasureTheory Real
noncomputable section
variable {d N : ℕ}

theorem physical_second_even_moment (hd : 5 ≤ d) (μ s : ℝ) (x : Site d N) (v : ℕ) :
    (∫ g, ((pinnedAngularJet g μ s).second x)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤
      ((coordinateDamping v)⁻¹^4 * (32*5.2^2))^(v+1) := by
  obtain ⟨P,hP,he⟩ := exists_homogeneous_angular_second μ s x
  have h := square_polynomial_even_moment P 2 hP.totalDegree_le (by decide) v
  dsimp only at h
  simp_rw [he] at h
  apply h.trans
  have hρ := (coordinateDamping_pos v).le
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) (integral_nonneg (fun _ => sq_nonneg _)))
    (mul_le_mul_of_nonneg_left (physical_second_response_L2 hd μ s x) (by positivity)) _

private theorem abs_pow_even (a : ℝ) (v : ℕ) : |a|^(2*v+2) = a^(2*v+2) := by
  rw [show 2*v+2 = 2*(v+1) by omega,pow_mul,pow_mul,sq_abs]

theorem harmonic_deriv (k : ℕ) (A B C : ℝ) :
    iteratedDeriv k (fun s : ℝ => A+B*cos (2*s)+C*sin (2*s)) =
      fun s => (if k=0 then A else 0) + (2:ℝ)^k *
        (B*cos (2*s+k*(π/2))+C*sin (2*s+k*(π/2))) := by
  induction k with
  | zero => simp [add_assoc]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext s
    let q := 2*s+(k:ℝ)*(π/2)
    have hd : HasDerivAt (fun r : ℝ => 2*r+(k:ℝ)*(π/2)) 2 s := by
      simpa using (((hasDerivAt_id s).const_mul 2).add_const ((k:ℝ)*(π/2)))
    have h := (((hd.cos.const_mul B).add (hd.sin.const_mul C)).const_mul ((2:ℝ)^k)).const_add
      (if k=0 then A else 0)
    simp only [Pi.add_apply] at h
    rw [h.deriv]
    simp only [Nat.cast_succ,Nat.add_one_ne_zero,if_false,zero_add,pow_succ]
    rw [show 2*s+((k:ℝ)+1)*(π/2) = q+π/2 by dsimp [q]; ring,
      cos_add_pi_div_two,sin_add_pi_div_two]
    dsimp [q]
    ring

theorem second_derivative_bound (g : Field d N) (μ : ℝ) (x : Site d N) (k : ℕ) :
    let f := fun r => (pinnedAngularJet g μ r).second x
    ∀ s, |iteratedDeriv k f s| ≤ (4*2^k)*(⨆ s : ℝ, |f s|) := by
  let f := fun r => (pinnedAngularJet g μ r).second x
  let A := (f 0+f (π/2))/2
  let B := (f 0-f (π/2))/2
  let C := (2*f (π/4)-f 0-f (π/2))/2
  let S := ⨆ s, |f s|
  have hend (r) : |f r| ≤ S := le_ciSup
    ⟨_,Set.forall_mem_range.mpr (physical_second_pointwise g μ x)⟩ r
  have hS : 0 ≤ S := (abs_nonneg _).trans (hend 0)
  have hab : |A| ≤ S ∧ |B| ≤ S ∧ |C| ≤ 2*S := by
    have h0 := abs_le.mp (hend 0)
    have h1 := abs_le.mp (hend (π/2))
    have h2 := abs_le.mp (hend (π/4))
    dsimp [A,B,C]
    simp only [abs_le]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hfun : f = fun s => A+B*cos (2*s)+C*sin (2*s) := funext (physical_second_harmonic g μ x)
  dsimp only
  intro s
  change |iteratedDeriv k f s| ≤ _
  rw [hfun,harmonic_deriv]
  let h := 2*s+(k:ℝ)*(π/2)
  have htr : |B*cos h+C*sin h| ≤ 3*S := calc
    _ ≤ |B| * |cos h| + |C| * |sin h| := by simpa [abs_mul] using abs_add_le (B*cos h) (C*sin h)
    _ ≤ S*1+(2*S)*1 := add_le_add (mul_le_mul hab.2.1 (abs_cos_le_one _) (abs_nonneg _) hS)
      (mul_le_mul hab.2.2 (abs_sin_le_one _) (abs_nonneg _) (by positivity))
    _ = _ := by ring
  have hA : |if k=0 then A else 0| ≤ S := by split_ifs <;> simp [hab.1,hS]
  have hpow : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  calc _ ≤ |if k=0 then A else 0| + (2:ℝ)^k*|B*cos h+C*sin h| := by
         simpa only [abs_mul,abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) k)] using
           abs_add_le (if k=0 then A else 0) ((2:ℝ)^k*(B*cos h+C*sin h))
       _ ≤ S + 2^k*(3*S) := add_le_add hA (mul_le_mul_of_nonneg_left htr (by positivity))
       _ ≤ _ := by
         change S+2^k*(3*S) ≤ (4*2^k)*S
         nlinarith only [mul_le_mul_of_nonneg_right hpow hS]

theorem physical_second_sup_even_moment (hd : 5 ≤ d) (μ : ℝ) (x : Site d N) (v : ℕ) :
    let ν := squareFieldLaw (Site d N) 1
    let S := fun g : Field d N => ⨆ s : ℝ, |(pinnedAngularJet g μ s).second x|
    Integrable (fun g => (S g)^(2*v+2)) ν ∧
    (∫ g, (S g)^(2*v+2) ∂ν) ≤
      3*(6:ℝ)^(2*v+2)*((coordinateDamping v)⁻¹^4 * (32*5.2^2))^(v+1) := by
  let ν := squareFieldLaw (Site d N) 1
  let S (g : Field d N) := ⨆ s : ℝ, |(pinnedAngularJet g μ s).second x|
  let n := 2*v+2
  let s : Fin 3 → ℝ := ![0,π/2,π/4]
  let F (i : Fin 3) (g : Field d N) := (pinnedAngularJet g μ (s i)).second x
  let C := ((coordinateDamping v)⁻¹^4 * (32*5.2^2))^(v+1)
  have Fcont (i) : Continuous (F i) := by
    obtain ⟨P,_,he⟩ := exists_homogeneous_angular_second μ (s i) x
    change Continuous (fun g => (pinnedAngularJet g μ (s i)).second x)
    simp_rw [← he]
    simp only [evalField,MvPolynomial.eval_eq']
    fun_prop
  have hint (i) : Integrable (fun g => |F i g|^n) ν :=
    integrable_continuous_square (by norm_num) ((Fcont i).abs.pow n)
  have hm (i) : (∫ g, |F i g|^n ∂ν) ≤ C := by
    simp only [n,abs_pow_even]
    exact physical_second_even_moment hd μ (s i) x v
  let Y (g : Field d N) := (6:ℝ)^n * ∑ i, |F i g|^n
  have hI : Integrable Y ν := (integrable_finset_sum _ (fun i _ => hint i)).const_mul _
  have hs (g) : 0 ≤ S g := by
    have hb : BddAbove (Set.range (fun s : ℝ => |(pinnedAngularJet g μ s).second x|)) :=
      ⟨_,Set.forall_mem_range.mpr (physical_second_pointwise g μ x)⟩
    exact (abs_nonneg _).trans (le_ciSup hb (0:ℝ))
  have hb (g) : S g^n ≤ Y g := by
    let m := Finset.univ.sup' Finset.univ_nonempty (fun i => |F i g|)
    have hle (i) : |F i g| ≤ m := Finset.le_sup' (fun j => |F j g|) (Finset.mem_univ i)
    have h₃ : S g ≤ 6*m := by
      have h₀ := ciSup_le (physical_second_pointwise g μ x)
      have h₁ := hle 0
      have h₂ := hle 1
      have h₄ := hle 2
      change |(pinnedAngularJet g μ 0).second x| ≤ m at h₁
      change |(pinnedAngularJet g μ (π/2)).second x| ≤ m at h₂
      change |(pinnedAngularJet g μ (π/4)).second x| ≤ m at h₄
      change S g ≤ _ at h₀
      linarith only [h₀,h₁,h₂,h₄]
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |F i g|)
    calc S g^n ≤ (6*m)^n := pow_le_pow_left₀ (hs g) h₃ _
         _ = (6:ℝ)^n*|F i g|^n := by rw [mul_pow]; exact congrArg (fun z : ℝ => 6^n*z^n) hi
         _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum
           (s:=Finset.univ) (fun j _ => pow_nonneg (abs_nonneg (F j g)) n) (Finset.mem_univ i)) (by positivity)
  have hSI : Integrable (fun g => S g^n) ν := hI.mono'
    ((measurable_secondAngle_sup μ x).pow_const n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => by
      change ‖S g^n‖ ≤ Y g
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hs g) n)]
      exact hb g)
  refine ⟨hSI,(integral_mono hSI hI hb).trans ?_⟩
  change (∫ g, (6:ℝ)^n * ∑ i, |F i g|^n ∂ν) ≤ 3*6^n*C
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => hint i)]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hm i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  calc _ ≤ 6^n*(3*C) := mul_le_mul_of_nonneg_left hsum (by positivity)
       _ = _ := by ring

theorem harmonic_deriv_amplitude (k : ℕ) (A B C : ℝ) (hk : k≠0) :
    (⨆ s : ℝ, |iteratedDeriv k (fun u => A+B*cos (2*u)+C*sin (2*u)) s|) =
      (2:ℝ)^k * √(B^2+C^2) := by
  rw [harmonic_deriv]
  simp only [if_neg hk,zero_add]
  let z : ℂ := ⟨B,C⟩
  have hz : ‖z‖ = √(B^2+C^2) := by
    change √(B*B+C*C) = _; simp [pow_two]
  have hbound (r : ℝ) : |B*cos r+C*sin r| ≤ ‖z‖ := by
    rw [hz,← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    nlinarith only [sq_nonneg (B*sin r-C*cos r),
      congrArg (fun v => B^2*v) (Real.sin_sq_add_cos_sq r),
      congrArg (fun v => C^2*v) (Real.sin_sq_add_cos_sq r)]
  have hupper (s : ℝ) : |(2:ℝ)^k*(B*cos (2*s+k*(π/2))+C*sin (2*s+k*(π/2)))| ≤ 2^k*‖z‖ := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) k)]
    exact mul_le_mul_of_nonneg_left (hbound _) (by positivity)
  rw [← hz]
  apply le_antisymm (ciSup_le hupper)
  have ht := le_ciSup ⟨_,Set.forall_mem_range.mpr hupper⟩ ((z.arg-k*(π/2))/2)
  rw [show 2*((z.arg-(k:ℝ)*(π/2))/2)+k*(π/2)=z.arg by ring,
    show B*cos z.arg+C*sin z.arg=‖z‖ by
      have hc : ‖z‖*cos z.arg=B := Complex.norm_mul_cos_arg z
      have hs : ‖z‖*sin z.arg=C := Complex.norm_mul_sin_arg z
      rw [← hc,← hs]
      linear_combination ‖z‖ * Real.sin_sq_add_cos_sq z.arg,
    abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg z))] at ht
  exact ht

theorem physical_second_deriv_sup_even_moment (hd : 5 ≤ d) (μ : ℝ) (x : Site d N) (k v : ℕ) :
    let ν := squareFieldLaw (Site d N) 1
    let S := fun g : Field d N => ⨆ s : ℝ, |iteratedDeriv k (fun u => (pinnedAngularJet g μ u).second x) s|
    Integrable (fun g => (S g)^(2*v+2)) ν ∧
    (∫ g, (S g)^(2*v+2) ∂ν) ≤ (4*(2:ℝ)^k)^(2*v+2) *
      (3*(6:ℝ)^(2*v+2)*((coordinateDamping v)⁻¹^4 * (32*5.2^2))^(v+1)) := by
  let ν := squareFieldLaw (Site d N) 1
  let f (g : Field d N) (u : ℝ) := (pinnedAngularJet g μ u).second x
  let Y (g : Field d N) := ⨆ s : ℝ, |f g s|
  let S (g : Field d N) := ⨆ s : ℝ, |iteratedDeriv k (f g) s|
  let n := 2*v+2
  let b := 4*(2:ℝ)^k
  have hm : Measurable S := by
    by_cases hk : k=0
    · subst k; simpa [S,f] using measurable_secondAngle_sup μ x
    have hc (r : ℝ) : Continuous (fun g => f g r) := by
      obtain ⟨P,_,he⟩ := exists_homogeneous_angular_second μ r x
      simp only [f,← he,evalField,MvPolynomial.eval_eq']
      fun_prop
    let B (g : Field d N) := (f g 0-f g (π/2))/2
    let C (g : Field d N) := (2*f g (π/4)-f g 0-f g (π/2))/2
    have hBC (g) : S g = 2^k*√((B g)^2+(C g)^2) := by
      have he : f g = fun s => (f g 0+f g (π/2))/2+B g*cos (2*s)+C g*sin (2*s) :=
        funext (physical_second_harmonic g μ x)
      unfold S
      rw [he]
      exact harmonic_deriv_amplitude k _ _ _ hk
    simp_rw [show S = _ from funext hBC]
    unfold B C
    exact (continuous_const.mul (Real.continuous_sqrt.comp
      (((((hc 0).sub (hc _)).div_const 2).pow 2).add
        (((((continuous_const.mul (hc _)).sub (hc _)).sub (hc _)).div_const 2).pow 2)))).measurable
  have hbound (g) : 0 ≤ S g ∧ S g ≤ b*Y g := by
    have h := second_derivative_bound g μ x k
    have hb : BddAbove (Set.range (fun s => |iteratedDeriv k (f g) s|)) := ⟨_,Set.forall_mem_range.mpr h⟩
    exact ⟨(abs_nonneg _).trans (le_ciSup hb (0:ℝ)),ciSup_le h⟩
  obtain ⟨hI,hE⟩ := physical_second_sup_even_moment hd μ x v
  have bound (g) : S g^n ≤ b^n*Y g^n := by rw [← mul_pow]; exact pow_le_pow_left₀ (hbound g).1 (hbound g).2 _
  have hdom : Integrable (fun g => b^n * Y g^n) ν := hI.const_mul _
  have hSI : Integrable (fun g => S g^n) ν := hdom.mono' (hm.pow_const n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => by
      change ‖S g^n‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hbound g).1 n)]
      exact bound g)
  refine ⟨hSI,(integral_mono hSI hdom bound).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hE (by dsimp [b]; positivity)

end
end RFHeisenberg
