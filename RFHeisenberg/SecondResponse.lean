import RFHeisenberg.PhysicalFirstMoment
import RFHeisenberg.FieldSymmetry
import RFHeisenberg.OptimizedEnergy

/-! Second-order response of the massive pinned angular expansion. -/
namespace RFHeisenberg
open MeasureTheory Real
noncomputable section
variable {d N : ℕ}

def pairTerm (s : ℝ) (i j : Site d N) (g : Field d N) : ℝ :=
  longitudinal g s i * transverse g s j

theorem pairTerm_continuous (s : ℝ) (i j : Site d N) :
    Continuous (pairTerm s i j) := by unfold pairTerm longitudinal transverse; fun_prop

private theorem sign_singleton {i j k l : Site d N}
    (s : ℝ) (z : Site d N)
    (hone : (if z=i then 1 else 0) + (if z=j then 1 else 0) +
      (if z=k then 1 else 0) + (if z=l then 1 else 0) = (1:ℕ)) :
    (∫ g, pairTerm s i j g * pairTerm s k l g ∂squareFieldLaw (Site d N) 1) = 0 := by
  classical
  let flags := fun (y : Site d N) (_ : Fin 2) => decide (z=y)
  let T := fun (g : Field d N) y => signedAxisMap (Equiv.refl _) (flags y) (g y)
  have hmap := integral_comp_fieldMap (t := 1) (by norm_num) (fun _ : Site d N => Equiv.refl _) flags
    (fun g => pairTerm s i j g * pairTerm s k l g) (((pairTerm_continuous s i j).mul (pairTerm_continuous s k l)).measurable)
  have hT (g : Field d N) (y : Site d N) (p : Fin 2) :
      T g y p = (if z=y then (-1:ℝ) else 1)*g y p := by
    dsimp [T,flags,signedAxisMap]
    by_cases h : z=y <;> simp [h] <;> rfl
  have hL (g : Field d N) (y) : longitudinal (T g) s y =
      (if z=y then (-1:ℝ) else 1)*longitudinal g s y := by simp only [longitudinal,hT]; ring
  have hA (g : Field d N) (y) : transverse (T g) s y =
      (if z=y then (-1:ℝ) else 1)*transverse g s y := by simp only [transverse,hT]; ring
  have hflip (g : Field d N) : pairTerm s i j (T g)*pairTerm s k l (T g) = -(pairTerm s i j g*pairTerm s k l g) := by
    simp only [pairTerm,hL,hA]
    split_ifs at * <;> first | omega | ring
  change (∫ g, pairTerm s i j (T g)*pairTerm s k l (T g) ∂squareFieldLaw (Site d N) 1) = _ at hmap
  simp_rw [hflip,integral_neg] at hmap
  linarith

private theorem diagonal_cross {i k : Site d N} (hik : i ≠ k) (s : ℝ) :
    (∫ g, pairTerm s i i g * pairTerm s k k g ∂squareFieldLaw (Site d N) 1) = 0 := by
  classical
  let e (y : Site d N) := if y=i then Equiv.swap (0:Fin 2) 1 else Equiv.refl _
  let flags (y : Site d N) (p : Fin 2) := decide (y=i ∧ p=1)
  let T := fun (g : Field d N) y => signedAxisMap (e y) (flags y) (g y)
  have hmap := integral_comp_fieldMap (t := 1) (by norm_num) e flags (fun g => pairTerm s i i g*pairTerm s k k g)
    (((pairTerm_continuous s i i).mul (pairTerm_continuous s k k)).measurable)
  have hei (g : Field d N) : T g i 0 = g i 1 ∧ T g i 1 = -(g i 0) := by
    constructor <;> simp [T,signedAxisMap,e,flags] <;> rfl
  have hek (g : Field d N) (p : Fin 2) : T g k p = g k p := by
    simp [T,signedAxisMap,e,flags,hik.symm]; rfl
  have hflip (g : Field d N) : pairTerm s i i (T g)*pairTerm s k k (T g) = -(pairTerm s i i g*pairTerm s k k g) := by
    simp only [pairTerm,longitudinal,transverse,(hei g).1,(hei g).2,hek]
    ring
  change (∫ g, pairTerm s i i (T g)*pairTerm s k k (T g) ∂squareFieldLaw (Site d N) 1) = _ at hmap
  simp_rw [hflip,integral_neg] at hmap
  linarith

private theorem pair_expectation_zero {i j k l : Site d N} (s : ℝ)
    (h1 : ¬(i=k ∧ j=l)) (h2 : ¬(i=l ∧ j=k)) :
    (∫ g, pairTerm s i j g * pairTerm s k l g ∂squareFieldLaw (Site d N) 1) = 0 := by
  classical
  by_cases hij : i=j
  · subst j
    by_cases hkl : k=l
    · subst l
      apply diagonal_cross _ s
      tauto
    by_cases hik : i=k
    · subst k; apply sign_singleton s l; simp [Ne.symm hkl]
    by_cases hil : i=l
    · subst l; apply sign_singleton s k; simp [hkl]
    apply sign_singleton s k; simp [Ne.symm hik,hkl]
  by_cases hik : i=k
  · subst k; apply sign_singleton s j
    have hjl : j ≠ l := by tauto
    simp [Ne.symm hij,hjl]
  by_cases hil : i=l
  · subst l; apply sign_singleton s j
    have hjk : j ≠ k := by tauto
    simp [Ne.symm hij,hjk]
  apply sign_singleton s i; simp [hij,hik,hil]

private theorem pair_expectation_le (s : ℝ) (i j k l : Site d N) :
    (∫ g, pairTerm s i j g * pairTerm s k l g ∂squareFieldLaw (Site d N) 1) ≤
      (if k=i ∧ l=j then 16 else 0) + (if k=j ∧ l=i then 16 else 0) := by
  classical
  have hbound : (∫ g, pairTerm s i j g * pairTerm s k l g ∂squareFieldLaw (Site d N) 1) ≤ 16 := by
    letI := isProbabilityMeasure_squareFieldLaw (Site d N) (by norm_num : 0<(1:ℝ))
    have hInt := integrable_continuous_square (by norm_num : 0<(1:ℝ))
      ((pairTerm_continuous s i j).mul (pairTerm_continuous s k l))
    apply le_trans (b := ∫ _g : Field d N, (16:ℝ) ∂squareFieldLaw (Site d N) 1) _ (by simp)
    apply integral_mono_ae hInt (integrable_const _)
    filter_upwards [ae_field_in_square (Site d N) (by norm_num : 0<(1:ℝ))] with g hg
    have hL (y : Site d N) : |longitudinal g s y| ≤ 2 := by
      unfold longitudinal
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul]
      linarith [mul_le_one₀ (abs_le.mpr (hg y 0)) (abs_nonneg _) (abs_cos_le_one s),
        mul_le_one₀ (abs_le.mpr (hg y 1)) (abs_nonneg _) (abs_sin_le_one s)]
    have hA (y : Site d N) : |transverse g s y| ≤ 2 := by
      unfold transverse
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,abs_neg]
      linarith [mul_le_one₀ (abs_le.mpr (hg y 0)) (abs_nonneg _) (abs_sin_le_one s),
        mul_le_one₀ (abs_le.mpr (hg y 1)) (abs_nonneg _) (abs_cos_le_one s)]
    have hp (y z) : |pairTerm s y z g| ≤ 4 := by
      rw [pairTerm,abs_mul]; exact (mul_le_mul (hL y) (hA z) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    exact (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_mul (hp i j) (hp k l) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
  split_ifs with h1 h2 h2
  · linarith
  · simpa using hbound
  · simpa using hbound
  · rw [pair_expectation_zero s (by tauto) (by tauto)]; norm_num

private theorem quadratic_mean_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (B : ι × ι → ℝ)
    (X : ι × ι → Ω → ℝ) (hB : ∀ u, 0 ≤ B u)
    (hi : ∀ u v, Integrable (fun g => X u g * X v g) μ)
    (hm : ∀ u v, (∫ g, X u g*X v g ∂μ) ≤ (if v=u then 16 else 0) + (if v=u.swap then 16 else 0)) :
    (∫ g, (∑ u, B u*X u g)^2 ∂μ) ≤ 32*∑ u, B u^2 := by
  classical
  have hex (g : Ω) : (∑ u, B u*X u g)^2 =
      ∑ u, ∑ v, (B u*B v)*(X u g*X v g) := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hsum (u v) := (hi u v).const_mul (B u*B v)
  simp_rw [hex]
  rw [integral_finset_sum _ (fun u _ => integrable_finset_sum _ (fun v _ => hsum u v))]
  simp_rw [integral_finset_sum _ (fun v _ => hsum _ v),integral_const_mul]
  have hpair (u : ι×ι) : ∑ v, (B u*B v)*(∫ g, X u g*X v g ∂μ) ≤
      16*(B u)^2 + 16*(B u)*(B u.swap) := by
    apply le_trans (Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hm u v)
      (mul_nonneg (hB u) (hB v)))) (le_of_eq ?_)
    simp [mul_add, Finset.sum_add_distrib,mul_ite]
    ring
  have hswap : ∑ u, B (Prod.swap u)^2 = ∑ u, B u^2 :=
    Equiv.sum_comp (Equiv.prodComm ι ι) (fun u => B u ^ 2)
  have hprod (u : ι×ι) : 16*(B u)^2+16*B u*B u.swap ≤ 24*(B u)^2+8*(B u.swap)^2 := by
    nlinarith [sq_nonneg (B u-B u.swap)]
  apply (Finset.sum_le_sum fun u _ => (hpair u).trans (hprod u)).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hswap]
  linarith

theorem physical_second_response_L2 {d N : ℕ} (hd : 5 ≤ d) (μ s : ℝ) (x : Site d N) :
    (∫ g, ((pinnedAngularJet g μ s).second x)^2 ∂squareFieldLaw (Site d N) 1) ≤ 32*5.2^2 := by
  classical
  let G := massiveColumn d N (μ^2)
  let B (u : Site d N × Site d N) := G x u.1*G u.1 u.2
  have hG (y z) : 0 ≤ G y z := massiveColumn_nonneg (by omega) (sq_nonneg μ) y z
  have hB (u) : 0 ≤ B u := mul_nonneg (hG ..) (hG ..)
  have hkernel (y) : ∑ z, G y z ^ 2 ≤ 5.2 := physical_weights_square hd (sq_nonneg μ) y
  have hb : ∑ u, B u^2 ≤ 5.2^2 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ y, G x y^2*(∑ z, G y z^2) := by simp only [B,mul_pow,Finset.mul_sum]
      _ ≤ ∑ y, G x y^2*5.2 := Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hkernel _) (sq_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul,sq]; gcongr; exact hkernel x
  have hform (g : Field d N) : (pinnedAngularJet g μ s).second x =
      -(∑ u : Site d N × Site d N, B u*pairTerm s u.1 u.2 g) := by
    rw [Fintype.sum_prod_type,← Finset.sum_neg_distrib]
    change (∑ y, G x y * (-longitudinal g s y * (∑ z, G y z*transverse g s z))) = _
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [B,pairTerm]
    ring
  simp_rw [hform,neg_sq]
  apply (quadratic_mean_square (squareFieldLaw (Site d N) 1) B
    (fun u => pairTerm s u.1 u.2) hB
    (fun u v => integrable_continuous_square (by norm_num)
      ((pairTerm_continuous s u.1 u.2).mul (pairTerm_continuous s v.1 v.2)))
    (fun ⟨i,j⟩ ⟨k,l⟩ => by simpa [Prod.ext_iff] using pair_expectation_le s i j k l)).trans
  linarith

theorem pairTerm_weighted_square (s : ℝ) (B : Site d N × Site d N → ℝ) (hB : ∀ u, 0 ≤ B u) :
    (∫ g, (∑ u, B u * pairTerm s u.1 u.2 g)^2 ∂squareFieldLaw (Site d N) 1) ≤ 32*∑ u, (B u)^2 :=
  quadratic_mean_square _ B _ hB
    (fun u v => integrable_continuous_square (by norm_num)
      ((pairTerm_continuous s u.1 u.2).mul (pairTerm_continuous s v.1 v.2)))
    (fun ⟨i,j⟩ ⟨k,l⟩ => by simpa [Prod.ext_iff] using pair_expectation_le s i j k l)

private theorem projection_product_interpolation (s a b c e : ℝ) :
    (a*cos s+b*sin s)*(-c*sin s+e*cos s) =
      (a*cos 0+b*sin 0)*(-c*sin 0+e*cos 0)*(cos s)^2 +
      (a*cos (π/2)+b*sin (π/2))*(-c*sin (π/2)+e*cos (π/2))*(sin s)^2 +
      ((a*cos (π/4)+b*sin (π/4))*(-c*sin (π/4)+e*cos (π/4))*2 -
      (a*cos 0+b*sin 0)*(-c*sin 0+e*cos 0) -
      (a*cos (π/2)+b*sin (π/2))*(-c*sin (π/2)+e*cos (π/2)))*sin s*cos s := by
  rw [sin_zero,cos_zero,sin_pi_div_two,cos_pi_div_two,sin_pi_div_four,cos_pi_div_four]
  ring_nf
  norm_num
  ring

private def secondAngle (g : Field d N) (μ : ℝ) (x : Site d N) (s : ℝ) :=
  (pinnedAngularJet g μ s).second x

private theorem secondAngle_sum (g : Field d N) (μ : ℝ) (x : Site d N) (s : ℝ) :
    secondAngle g μ x s = -(∑ u : Site d N × Site d N,
      (massiveColumn d N (μ^2) x u.1 * massiveColumn d N (μ^2) u.1 u.2) * pairTerm s u.1 u.2 g) := by
  let G := massiveColumn d N (μ^2)
  rw [Fintype.sum_prod_type,← Finset.sum_neg_distrib]
  change (∑ y, G x y * (-longitudinal g s y * (∑ z, G y z*transverse g s z))) = _
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro z _
  dsimp [G,pairTerm]; ring

theorem physical_second_kernel_expansion (g : Field d N) (μ : ℝ) (x : Site d N) (s : ℝ) :
    (pinnedAngularJet g μ s).second x = -(∑ u : Site d N × Site d N,
      (massiveColumn d N (μ^2) x u.1 * massiveColumn d N (μ^2) u.1 u.2) * pairTerm s u.1 u.2 g) :=
  secondAngle_sum .. 

private theorem secondAngle_interpolate (g : Field d N) (μ : ℝ) (x : Site d N) (s : ℝ) :
    secondAngle g μ x s = secondAngle g μ x 0*(cos s)^2 +
    secondAngle g μ x (π/2)*(sin s)^2 +
    (2*secondAngle g μ x (π/4)-secondAngle g μ x 0-secondAngle g μ x (π/2))*sin s*cos s := by
  simp only [secondAngle_sum]
  let B (u : Site d N × Site d N) := massiveColumn d N (μ^2) x u.1 * massiveColumn d N (μ^2) u.1 u.2
  let F (s : ℝ) (u : Site d N × Site d N) := B u * pairTerm s u.1 u.2 g
  have hex : (∑ u, F s u) = ∑ u, (F 0 u*(cos s)^2+F (π/2) u*(sin s)^2+
      (2*F (π/4) u-F 0 u-F (π/2) u)*sin s*cos s) := by
    apply Finset.sum_congr rfl
    intro u _
    dsimp only [F,pairTerm,longitudinal,transverse]
    linear_combination B u * projection_product_interpolation s (g u.1 0) (g u.1 1) (g u.2 0) (g u.2 1)
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at hex
  change -(∑ u, F s u) = -(∑ u, F 0 u)*_ + -(∑ u, F (π/2) u)*_ +
    (2 * -(∑ u, F (π/4) u) - -(∑ u, F 0 u) - -(∑ u, F (π/2) u))*_*_
  rw [hex]; ring

private theorem continuous_secondAngle (g : Field d N) (μ : ℝ) (x : Site d N) :
    Continuous (secondAngle g μ x) := by
  have he := funext (secondAngle_interpolate g μ x)
  rw [he]
  fun_prop

theorem physical_second_harmonic (g : Field d N) (μ : ℝ) (x : Site d N) (s : ℝ) :
    let Y := fun r => (pinnedAngularJet g μ r).second x
    Y s = (Y 0 + Y (π/2))/2 + (Y 0-Y (π/2))/2 * cos (2*s) +
      (2*Y (π/4)-Y 0-Y (π/2))/2 * sin (2*s) := by
  dsimp only
  change secondAngle g μ x s = _
  rw [secondAngle_interpolate g μ x s,Real.cos_two_mul,Real.sin_two_mul]
  change secondAngle g μ x 0 * _ + secondAngle g μ x (π/2) * _ + _ =
    (secondAngle g μ x 0 + secondAngle g μ x (π/2))/2 + _ + _
  dsimp only [secondAngle]
  linear_combination ((pinnedAngularJet g μ (π/2)).second x) * Real.sin_sq_add_cos_sq s

theorem pairTerm_harmonic (s : ℝ) (g : Field d N) (i j : Site d N) :
    let f := fun r => pairTerm r i j g
    f s = (f 0+f (π/2))/2 + (f 0-f (π/2))/2*cos (2*s) +
      (2*f (π/4)-f 0-f (π/2))/2*sin (2*s) := by
  have he := projection_product_interpolation s (g i 0) (g i 1) (g j 0) (g j 1)
  change pairTerm s i j g = _
  change pairTerm s i j g = pairTerm 0 i j g*(cos s)^2 +
    pairTerm (π/2) i j g*(sin s)^2 +
    (pairTerm (π/4) i j g*2-pairTerm 0 i j g-pairTerm (π/2) i j g)*sin s*cos s at he
  rw [he,Real.cos_two_mul,Real.sin_two_mul]
  linear_combination (pairTerm (π/2) i j g) * Real.sin_sq_add_cos_sq s

theorem physical_second_pointwise {d N : ℕ} (g : Field d N) (μ : ℝ) (x : Site d N) (s : ℝ) :
    |(pinnedAngularJet g μ s).second x| ≤
      2*(|(pinnedAngularJet g μ 0).second x|+
        |(pinnedAngularJet g μ (π/2)).second x|+|(pinnedAngularJet g μ (π/4)).second x|) := by
  change |secondAngle g μ x s| ≤ 2*(|secondAngle g μ x 0|+|secondAngle g μ x (π/2)|+|secondAngle g μ x (π/4)|)
  rw [secondAngle_interpolate g μ x s]
  let a := secondAngle g μ x 0
  let b := secondAngle g μ x (π/2)
  let c := secondAngle g μ x (π/4)
  have hcos : |(cos s)^2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one s)
  have hsin : |(sin s)^2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one s)
  have hcross : |2*c-a-b| ≤ 2*|c|+|a|+|b| := by
    have h₁ := abs_add_le (2*c-a) (-b)
    have h₂ := abs_add_le (2*c) (-a)
    simp only [← sub_eq_add_neg,abs_neg] at h₁ h₂
    norm_num [abs_mul] at h₂
    linarith
  calc
    _ ≤ (|a| * |(cos s)^2| + |b| * |(sin s)^2|) + |2*c-a-b| * |sin s| * |cos s| := by
      apply (abs_add_le ..).trans
      simp only [abs_mul]
      gcongr
      exact (abs_add_le ..).trans_eq (by simp [abs_mul,a,b])
    _ ≤ |a| * 1+|b| * 1+(2*|c|+|a|+|b|)*1*1 := by gcongr <;> first | assumption | apply abs_cos_le_one | apply abs_sin_le_one
    _ = _ := by ring

theorem measurable_secondAngle_sup (μ : ℝ) (x : Site d N) :
    Measurable (fun g : Field d N => ⨆ s : ℝ, |(pinnedAngularJet g μ s).second x|) := by
  change Measurable (fun g : Field d N => ⨆ s : ℝ, |secondAngle g μ x s|)
  have hfun (g : Field d N) : (⨆ s : ℝ, |secondAngle g μ x s|) = ⨆ q : ℚ, |secondAngle g μ x (q:ℝ)| := by
    have hb : BddAbove (Set.range (fun s : ℝ => |secondAngle g μ x s|)) :=
      ⟨_, Set.forall_mem_range.mpr (physical_second_pointwise g μ x)⟩
    have hbq : BddAbove (Set.range (fun q : ℚ => |secondAngle g μ x (q:ℝ)|)) := by
      obtain ⟨b,hh⟩ := hb
      exact ⟨b,Set.forall_mem_range.mpr fun q => hh (Set.mem_range_self (q:ℝ))⟩
    apply le_antisymm
    · apply ciSup_le
      have hclosed : IsClosed {s : ℝ | |secondAngle g μ x s| ≤ ⨆ q : ℚ, |secondAngle g μ x (q:ℝ)|} :=
        isClosed_le (continuous_secondAngle g μ x).abs continuous_const
      intro s
      have hr : Set.range ((↑) : ℚ → ℝ) ⊆
          {s : ℝ | |secondAngle g μ x s| ≤ ⨆ q : ℚ, |secondAngle g μ x (q:ℝ)|} := by
        rintro _ ⟨q,rfl⟩
        exact le_ciSup hbq q
      exact hclosed.closure_subset_iff.mpr hr (Rat.denseRange_cast s)
    · apply ciSup_le; intro q; exact le_ciSup hb (q:ℝ)
  simp_rw [hfun]
  apply Measurable.iSup
  intro q
  apply Measurable.abs
  simp_rw [secondAngle_sum]
  exact (continuous_finset_sum _ fun u _ => continuous_const.mul (pairTerm_continuous _ u.1 u.2)).neg.measurable

theorem physical_second_sup_L2 {d N : ℕ} (hd : 5 ≤ d) (μ : ℝ) (x : Site d N) :
    Integrable (fun g => (⨆ s : ℝ, |(pinnedAngularJet g μ s).second x|)^2) (squareFieldLaw (Site d N) 1) ∧
    (∫ g, (⨆ s : ℝ, |(pinnedAngularJet g μ s).second x|)^2 ∂squareFieldLaw (Site d N) 1) ≤
      36*(32*5.2^2) := by
  let X (s : ℝ) (g : Field d N) := secondAngle g μ x s
  have hsup (g : Field d N) : (⨆ s, |X s g|)^2 ≤ 12*((X 0 g)^2+(X (π/2) g)^2+(X (π/4) g)^2) := by
    have hb := ciSup_le (physical_second_pointwise g μ x)
    have bdd : BddAbove (Set.range (fun s => |X s g|)) :=
      ⟨_,Set.forall_mem_range.mpr (physical_second_pointwise g μ x)⟩
    have hpos := (abs_nonneg (X 0 g)).trans (le_ciSup bdd (0:ℝ))
    have hsq := pow_le_pow_left₀ hpos hb 2
    change (⨆ s, |X s g|)^2 ≤ (2*(|X 0 g|+|X (π/2) g|+|X (π/4) g|))^2 at hsq
    nlinarith only [hsq,sq_abs (X 0 g),sq_abs (X (π/2) g),sq_abs (X (π/4) g),
      sq_nonneg (|X 0 g|-|X (π/2) g|),sq_nonneg (|X 0 g|-|X (π/4) g|),sq_nonneg (|X (π/2) g|-|X (π/4) g|)]
  have hi (s : ℝ) : Integrable (fun g => X s g ^2) (squareFieldLaw (Site d N) 1) := by
    apply integrable_continuous_square (by norm_num)
    change Continuous (fun g => (secondAngle g μ x s)^2)
    simp_rw [secondAngle_sum]
    apply Continuous.pow
    apply Continuous.neg
    exact continuous_finset_sum _ fun u _ => continuous_const.mul (pairTerm_continuous s u.1 u.2)
  constructor
  · apply ((((hi 0).add (hi (π/2))).add (hi (π/4))).const_mul 12).mono'
      ((measurable_secondAngle_sup μ x).pow_const 2).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro g
    change ‖(⨆ s, |X s g|)^2‖ ≤ 12*((X 0 g)^2+(X (π/2) g)^2+(X (π/4) g)^2)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hsup g
  calc
    _ ≤ ∫ g, 12*((X 0 g)^2+(X (π/2) g)^2+(X (π/4) g)^2) ∂squareFieldLaw (Site d N) 1 :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        ((((hi 0).add (hi _)).add (hi _)).const_mul _) (Filter.Eventually.of_forall hsup)
    _ ≤ _ := by
      have hi' : Integrable (fun g => (X 0 g)^2+(X (π/2) g)^2) (squareFieldLaw (Site d N) 1) := (hi 0).add (hi _)
      rw [integral_const_mul,integral_add hi' (hi (π/4)), integral_add (hi 0) (hi (π/2))]
      have H (s : ℝ) : (∫ g, X s g^2 ∂squareFieldLaw (Site d N) 1) ≤ 32*5.2^2 := physical_second_response_L2 hd μ s x
      linarith [H 0,H (π/2),H (π/4)]

end
end RFHeisenberg
