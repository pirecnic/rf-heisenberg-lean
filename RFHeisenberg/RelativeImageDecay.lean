import RFHeisenberg.FiniteImageGreen

/-! Mixed reflected images for bond components. The normal bond coordinate ranges
from -1 to N-1 and reflects evenly at -3/2 and N-1/2. The transverse coordinates
reflect oddly at -1 and N. -/

namespace RFHeisenberg.KilledWalk
noncomputable section
open scoped BigOperators
variable {d N : ℕ}

def mixedImageSign (j : Fin d) (σ : Fin d → Bool) : ℝ :=
  imageSign σ * (if σ j then -1 else 1)

theorem abs_mixedImageSign (j : Fin d) (σ : Fin d → Bool) : |mixedImageSign j σ| = 1 := by
  cases hj : σ j <;> simp [mixedImageSign, hj, abs_imageSign]

/-- The extra unit of displacement when the normal coordinate is reflected
places the mirror halfway between consecutive bond centers. -/
def mixedImageOffset (N : ℕ) (j : Fin d) (x y : Grid d) (σ : Fin d → Bool) (k : Grid d) : Grid d :=
  imageOffset N (if σ j then step x (j,true) else x) y σ k

def mixedImageGreen (N : ℕ) (j : Fin d) (m : ℝ) (x y : Grid d) : ℝ :=
  ∑ σ : Fin d → Bool, mixedImageSign j σ * ∑' k : Grid d,
    latticeMassiveGreen m 0 (mixedImageOffset N j x y σ k)

theorem mixedImageOffset_step_right (j : Fin d) (x y : Grid d) (σ : Fin d → Bool)
    (k : Grid d) (s : Direction d) :
    mixedImageOffset N j x (step y s) σ k =
      step (mixedImageOffset N j x y σ k) (imageDirection σ s) :=
  imageOffset_step_right .. 

private theorem mixedImage_steps (hd : 2 < d) {μ : ℝ} (hμ : 0 < μ) (h₁ : μ ≤ 1)
    (j : Fin d) (x y : Grid d) (σ : Fin d → Bool) (ss : List (Direction d)) (hn : ss.length ≤ 2) :
    Summable (fun k => |latticeGreenDiff (μ^2) (ss.map (step 0)) (mixedImageOffset N j x y σ k)|) :=
  imageGreenDiff_summable hd N hμ h₁ _ _ σ ss hn

private theorem mixed_signed_sum_le (hd : 2 < d) {μ : ℝ} (hμ : 0 < μ) (h₁ : μ ≤ 1)
    (j : Fin d) (x y : Grid d) (ss : (Fin d → Bool) → List (Direction d))
    (hn : ∀ σ, (ss σ).length ≤ 2) :
    |∑ σ : Fin d → Bool, mixedImageSign j σ * ∑' k, latticeGreenDiff (μ^2)
        ((ss σ).map (step 0)) (mixedImageOffset N j x y σ k)| ≤
    (∑ σ : Fin d → Bool, ∑' k, |latticeGreenDiff (μ^2) ((ss σ).map (step 0)) (imageOffset N x y σ k)|) +
    (∑ σ : Fin d → Bool, ∑' k, |latticeGreenDiff (μ^2) ((ss σ).map (step 0))
      (imageOffset N (step x (j,true)) y σ k)|) := by
  rw [← Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro σ _
  rw [abs_mul,abs_mixedImageSign,one_mul]
  have h := norm_tsum_le_tsum_norm (f := fun k => latticeGreenDiff (μ^2)
    ((ss σ).map (step 0)) (mixedImageOffset N j x y σ k)) (mixedImage_steps hd hμ h₁ j x y σ _ (hn σ))
  apply h.trans
  cases hj : σ j <;> simp only [mixedImageOffset,hj,Bool.false_eq_true,if_false,if_true] <;>
    first | exact le_add_of_nonneg_right (tsum_nonneg fun _ => abs_nonneg _) |
      exact le_add_of_nonneg_left (tsum_nonneg fun _ => abs_nonneg _)

/-- A finite difference in the observation endpoint differentiates one lattice image
in its reflected direction. -/
theorem mixedImageGreen_step_sub (hd : 2 < d) {μ : ℝ} (hμ : 0 < μ) (h₁ : μ ≤ 1)
    (j : Fin d) (x y : Grid d) (s : Direction d) :
    mixedImageGreen N j (μ^2) x (step y s) - mixedImageGreen N j (μ^2) x y =
      ∑ σ : Fin d → Bool, mixedImageSign j σ * ∑' k,
        latticeGreenDiff (μ^2) [step 0 (imageDirection σ s)] (mixedImageOffset N j x y σ k) := by
  unfold mixedImageGreen
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  have hs (v : Grid d) : Summable (fun k => latticeMassiveGreen (μ^2) 0 (mixedImageOffset N j x v σ k)) :=
    (mixedImage_steps hd hμ h₁ j x v σ [] (by simp)).of_abs
  rw [← mul_sub,← (hs (step y s)).tsum_sub (hs y)]
  congr 1
  apply tsum_congr
  intro k
  simp only [latticeGreenDiff,mixedImageOffset_step_right]
  rw [step_translation (mixedImageOffset N j x y σ k)]

private abbrev bondRadius (x : Grid d) := ‖fun i => (x i : ℝ)‖

private theorem radius_le_step_add (x y : Grid d) (j : Fin d) :
    bondRadius (x-y) ≤ bondRadius (step x (j,true)-y) + 1 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  have hi := norm_le_pi_norm (fun a => ((step x (j,true) a - y a : ℤ) : ℝ)) i
  change ‖((step x (j,true) i - y i : ℤ) : ℝ)‖ ≤ bondRadius (step x (j,true)-y) at hi
  by_cases he : i=j
  · subst i
    have h : |((x j:ℝ)-(y j:ℝ))| ≤ |((x j:ℝ)+1-(y j:ℝ))| + 1 := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self ((x j:ℝ)+1-(y j:ℝ)), neg_le_abs ((x j:ℝ)+1-(y j:ℝ))]
    have hi' : |((x j:ℝ)+1-(y j:ℝ))| ≤ bondRadius (step x (j,true)-y) := by
      exact (show |((x j:ℝ)+1-(y j:ℝ))| = ‖((step x (j,true) j - y j : ℤ) : ℝ)‖ by
        simp [step, Real.norm_eq_abs]).le.trans hi
    simpa only [Pi.sub_apply,Int.cast_sub,Real.norm_eq_abs] using h.trans (add_le_add_right hi' 1)
  · have he' : step x (j,true) i = x i := by simp [step,Function.update_of_ne he]
    rw [he'] at hi
    exact hi.trans (le_add_of_nonneg_right zero_le_one)

private theorem shifted_weight {r t μ a : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r ≤ t+1)
    (hμ : 0 < μ) (h₁ : μ ≤ 1) (ha : a ≤ 0) :
    (1+t)^a * Real.exp (-μ*t/64) ≤
      (2^(-a)*Real.exp (1/64)) * ((1+r)^a * Real.exp (-μ*r/64)) := by
  have hp := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < (1+r)/2)
    (by linarith : (1+r)/2 ≤ 1+t) ha
  rw [Real.div_rpow (by linarith) (by norm_num),div_eq_mul_inv,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at hp
  have hex : Real.exp (-μ*t/64) ≤ Real.exp (-μ*r/64)*Real.exp (1/64) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hrt hμ.le]
  have := mul_le_mul hp hex (Real.exp_pos _).le (by positivity)
  convert this using 1
  ring

/-- Shifting the endpoint separation by at most two lattice units costs a
dimension-only constant for the first two Green envelopes. -/
theorem mixedImage_weight_shift (d : ℕ) {r t μ a : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hrt : r ≤ t+2) (hμ : 0 < μ) (h₁ : μ ≤ 1) (ha : a ≤ 0) (hd : -a ≤ d) :
    (1+t)^a*Real.exp (-μ*t/64) ≤
      ((3:ℝ)^(d:ℝ)*Real.exp (1/32))*((1+r)^a*Real.exp (-μ*r/64)) := by
  have hp := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < (1+r)/3)
    (by linarith : (1+r)/3 ≤ 1+t) ha
  rw [Real.div_rpow (by linarith) (by norm_num),div_eq_mul_inv,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)] at hp
  have hk := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hd
  have hex : Real.exp (-μ*t/64) ≤ Real.exp (-μ*r/64)*Real.exp (1/32) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hrt hμ.le]
  have h := mul_le_mul (hp.trans (mul_le_mul_of_nonneg_left hk (by positivity))) hex
    (Real.exp_pos _).le (by positivity)
  convert h using 1
  ring

private theorem mixedImage_bound_two (d : ℕ) (hd : 2 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {μ : ℝ}, 0 < μ → μ ≤ 1 → 1 ≤ μ*N →
    ∀ (j : Fin d) (x y : Grid d), InPinnedBox N x → InPinnedBox N (step x (j,true)) →
    InPinnedBox N y → ∀ (m : ℕ), m ≤ 2 → ∀ (ss : (Fin d → Bool) → List (Direction d)),
    (∀ σ, (ss σ).length = m) →
    |∑ σ : Fin d → Bool, mixedImageSign j σ * ∑' k, latticeGreenDiff (μ^2)
        ((ss σ).map (step 0)) (mixedImageOffset N j x y σ k)| ≤
      C*(1+bondRadius (x-y))^(2-(d:ℝ)-m)*Real.exp (-μ*bondRadius (x-y)/64) +
      C*(1+bondRadius (step x (j,true)-y))^(2-(d:ℝ)-m)*Real.exp (-μ*bondRadius (step x (j,true)-y)/64) := by
  obtain ⟨C,hC,hB⟩ := imageGreenDiff_sum d hd
  refine ⟨C,hC,?_⟩
  intro N μ hμ h₁ hN j x y hx hx' hy m hm ss hlen
  exact (mixed_signed_sum_le hd hμ h₁ j x y ss (fun σ => (hlen σ).trans_le hm)).trans
    (add_le_add (hB hμ h₁ hN x y hx hy m hm (fun σ _ => ss σ) (fun σ _ => hlen σ))
      (hB hμ h₁ hN _ y hx' hy m hm (fun σ _ => ss σ) (fun σ _ => hlen σ)))

/-- Uniform zeroth and first spatial bounds for the actual mixed-parity image series. -/
theorem mixedImageGreen_M7 (d : ℕ) (hd : 2 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {μ : ℝ}, 0 < μ → μ ≤ 1 → 1 ≤ μ*N →
    ∀ (j : Fin d) (x y : Grid d), InPinnedBox N x → InPinnedBox N (step x (j,true)) →
    InPinnedBox N y → let r := ‖fun i => ((x i-y i : ℤ) : ℝ)‖
    |mixedImageGreen N j (μ^2) x y| ≤ C*(1+r)^(2-(d:ℝ))*Real.exp (-μ*r/64) ∧
      ∀ s : Direction d, |mixedImageGreen N j (μ^2) x (step y s) - mixedImageGreen N j (μ^2) x y| ≤
        C*(1+r)^(1-(d:ℝ))*Real.exp (-μ*r/64) := by
  obtain ⟨C,hC,h⟩ := mixedImage_bound_two d hd
  let K := (2:ℝ)^(d:ℝ)*Real.exp (1/64)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨C*(1+K),by positivity,?_⟩
  intro N μ hμ h₁ hN j x y hx hx' hy
  dsimp only
  let r := bondRadius (x-y)
  let t := bondRadius (step x (j,true)-y)
  have hdim : (2:ℝ) < d := by exact_mod_cast hd
  have hshift (a : ℝ) (ha : a ≤ 0) (hb : -a ≤ d) :
      C*(1+r)^a*Real.exp (-μ*r/64) + C*(1+t)^a*Real.exp (-μ*t/64) ≤
        (C*(1+K))*(1+r)^a*Real.exp (-μ*r/64) := by
    have hs := shifted_weight (norm_nonneg _) (norm_nonneg _) (radius_le_step_add x y j) hμ h₁ ha
    have hk : (2:ℝ)^(-a)*Real.exp (1/64) ≤ K := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb) (Real.exp_pos _).le
    have hs' : (1+t)^a*Real.exp (-μ*t/64) ≤ K*((1+r)^a*Real.exp (-μ*r/64)) :=
      hs.trans (mul_le_mul_of_nonneg_right hk (by dsimp [r]; positivity))
    linarith only [mul_le_mul_of_nonneg_left hs' hC.le]
  constructor
  · have hb := h hμ h₁ hN j x y hx hx' hy 0 (by simp) (fun _ => []) (by simp)
    simpa only [mixedImageGreen,List.map_nil,latticeGreenDiff,Nat.cast_zero,sub_zero] using
      hb.trans (by simpa only [Nat.cast_zero,sub_zero] using hshift (2-(d:ℝ)) (by linarith) (by linarith))
  · intro s
    rw [mixedImageGreen_step_sub hd hμ h₁]
    have hb := h hμ h₁ hN j x y hx hx' hy 1 (by simp) (fun σ => [imageDirection σ s]) (by simp)
    have hpow : 2-(d:ℝ)-1 = 1-d := by ring
    simpa only [List.map_cons,List.map_nil,Nat.cast_one,hpow] using
      hb.trans (by simpa only [Nat.cast_one,hpow] using hshift (1-(d:ℝ)) (by linarith) (by linarith))

end
end RFHeisenberg.KilledWalk
