import RFHeisenberg.ContourTailSum

/-! Scale substitution `n=K*m`, `u=U/K` in the contour tail bound. -/

open MeasureTheory Set

namespace RFHeisenberg.Chaining

noncomputable def physicalTailPrefactor (q c c₀ C : ℝ) : ℝ :=
  C * ∑' m : ℕ, Real.exp (-(c*c₀^2/2) * ((m:ℝ)+1)^q)

theorem physicalTailPrefactor_pos {q c c₀ C : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hc₀ : 0 < c₀) (hC : 0 < C) : 0 < physicalTailPrefactor q c c₀ C := by
  apply mul_pos hC
  have hs := summable_stretched_exponential (by positivity : 0 < c*c₀^2/2) hq
  apply lt_of_lt_of_le (Real.exp_pos (-(c*c₀^2/2)*((0:ℕ)+1:ℝ)^q))
  exact hs.le_tsum 0 (fun _ _ => (Real.exp_pos _).le)

theorem physical_simultaneous_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → ℝ → Set Ω) {q c c₀ C a U : ℝ} (K : ℕ)
    (hq : 0 < q) (hc : 0 < c) (hc₀ : 0 < c₀) (hC : 0 ≤ C) (ha : 0 < a)
    (hK : 1 ≤ K) (hU : c₀*(K:ℝ)*a ≤ U)
    (hA : ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, c₀*a ≤ u →
      μ (A n u) ≤ ENNReal.ofReal (C * Real.exp (-(c*(u/a)^2)*(n:ℝ)^q))) :
    μ (⋃ m : ℕ, A (K*(m+1)) (U/K)) ≤ ENNReal.ofReal
      (physicalTailPrefactor q c c₀ C * Real.exp (-(c/2)*(U/((K:ℝ)*a))^2)) := by
  let b := c*(U/((K:ℝ)*a))^2
  have hk0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hu : c₀*a ≤ U/K := (le_div_iff₀ hk0).mpr (by linarith)
  have hs : c₀ ≤ U/((K:ℝ)*a) := (le_div_iff₀ (mul_pos hk0 ha)).mpr (by linarith)
  have hpow : c₀^2 ≤ (U/((K:ℝ)*a))^2 := pow_le_pow_left₀ hc₀.le hs 2
  have hbase : c*c₀^2 ≤ b := mul_le_mul_of_nonneg_left hpow hc.le
  have hb : 0 < c*c₀^2 := by positivity
  have hrel : U/K/a = U/((K:ℝ)*a) := div_div _ _ _
  have hsub (m : ℕ) : μ (A (K*(m+1)) (U/K)) ≤
      ENNReal.ofReal (C*Real.exp (-b*((m:ℝ)+1)^q)) := by
    have hKm : m+1 ≤ K*(m+1) := Nat.le_mul_of_pos_left _ (by omega)
    have h := hA (K*(m+1)) (by omega) _ hu
    rw [hrel] at h
    apply h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC))
    have hinc : (m:ℝ)+1 ≤ (K*(m+1):ℕ) := by exact_mod_cast hKm
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow (by positivity) hinc hq.le) (by
      change -b ≤ 0; linarith)
  have h := simultaneous_contour_size_tail μ (fun m => A (K*(m+1)) (U/K))
    hq hb hbase hC hsub
  apply h.trans_eq
  congr 1
  unfold physicalTailPrefactor b
  ring_nf

end RFHeisenberg.Chaining
