import RFHeisenberg.WallQuarticScale
import RFHeisenberg.QuarticAngularAverage

/-! From the fixed-angle, finite-range fourth-order moment to the physical
wall-normalized angular average used in the random baseline. -/
namespace RFHeisenberg.Collar
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

theorem wall_fourth_moment_of_fixed_angles (d : ℕ) (hd : 5≤d) (v : ℕ) {A : ℝ} (hA : 0≤A) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ {N : ℕ}
      (P : Finset (Site d N)) (E : Finset (PinnedEdgeSlot d N)),
      (P.card:ℝ)≤(2*(wallWidth t:ℝ))^d →
      let r := wallReadRadius t
      let μ := wallMass t
      let n := 2*v+2
      let W := (wallWidth t:ℝ)^(d-2)
      let ν := squareFieldLaw (Site d N) 1
      let F := readEnergyFourthAt μ r P E
      let Q := fun g => endpointMean (F g)
      (∀ s, (∫ g,(F g s-∫ h,F h s ∂ν)^n ∂ν) ≤
        (A*((P.card:ℝ)*(4*((r:ℝ)+1)+1)^d))^(v+1)) →
      (∫ g, (t^4*(Q g-∫ h,Q h ∂ν)/W)^n ∂ν)≤(C*t^(1/2:ℝ))^n := by
  let B := A*(16*(2:ℝ)^d)
  let C := 1+B
  have hB : 0≤B := by dsimp [B];positivity
  have hC : 0≤C := by dsimp [C];positivity
  have hBC : B≤C^2 := by dsimp [C];nlinarith only [sq_nonneg B,hB]
  refine ⟨C,hC,?_⟩
  filter_upwards [wall_quartic_variance_scale d hd,self_mem_nhdsWithin] with t Hscale ht
  have ht' : 0<t := ht
  intro N P E hP r μ n W ν F Q H
  have hW : 0<W := pow_pos (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (sq_pos_of_pos (inv_pos.mpr ht')))) _
  have hn : Even n := ⟨v+1,by dsimp [n];omega⟩
  let M := (P.card:ℝ)*(4*((r:ℝ)+1)+1)^d
  have hM : 0≤M := by dsimp [M];positivity
  have HQ := centered_angular_mean_moment (fun gs : Field d N × ℝ => F gs.1 gs.2)
    (readEnergyFourthAt_joint_continuous hd μ r P E) n hn H
  change (∫ g,(Q g-∫ h,Q h ∂ν)^n ∂ν)≤(A*M)^(v+1) at HQ
  have hs : t^8*M≤16*2^d*t*W^2 := Hscale P hP
  have hh : t^8*(A*M)≤(C*t^(1/2:ℝ)*W)^2 := by
    have he : (t^(1/2:ℝ))^2=t := by rw [←rpow_mul_natCast ht'.le];norm_num
    calc
      _ = A*(t^8*M) := by ring
      _ ≤ A*(16*2^d*t*W^2) := mul_le_mul_of_nonneg_left hs hA
      _ = B*(t*W^2) := by dsimp [B];ring
      _ ≤ C^2*(t*W^2) := mul_le_mul_of_nonneg_right hBC (by positivity)
      _ = _ := by rw [mul_pow,mul_pow,he];ring
  have hp := pow_le_pow_left₀ (by positivity : 0≤t^8*(A*M)) hh (v+1)
  have hn' : 2*(v+1)=n := by dsimp [n];omega
  have he : (t^4)^n=(t^8)^(v+1) := by
    rw [←hn',pow_mul (t^4) 2 (v+1),show (t^4)^2=t^8 by ring]
  have hpow : (t^4)^n*(A*M)^(v+1)≤(C*t^(1/2:ℝ))^n*W^n := by
    rw [he,←mul_pow,←mul_pow,←hn',pow_mul];exact hp
  calc
    _ = (t^4)^n*(∫ g,(Q g-∫ h,Q h ∂ν)^n ∂ν)/W^n := by
      simp only [div_pow,mul_pow,integral_div,integral_const_mul]
    _ ≤ (C*t^(1/2:ℝ))^n := (div_le_iff₀ (pow_pos hW _)).mpr
      ((mul_le_mul_of_nonneg_left HQ (by positivity)).trans hpow)

end
end RFHeisenberg.Collar
