import RFHeisenberg.ModelLemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-! # The deterministic four-axis coercivity in (NF.8)

The spin-space distance is the same quotient metric as in the top-level
statement. Rounding in units of a quarter turn finds a nearest axis even
when the closest real representative wraps across the end of a full turn.
-/

namespace RFHeisenberg
open Metric Set
noncomputable section

def fourWells : Set Real.Angle := Set.range (fun i : Fin 4 => (((i.val : ℝ)*(Real.pi/2) : ℝ) : Real.Angle))

def quarterResidual (x : ℝ) : ℝ :=
  x - (round (x/(Real.pi/2)) : ℝ)*(Real.pi/2)

private theorem residual_min (x : ℝ) (j : ℤ) :
    |quarterResidual x| ≤ |x-(j:ℝ)*(Real.pi/2)| := by
  let τ := Real.pi/2
  have hτ : 0 < τ := Real.pi_div_two_pos
  have hid (z : ℤ) : x-(z:ℝ)*τ = (x/τ-z)*τ := by field_simp
  dsimp only [quarterResidual]
  change |x-(round (x/τ):ℝ)*τ| ≤ |x-(j:ℝ)*τ|
  rw [hid, hid j, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (round_le _ _) (abs_nonneg _)

private theorem residual_small (x : ℝ) : |quarterResidual x| ≤ Real.pi/4 := by
  let τ := Real.pi/2
  have hτ : 0 < τ := Real.pi_div_two_pos
  have hid : quarterResidual x = (x/τ-(round (x/τ):ℝ))*τ := by
    change x - (round (x/τ):ℝ)*τ = _
    rw [sub_mul, div_mul_cancel₀ _ hτ.ne']
  rw [hid, abs_mul, abs_of_pos hτ]
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (x/τ)) hτ.le
  dsimp [τ] at *
  linarith

/-- Exact nearest-axis formula for the four points, using the shortest
circle distance, not an unwrapped angle difference. -/
theorem infDist_fourWells (x : ℝ) : infDist (x : Real.Angle) fourWells = |quarterResidual x| := by
  let τ := Real.pi/2
  let k := round (x/τ)
  let j : Fin 4 := ⟨(k % 4).toNat,by have h := Int.emod_lt_of_pos k (by decide : 0 < (4:ℤ)); omega⟩
  have jval : (j.val : ℤ) = k%4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hs : fourWells.Nonempty := ⟨_, ⟨j,rfl⟩⟩
  apply le_antisymm
  · apply (infDist_le_dist_of_mem (x := (x : Real.Angle)) (s := fourWells) ⟨j,rfl⟩).trans
    rw [dist_angle_coe]
    let u := x-(j.val:ℝ)*τ
    let T := 2*Real.pi
    have hT : 0 < T := Real.two_pi_pos
    have normEq (i : ℤ) : |u-(i:ℝ)*T| = |(T⁻¹*u)-(i:ℝ)| * |T| := by
      rw [← abs_mul]
      congr 1
      field_simp
    change |u-(round (T⁻¹*u):ℝ)*T| ≤ _
    rw [normEq]
    have h := mul_le_mul_of_nonneg_right (round_le (T⁻¹*u) (k/4)) (abs_nonneg T)
    apply h.trans_eq
    rw [← normEq]
    apply congrArg abs
    have hz : (j.val:ℤ) + 4*(k/4) = k := by omega
    have hcast : (j.val : ℝ) + 4*((k/4:ℤ):ℝ) = k := by exact_mod_cast hz
    change x-j.val*(Real.pi/2)-((k/4:ℤ):ℝ)*(2*Real.pi) = x-(k:ℝ)*(Real.pi/2)
    nlinarith only [congrArg (fun a : ℝ => a*Real.pi) hcast]
  · apply (le_infDist hs).mpr
    rintro _ ⟨i,rfl⟩
    rw [dist_angle_coe]
    let l := round ((2*Real.pi)⁻¹*(x-(i.val:ℝ)*(Real.pi/2)))
    have h := residual_min x ((i.val:ℤ)+4*l)
    apply h.trans_eq
    apply congrArg abs
    change x - (((i.val:ℤ)+4*l:ℤ):ℝ)*(Real.pi/2) = x-i.val*(Real.pi/2)-(l:ℝ)*(2*Real.pi)
    push_cast
    ring

/-- Both constants are absolute and hold at the four axes and at ties. -/
theorem fourfold_potential_bounds (x : ℝ) :
    32/Real.pi^2 * (infDist (x:Real.Angle) fourWells)^2 ≤ 1-Real.cos (4*x) ∧
    1-Real.cos (4*x) ≤ 8*(infDist (x:Real.Angle) fourWells)^2 := by
  rw [infDist_fourWells, sq_abs]
  let r := quarterResidual x
  have hperiod : Real.cos (4*r) = Real.cos (4*x) := by
    rw [show 4*r = 4*x-(round (x/(Real.pi/2)):ℝ)*(2*Real.pi) by dsimp [r,quarterResidual]; ring]
    exact Real.cos_sub_int_mul_two_pi _ _
  have hr : |4*r| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [residual_small x]
  have hlo := Real.cos_le_one_sub_mul_cos_sq hr
  have hhi := Real.one_sub_sq_div_two_le_cos (x := 4*r)
  rw [← hperiod]
  change _ * r^2 ≤ 1-Real.cos (4*r) ∧ 1-Real.cos (4*r) ≤ 8*r^2
  constructor
  · rw [show 32/Real.pi^2*r^2 = 2/Real.pi^2*(4*r)^2 by ring]
    linarith only [hlo]
  · linarith only [hhi]

end
end RFHeisenberg
