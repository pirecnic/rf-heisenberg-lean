import RFHeisenberg.SelectedWell
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Integrating a pointwise angular force, the deterministic part of (NF.5)

Subtracting the value in the pinned direction retains one power of the
distance of the angle to that direction. All bounds use the geodesic metric.
-/

namespace RFHeisenberg
open Metric Set
noncomputable section

def axisPotential (a s : ℝ) : ℝ := (a/4)*(1-Real.cos (4*s))

theorem axisPotential_deriv (a s : ℝ) : HasDerivAt (axisPotential a)
    (a*Real.sin (4*s)) s := by
  have hf := (Real.hasDerivAt_cos (4*s)).comp s ((hasDerivAt_id s).const_mul 4)
  convert ((hasDerivAt_const s (1:ℝ)).sub hf).const_mul (a/4) using 1
  dsimp [axisPotential,Function.comp_def]
  ring

theorem potential_error_pinned (V : Real.Angle → ℝ) (a err : ℝ)
    (hv : ∀ s : ℝ, DifferentiableAt ℝ (fun r : ℝ => V (r : Real.Angle)) s)
    (he : ∀ s : ℝ, |deriv (fun r : ℝ => V (r : Real.Angle)) s - a*Real.sin (4*s)| ≤ err)
    (q : Real.Angle) :
    |V q - V 0 - axisPotential a q.toReal| ≤ err * dist q 0 := by
  let F (s : ℝ) := V (s : Real.Angle) - axisPotential a s
  have hder (s : ℝ) : HasDerivAt F
      (deriv (fun r : ℝ => V (r:Real.Angle)) s - a*Real.sin (4*s)) s :=
    (hv s).hasDerivAt.sub (axisPotential_deriv a s)
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := F) (fun z _ => (hder z).differentiableAt)
    (C := err) (fun z _ => by rw [(hder z).deriv,Real.norm_eq_abs]; exact he z)
    (x := 0) (y := q.toReal) (mem_univ _) (mem_univ _)
  simp only [F,Real.norm_eq_abs,Real.Angle.coe_toReal,Real.Angle.coe_zero,sub_zero] at h
  rw [show axisPotential a 0 = 0 by simp [axisPotential], sub_zero,
      sub_right_comm (V q) (axisPotential a q.toReal) (V 0)] at h
  rwa [dist_zero_eq_abs_toReal]

/-- Lower bound for an arbitrary actual circle label. The error is multiplied
by its distance to the designated pin, not its distance to the nearest axis. -/
theorem point_potential_lower (V : Real.Angle → ℝ) {a err : ℝ} (ha : 0 ≤ a)
    (hv : ∀ s : ℝ, DifferentiableAt ℝ (fun r : ℝ => V (r : Real.Angle)) s)
    (he : ∀ s : ℝ, |deriv (fun r : ℝ => V (r:Real.Angle)) s - a*Real.sin (4*s)| ≤ err)
    (q : Real.Angle) :
    (a/4)*(32/Real.pi^2)*(infDist q fourWells)^2 - err*dist q 0 ≤ V q - V 0 := by
  have hp := (fourfold_potential_bounds q.toReal).1
  rw [Real.Angle.coe_toReal] at hp
  have hl := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ a/4)
  have hh := (abs_le.mp (potential_error_pinned V a err hv he q)).1
  unfold axisPotential at hh
  linarith

end
end RFHeisenberg
