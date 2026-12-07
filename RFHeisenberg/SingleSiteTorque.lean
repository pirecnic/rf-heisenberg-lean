import RFHeisenberg.MassiveColumn
import RFHeisenberg.TorquePolynomial

/-! # Single-coordinate evaluations of the fourth torque in (QD.2)

The three angular responses are evaluated on a field supported at one
site. The fourth cumulant contracts the two scalar coordinate directions
and sums the resulting contributions over source sites.
-/

namespace RFHeisenberg
open Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

/-- Unit field in a single scalar coordinate of the disorder. -/
def singleCoordinateField (y : Site d N) (i : Fin 2) : Field d N :=
  fun z k => if (z,k) = (y,i) then 1 else 0

private theorem green_single (hd : 0 < d) (μ c : ℝ) (y : Site d N) :
    (angularOperator d N μ)⁻¹ *ᵥ Pi.single y c = c • massiveColumn d N (μ^2) y := by
  rw [Matrix.mulVec_single]
  funext z
  change massiveColumn d N (μ^2) z y * c = c * massiveColumn d N (μ^2) y z
  rw [massiveColumn_symm hd (sq_nonneg μ) z y, mul_comm]

private theorem gradient_smul (c : ℝ) (u : Site d N → ℝ) :
    pinnedGradient (c • u) = c • pinnedGradient u := by
  rw [← pinnedIncidence_mulVec, ← pinnedIncidence_mulVec, Matrix.mulVec_smul]

private theorem cubicDivergence_smul (c : ℝ) (u : Site d N → ℝ) :
    cubicDivergence (c • u) = c^3 • cubicDivergence u := by
  unfold cubicDivergence
  rw [gradient_smul, ← Matrix.mulVec_smul]
  congr 1
  funext e
  exact mul_pow _ _ _

/-- First and second responses for a field with longitudinal and transverse
amplitudes `f` and `a` at its sole source site, and the third response at the pole. -/
theorem pinnedAngularJet_single_source (hd : 0 < d) (ξ : Field d N) (μ s f a : ℝ)
    (y : Site d N) (hf : longitudinal ξ s = Pi.single y f)
    (ha : transverse ξ s = Pi.single y a) :
    let h := pinnedAngularJet ξ μ s
    let u := massiveColumn d N (μ^2) y
    h.first = a • u ∧ h.second = (-f*a*u y) • u ∧
      h.third y = (f^2*a-a^3/2)*(u y)^3 + (a^3/6)*massiveColumnFourth d N (μ^2) y := by
  let h := pinnedAngularJet ξ μ s
  let u := massiveColumn d N (μ^2) y
  let G := (angularOperator d N μ)⁻¹
  have h₁ : h.first = a • u := by
    change G *ᵥ transverse ξ s = _
    rw [ha, green_single hd]
  have h₂ : h.second = (-f*a*u y) • u := by
    change G *ᵥ secondAngularSource (longitudinal ξ s) h.first = _
    have hs : secondAngularSource (longitudinal ξ s) h.first = Pi.single y (-f*a*u y) := by
      rw [hf,h₁]
      funext z
      by_cases hz : z = y <;> simp [secondAngularSource,Pi.single_apply,hz]
      ring
    rw [hs, green_single hd]
  refine ⟨h₁,h₂,?_⟩
  let k := (f^2*a-a^3/2)*(u y)^2
  let P := massiveCubicSource d N (μ^2) y
  have h₃ : thirdAngularSource μ (longitudinal ξ s) (transverse ξ s) h.first h.second =
      Pi.single y k + (a^3/6) • P := by
    rw [hf,ha,h₁,h₂]
    funext z
    have hP : P z = cubicDivergence u z + μ^2*(u z)^3 := rfl
    simp only [thirdAngularSource, cubicDivergence_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,hP]
    by_cases hz : z = y <;> simp [Pi.single_apply,hz,k] <;> ring
  change (G *ᵥ thirdAngularSource μ (longitudinal ξ s) (transverse ξ s) h.first h.second) y = _
  rw [h₃, Matrix.mulVec_add, Matrix.mulVec_smul, green_single hd]
  have hp : (G *ᵥ P) y = massiveColumnFourth d N (μ^2) y :=
    massiveColumn_cubicSource_at_pole _ _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hp,k]
  change _ = (f^2*a-a^3/2)*(u y)^3 + _
  ring

/-- The fourth torque of a one-site source, including the bond and mass
contributions at observation sites away from the source. -/
theorem torqueJet_fourth_single_source (hd : 0 < d) (ξ : Field d N) (μ s f a : ℝ)
    (y x : Site d N) (hf : longitudinal ξ s = Pi.single y f)
    (ha : transverse ξ s = Pi.single y a) :
    let u := massiveColumn d N (μ^2) y
    (torqueJet ξ μ s (pinnedAngularJet ξ μ s) x).coeff 4 =
      f*a^3/2 * u y * massiveCubicSource d N (μ^2) y x +
      (if y = x then (f^3*a-(5/3)*f*a^3)*(u y)^3 +
        f*a^3*massiveColumnFourth d N (μ^2) y/6 else 0) := by
  let h := pinnedAngularJet ξ μ s
  let u := massiveColumn d N (μ^2) y
  obtain ⟨h₁,h₂,h₃⟩ := pinnedAngularJet_single_source hd ξ μ s f a y hf ha
  change h.first = a • u at h₁
  change h.second = (-f*a*u y) • u at h₂
  change h.third y = (f^2*a-a^3/2)*(u y)^3 + _ at h₃
  let b := f*a^3/2 * u y
  have he : (∑ e, pinnedIncidence d N e x * (-((pinnedGradient h.first e)^2 *
        pinnedGradient h.second e/2))) = b*cubicDivergence u x := by
    rw [h₁,h₂,gradient_smul,gradient_smul]
    change _ = b * ∑ e, pinnedIncidence d N e x*(pinnedGradient u e)^3
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [Pi.smul_apply, smul_eq_mul,b]
    ring
  change (torqueJet ξ μ s h x).coeff 4 = b * massiveCubicSource d N (μ^2) y x + _
  rw [torqueJet_fourth, he, h₁,h₂,hf,ha]
  change _ = b*(cubicDivergence u x + μ^2*(u x)^3) + _
  by_cases hy : y = x
  · subst x
    simp only [Pi.single_eq_same, if_true, Pi.smul_apply,smul_eq_mul,h₃]
    linear_combination FourthOrder.source_torque f a (u y) (massiveColumnFourth d N (μ^2) y)
  · simp [hy,Ne.symm hy,b]
    ring

private def coordinateLongitudinal (s : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then Real.cos s else Real.sin s

private def coordinateTransverse (s : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then -Real.sin s else Real.cos s

private theorem coordinate_projections (y : Site d N) (i : Fin 2) (s : ℝ) :
    longitudinal (singleCoordinateField y i) s = Pi.single y (coordinateLongitudinal s i) ∧
    transverse (singleCoordinateField y i) s = Pi.single y (coordinateTransverse s i) := by
  constructor <;> funext z <;> fin_cases i <;> by_cases hz : z = y <;>
    simp [longitudinal,transverse,singleCoordinateField,coordinateLongitudinal,coordinateTransverse,
      Pi.single_apply,hz]

/-- The two coordinate directions combine into the fourth angular harmonic. -/
theorem singleCoordinate_torque_sum (hd : 0 < d) (μ s : ℝ) (y x : Site d N) :
    (∑ i : Fin 2, (torqueJet (singleCoordinateField y i) μ s
      (pinnedAngularJet (singleCoordinateField y i) μ s) x).coeff 4) =
      ((massiveColumn d N (μ^2) y y * massiveCubicSource d N (μ^2) y x)/8 +
      (if y = x then -(2/3:ℝ)*(massiveColumn d N (μ^2) y y)^3 +
        massiveColumnFourth d N (μ^2) y/24 else 0)) * Real.sin (4*s) := by
  have h (i : Fin 2) := torqueJet_fourth_single_source hd (singleCoordinateField y i) μ s
    (coordinateLongitudinal s i) (coordinateTransverse s i) y x
    (coordinate_projections y i s).1 (coordinate_projections y i s).2
  rw [Fin.sum_univ_two,h,h]
  simp only [coordinateLongitudinal, coordinateTransverse, if_true,
    show (1 : Fin 2) ≠ 0 by decide, if_false]
  obtain ⟨h₁,h₂⟩ := FourthOrder.angular_contractions s
  let g := massiveColumn d N (μ^2) y y
  let p := massiveCubicSource d N (μ^2) y x
  let w := massiveColumnFourth d N (μ^2) y
  by_cases hy : y = x
  · simp only [if_pos hy]
    linear_combination g^3*h₁ + (g*p/2 - (5/3:ℝ)*g^3 + w/6)*h₂
  · simp only [hy,if_false,add_zero]
    linear_combination (g*p/2)*h₂

/-- The fourth cumulant times the sum of actual unit-coordinate torque
evaluations is exactly the massive Green coefficient in (QD.2). -/
theorem singleCoordinate_torque_cumulant (hd : 0 < d) (μ s : ℝ) (x : Site d N) :
    (-(2/15:ℝ)) * (∑ y, ∑ i : Fin 2, (torqueJet (singleCoordinateField y i) μ s
      (pinnedAngularJet (singleCoordinateField y i) μ s) x).coeff 4) =
      massiveFourthCoefficient d N (μ^2) x * Real.sin (4*s) := by
  simp_rw [singleCoordinate_torque_sum hd]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ x),
    ← Finset.sum_div]
  unfold massiveFourthCoefficient
  ring

end
end RFHeisenberg
