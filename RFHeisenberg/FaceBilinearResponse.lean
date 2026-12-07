import RFHeisenberg.CartesianBilinear
import RFHeisenberg.FaceVariationMoments

/-! # The physical relative face potential as a two-coordinate bilinear form -/
namespace RFHeisenberg
open Matrix MeasureTheory
open scoped Matrix
noncomputable section
variable {d N : ℕ}

def faceBilinearKernel (μ : ℝ) (F : RelativeFace d N) (y z : Site d N) : ℝ :=
  let G := (angularOperator d N μ)⁻¹
  ∑ e, relativeFaceGreen d N μ F e * planarCurrent (fun x => G x y) (fun x => G x z) e

private theorem product_of_sums {ι : Type*} [Fintype ι] (A B g h : ι → ℝ) :
    (∑ y, A y*g y)*(∑ z, B z*h z)=∑ y, ∑ z, A y*B z*(g y*h z) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem physical_planar_bilinear (μ : ℝ) (g : Field d N) (e : PinnedEdgeSlot d N) :
    let G := (angularOperator d N μ)⁻¹
    physicalPlanarCurrent g μ e =
      cartesianBilinear (fun y z => planarCurrent (fun x => G x y) (fun x => G x z) e) g := by
  let G := (angularOperator d N μ)⁻¹
  let a (i : Site d N) := g i 0
  let b (i : Site d N) := g i 1
  let t := e.1
  dsimp only
  rcases e with ⟨x,i,c⟩
  cases c <;> cases he : nextSite x i <;>
    simp only [physicalPlanarCurrent,cartesianBilinear,planarCurrent,Bool.false_eq_true,if_false,if_true,
      he,Option.elim_none,Option.elim_some,mul_zero,sub_zero,zero_div,zero_mul,Finset.sum_const_zero]
  rename_i u
  change ((∑ y, G x y*a y)*(∑ z, G u z*b z)-(∑ z, G x z*b z)*(∑ y, G u y*a y))/2 = _
  rw [mul_comm (∑ z, G x z*b z) _,product_of_sums,product_of_sums,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only [G,a,b]
  ring

theorem physical_face_bilinear (μ : ℝ) (F : RelativeFace d N) (g : Field d N) :
    currentFacePotential g μ F = cartesianBilinear (faceBilinearKernel μ F) g := by
  rw [currentFacePotential,Matrix.mulVec_mulVec]
  change (∑ e, relativeFaceGreen d N μ F e * physicalPlanarCurrent g μ e)=_
  simp_rw [physical_planar_bilinear,cartesianBilinear,faceBilinearKernel,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro e _
  ring

def localFacePotential (μ : ℝ) (F : RelativeFace d N) (x : Site d N) (r : ℕ) (g : Field d N) :=
  ∫ h, currentFacePotential (readBallField x r g h) μ F ∂squareFieldLaw (Site d N) 1

def outsidePairKernel (A : Site d N → Site d N → ℝ) (x : Site d N) (r : ℕ) (i j : Site d N) :=
  if responseRadius x i ≤ r ∧ responseRadius x j ≤ r then 0 else A i j

theorem face_localization_bilinear (μ : ℝ) (F : RelativeFace d N) (x : Site d N) (r : ℕ) (g : Field d N) :
    currentFacePotential g μ F-localFacePotential μ F x r g =
      cartesianBilinear (outsidePairKernel (faceBilinearKernel μ F) x r) g := by
  let A := faceBilinearKernel μ F
  let ν := squareFieldLaw (Site d N) 1
  have hcont : Continuous (readBallField x r g) := by
    apply continuous_pi
    intro y
    by_cases h : responseRadius x y ≤ r <;> simp [readBallField,h,continuous_apply,continuous_const]
  have hint (i j) : Integrable (fun h => A i j*(readBallField x r g h i 0*readBallField x r g h j 1)) ν :=
    integrable_continuous_square (by norm_num) (continuous_const.mul ((show
      Continuous (fun v : Field d N => v i 0 * v j 1) by fun_prop).comp hcont))
  have cond (i j) : (∫ h, readBallField x r g h i 0*readBallField x r g h j 1 ∂ν) =
      if responseRadius x i ≤ r ∧ responseRadius x j ≤ r then g i 0*g j 1 else 0 := by
    simpa [ν,pairTerm,longitudinal,transverse] using conditioned_pairTerm g x i j r 0
  simp_rw [localFacePotential,physical_face_bilinear,cartesianBilinear]
  change (∑ i, ∑ j, A i j*(g i 0*g j 1))-
    (∫ h, ∑ i, ∑ j, A i j*(readBallField x r g h i 0*readBallField x r g h j 1) ∂ν)=_
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint i j))]
  simp_rw [integral_finset_sum _ (fun j _ => hint _ j),integral_const_mul,cond]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases h : responseRadius x i ≤ r ∧ responseRadius x j ≤ r <;> simp [h,outsidePairKernel,A]

theorem face_bilinear_square (μ : ℝ) (F : RelativeFace d N) :
    (∫ g, (currentFacePotential g μ F)^2 ∂squareFieldLaw (Site d N) 1)=
      (1/9)*∑ i,∑ j,(faceBilinearKernel μ F i j)^2 := by
  simp_rw [physical_face_bilinear,cartesian_bilinear_square]

theorem face_bilinear_local_square (μ : ℝ) (F : RelativeFace d N) (x : Site d N) (r : ℕ) :
    (∫ g, (currentFacePotential g μ F-localFacePotential μ F x r g)^2 ∂squareFieldLaw (Site d N) 1)=
      (1/9)*∑ i,∑ j,(outsidePairKernel (faceBilinearKernel μ F) x r i j)^2 := by
  simp_rw [face_localization_bilinear,cartesian_bilinear_square]

end
end RFHeisenberg
