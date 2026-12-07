import RFHeisenberg.FaceBilinearResponse

/-! # Exact variance accounting by rows and columns of the face kernel

Discarding terms with an endpoint outside the read ball incurs at most
the sum of the two exterior field-coordinate derivative energies divided
by three. This is the square-field conditional estimate for the actual
quadratic face potential.
-/
namespace RFHeisenberg
open MeasureTheory Matrix Real
noncomputable section
variable {d N : ℕ}

theorem cartesian_field_derivative (A : Site d N → Site d N → ℝ) (g : Field d N)
    (z : Site d N) (k : Fin 2) :
    HasDerivAt (fun s => cartesianBilinear A (perturbField g z k s))
      (if k=0 then ∑ j, A z j*g j 1 else ∑ i, A i z*g i 0) 0 := by
  have hc (i : Site d N) (l : Fin 2) : HasDerivAt (fun r => perturbField g z k r i l)
      (if l=k then (if i=z then (1:ℝ) else 0) else 0) 0 := by
    simpa only [perturbField,id_eq,one_mul] using
      (((hasDerivAt_id (0:ℝ)).mul_const (if l=k then (if i=z then (1:ℝ) else 0) else 0)).const_add (g i l))
  have H := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => HasDerivAt.fun_sum (u:=Finset.univ)
    (fun j _ => ((hc i 0).mul (hc j 1)).const_mul (A i j)))
  apply H.congr_deriv
  fin_cases k <;> simp [perturbField,ite_mul,mul_ite]

theorem faceFieldDerivative_bilinear (μ : ℝ) (F : RelativeFace d N) (g : Field d N) (z : Site d N)
    (k : Fin 2) :
    faceFieldDerivative μ z k F g = if k=0 then ∑ j, faceBilinearKernel μ F z j*g j 1
      else ∑ i, faceBilinearKernel μ F i z*g i 0 := by
  unfold faceFieldDerivative
  simp_rw [physical_face_bilinear]
  exact (cartesian_field_derivative _ _ _ _).deriv

theorem faceFieldDerivative_square_row (μ : ℝ) (F : RelativeFace d N) (z : Site d N) (k : Fin 2) :
    (∫ g, (faceFieldDerivative μ z k F g)^2 ∂squareFieldLaw (Site d N) 1) =
      (1/3) * (if k=0 then ∑ j, (faceBilinearKernel μ F z j)^2 else ∑ i, (faceBilinearKernel μ F i z)^2) := by
  simp_rw [faceFieldDerivative_bilinear]
  fin_cases k <;> simp [cartesian_linear_square]

theorem face_variance_from_one_coordinate (μ : ℝ) (F : RelativeFace d N) :
    (∫ g, (currentFacePotential g μ F)^2 ∂squareFieldLaw (Site d N) 1) =
      (1/3)*∑ z, ∫ g, (faceFieldDerivative μ z 0 F g)^2 ∂squareFieldLaw (Site d N) 1 := by
  simp only [face_bilinear_square,faceFieldDerivative_square_row,ite_true,← Finset.mul_sum]
  ring

theorem face_local_square_from_derivatives (μ : ℝ) (F : RelativeFace d N) (x : Site d N) (r : ℕ) :
    (∫ g, (currentFacePotential g μ F-localFacePotential μ F x r g)^2 ∂squareFieldLaw (Site d N) 1) ≤
      (1/3)*∑ z, if r<responseRadius x z then ∑ k : Fin 2,
        ∫ g, (faceFieldDerivative μ z k F g)^2 ∂squareFieldLaw (Site d N) 1 else 0 := by
  let A := faceBilinearKernel μ F
  let p := fun i : Site d N => r<responseRadius x i
  let T := fun i j : Site d N => if p i then (A i j)^2 else 0
  let S := fun i j : Site d N => if p j then (A i j)^2 else 0
  have h (i j : Site d N) : (outsidePairKernel A x r i j)^2 ≤ T i j+S i j := by
    change (if responseRadius x i ≤ r ∧ responseRadius x j ≤ r then (0:ℝ) else A i j)^2 ≤
      (if r<responseRadius x i then (A i j)^2 else 0) + (if r<responseRadius x j then (A i j)^2 else 0)
    split_ifs <;> first | omega | (try simp only [zero_pow (by decide : 2≠0),zero_add,add_zero]) <;>
      first | omega | linarith only [sq_nonneg (A i j)]
  rw [face_bilinear_local_square]
  change (1/9:ℝ)*(∑ i,∑ j,(outsidePairKernel A x r i j)^2) ≤ _
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j)
    (by norm_num : 0≤(1/9:ℝ))).trans
  apply le_of_eq
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=S)]
  simp only [Fin.sum_univ_two,faceFieldDerivative_square_row,ite_true,if_neg (by decide : (1:Fin 2)≠0)]
  have he (z : Site d N) :
      (if r<responseRadius x z then (1/3:ℝ)*(∑ j,(A z j)^2)+(1/3)*(∑ i,(A i z)^2) else 0) =
        (1/3)*(∑ j,T z j)+(1/3)*(∑ i,S i z) := by
    by_cases hz : r<responseRadius x z <;> simp [T,S,p,hz]
  change _ =(1/3:ℝ)*∑ z, (if r<responseRadius x z then
    (1/3:ℝ)*(∑ j,(A z j)^2)+(1/3)*(∑ i,(A i z)^2) else 0)
  simp_rw [he]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem face_even_moment_from_variance (μ : ℝ) (F : RelativeFace d N) (v : ℕ) :
    let ν := squareFieldLaw (Site d N) 1
    (∫ g, (currentFacePotential g μ F)^(2*v+2) ∂ν) ≤
      ((coordinateDamping v)⁻¹^4 * (∫ g, (currentFacePotential g μ F)^2 ∂ν))^(v+1) := by
  dsimp only
  simp_rw [physical_face_bilinear,cartesian_bilinear_square]
  exact cartesian_bilinear_even_moment _ v

theorem face_local_even_moment_from_variance (μ : ℝ) (F : RelativeFace d N) (x : Site d N) (r v : ℕ) :
    let ν := squareFieldLaw (Site d N) 1
    let f := fun g => currentFacePotential g μ F-localFacePotential μ F x r g
    (∫ g, (f g)^(2*v+2) ∂ν) ≤ ((coordinateDamping v)⁻¹^4 * (∫ g, (f g)^2 ∂ν))^(v+1) := by
  dsimp only
  simp_rw [face_localization_bilinear,cartesian_bilinear_square]
  exact cartesian_bilinear_even_moment _ v

end
end RFHeisenberg
