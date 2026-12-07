import RFHeisenberg.PhysicalFaceOverlap
import RFHeisenberg.FaceChargeMoments

/-! # Localizing the face potential in the second-order bond residual -/
namespace RFHeisenberg
open MeasureTheory Real Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

theorem relativeCurl_column_abs_sum (e : PinnedEdgeSlot d N) :
    (∑ F : RelativeFace d N, |relativeCurlMatrix d N F e|) ≤ 8*(d:ℝ) := by
  classical
  let b : PinnedEdgeSlot d N → ℝ := fun f => if f=e then 1 else 0
  have h (f) : |b f|=(b f)^2 := by by_cases hf : f=e <;> simp [b,hf]
  have hr (x : Option (Site d N)) (j) : |sideRead b x j|=(sideRead b x j)^2 := by
    cases x with
    | none => simp [sideRead]
    | some y => exact h _
  have hb (F : RelativeFace d N) (i : Fin 4) :
      |Wall.faceEdges b F i|=(Wall.faceEdges b F i)^2 := by
    fin_cases i <;> simp [Wall.faceEdges,h,hr]
  have H (F : RelativeFace d N) : |relativeCurlMatrix d N F e| ≤ ∑ i, (Wall.faceEdges b F i)^2 := by
    change |relativeCurl b F| ≤ _
    rw [← Wall.sum_faceEdges]
    simpa only [hb] using Finset.abs_sum_le_sum_abs (Wall.faceEdges b F) Finset.univ
  have hb₂ : (∑ f, (b f)^2)=1 := by simp [b,ite_pow]
  exact (Finset.sum_le_sum fun F _ => H F).trans ((Wall.physical_face_overlap b).trans_eq (by rw [hb₂,mul_one]))

def localizedBondResidual (μ : ℝ) (r : ℕ) (e : PinnedEdgeSlot d N) (g : Field d N) :=
  secondBondCoefficient g μ e -
    ((relativeCurlMatrix d N)ᵀ *ᵥ (fun F => localFacePotential μ F F.1.1 r g)) e

private theorem face_diff_cont (μ : ℝ) (r : ℕ) (F : RelativeFace d N) :
    Continuous (fun g => currentFacePotential g μ F-localFacePotential μ F F.1.1 r g) := by
  simp only [face_localization_bilinear,cartesianBilinear];fun_prop

theorem localized_bond_residual_moment (d : ℕ) (hd : 5≤d) (p : ℕ) (hp : 0<p) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N → ∀ (r : ℕ) (e : PinnedEdgeSlot d N),
      (∫ g, |localizedBondResidual μ r e g|^p ∂squareFieldLaw (Site d N) 1) ≤
        (C*(μ+exp (-(μ/64)*r)))^p := by
  have hpr : 0<(p:ℝ) := by exact_mod_cast hp
  obtain ⟨a,ha,hA⟩ := physicalCurrent_moments d hd hpr
  let B := max 1 a
  have hB : 1≤B := le_max_left _ _
  have hBa : B≤B^p := by simpa only [pow_one] using pow_le_pow_right₀ hB hp
  have haB : a≤B^p := (le_max_right 1 a).trans hBa
  have hBp : 0<B := by linarith
  refine ⟨B*(1+8*(d:ℝ)),by positivity,?_⟩
  intro N μ hm h₁ hN r e
  let ν := squareFieldLaw (Site d N) 1
  let δ := exp (-(μ/64)*r)
  let K (F : RelativeFace d N) (g : Field d N) := currentFacePotential g μ F-localFacePotential μ F F.1.1 r g
  let D (F : RelativeFace d N) := relativeCurlMatrix d N F e
  let I := Unit ⊕ RelativeFace d N
  let X : I → Field d N → ℝ := Sum.elim (fun _ g => |edgeResidual μ g e|) (fun F g => |D F| * |K F g|)
  let b : I → ℝ := Sum.elim (fun _ => B*μ) (fun F => |D F| * (B*δ))
  have hδ : 0<δ := exp_pos _
  have hres : Continuous (fun g => edgeResidual μ g e) := by
    simp only [edgeResidual_bilinear,cartesianBilinear];fun_prop
  have hX (i) : Continuous (X i) := by
    rcases i with u|F
    · exact hres.abs
    · exact continuous_const.mul (face_diff_cont μ r F).abs
  have H (i) : (∫ g, (X i g)^p ∂ν) ≤ (b i)^p := by
    rcases i with u|F
    · obtain H := (hA hm h₁ hN).2 e
      simp only [edgeResidual_physical hm,rpow_natCast] at H
      change (∫ g, |edgeResidual μ g e|^p ∂ν) ≤ (B*μ)^p
      rw [mul_pow]
      exact H.trans (mul_le_mul_of_nonneg_right haB (pow_nonneg hm.le _))
    · obtain H := ((hA hm h₁ hN).1 F).2 r
      have he : exp (-(μ/64)*r*p)=δ^p := by dsimp [δ];rw [← exp_nat_mul];congr 1;ring
      simp only [rpow_natCast,he] at H
      change (∫ g, (|D F| * |K F g|)^p ∂ν) ≤ (|D F| * (B*δ))^p
      simp only [mul_pow,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_right haB (pow_nonneg hδ.le _)))
        (pow_nonneg (abs_nonneg _) _)
  have hs := moment_sum_le ν p hp X b (fun i => by cases i <;> dsimp [b] <;> positivity)
    (fun i g => by cases i <;> dsimp [X] <;> positivity)
    (fun i => integrable_continuous_square (by norm_num) ((hX i).pow p)) H
  have hpoint (g : Field d N) : |localizedBondResidual μ r e g| ≤ ∑ i, X i g := by
    have he : localizedBondResidual μ r e g = edgeResidual μ g e + ∑ F, D F*K F g := by
      rw [← edgeResidual_physical hm]
      simp only [localizedBondResidual,Matrix.mulVec,dotProduct,D,K,Matrix.transpose_apply,mul_sub,Finset.sum_sub_distrib]
      ring
    rw [he]
    change _ ≤ ∑ i : Unit ⊕ RelativeFace d N, X i g
    rw [Fintype.sum_sum_type]
    simpa only [X,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,abs_mul] using
      (abs_add_le (edgeResidual μ g e) (∑ F, D F*K F g)).trans
        (add_le_add_left (Finset.abs_sum_le_sum_abs (fun F => D F*K F g) Finset.univ) _)
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => pow_nonneg (abs_nonneg _) p)
    (integrable_continuous_square (by norm_num) ((continuous_finset_sum _ fun i _ => hX i).pow p))
    (Filter.Eventually.of_forall fun g => pow_le_pow_left₀ (abs_nonneg _) (hpoint g) p)).trans
  apply hs.trans
  change (∑ i : Unit ⊕ RelativeFace d N, b i)^p ≤ _
  rw [Fintype.sum_sum_type]
  simp only [b,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,← Finset.sum_mul]
  have hsD : (∑ F, |D F|)≤8*(d:ℝ) := relativeCurl_column_abs_sum e
  apply pow_le_pow_left₀ (by positivity)
  change _ ≤ B*(1+8*(d:ℝ))*(μ+δ)
  nlinarith only [mul_le_mul_of_nonneg_right hsD (mul_nonneg hBp.le hδ.le),
    mul_nonneg (mul_nonneg hBp.le (Nat.cast_nonneg d)) hm.le, mul_nonneg hBp.le hδ.le]

end
end RFHeisenberg
