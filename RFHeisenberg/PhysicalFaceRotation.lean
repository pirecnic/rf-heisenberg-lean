import RFHeisenberg.PhysicalEndpointRotation
import RFHeisenberg.LocalCorrectedFlux

/-! The physical localized face potential is invariant under common rotations
of its two Cartesian field coordinates on its actual finite read. -/
namespace RFHeisenberg
open Real Function Matrix MeasureTheory
noncomputable section
variable {d N : ℕ}

private theorem planar_skew (u v : Site d N → ℝ) (e : PinnedEdgeSlot d N) :
    planarCurrent v u e= -planarCurrent u v e := by
  unfold planarCurrent
  split <;> ring

theorem faceBilinearKernel_skew (μ : ℝ) (F : RelativeFace d N) (y z : Site d N) :
    faceBilinearKernel μ F z y= -faceBilinearKernel μ F y z := by
  unfold faceBilinearKernel
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [planar_skew (fun x => ((angularOperator d N μ)⁻¹) x y) (fun x => ((angularOperator d N μ)⁻¹) x z)]
  ring

private theorem bilinear_quarter (A : Site d N → Site d N → ℝ)
    (ha : ∀ i j, A j i= -A i j) (g : Field d N) :
    cartesianBilinear A (quarterSpinField g)=cartesianBilinear A g := by
  unfold cartesianBilinear
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [quarterSpinField,Matrix.cons_val_zero,Matrix.cons_val_one,ha i j]
  ring

private theorem face_reads (μ : ℝ) (F : RelativeFace d N) (x : Site d N) (r : ℕ)
    (g h : Field d N) (he : ∀ y, responseRadius x y≤r → g y=h y) :
    localFacePotential μ F x r g=localFacePotential μ F x r h := by
  have hr (v) : readBallField x r g v=readBallField x r h v := by
    funext y
    by_cases hy : responseRadius x y≤r <;> simp [readBallField,hy,he]
  unfold localFacePotential
  simp only [hr]

/-- Covariance holds without assumptions about the field outside the read ball. -/
theorem localFacePotential_quarter_reads (μ : ℝ) (F : RelativeFace d N) (x : Site d N) (r k : ℕ)
    (g h : Field d N) (he : ∀ y, responseRadius x y≤r → h y=(quarterSpinField^[k]) g y) :
    localFacePotential μ F x r h=localFacePotential μ F x r g := by
  rw [face_reads μ F x r h _ he]
  let A := faceBilinearKernel μ F
  let B := outsidePairKernel A x r
  have hA i j : A j i= -A i j := faceBilinearKernel_skew μ F i j
  have hB i j : B j i= -B i j := by
    by_cases hz : responseRadius x i≤r ∧ responseRadius x j≤r
    · simp only [B,outsidePairKernel,if_pos hz,if_pos hz.symm,neg_zero]
    · have hz' : ¬(responseRadius x j≤r ∧ responseRadius x i≤r) := fun hh => hz hh.symm
      simp only [B,outsidePairKernel,if_neg hz,if_neg hz',hA i j]
  have hb (v : Field d N) : localFacePotential μ F x r v=cartesianBilinear A v-cartesianBilinear B v := by
    have h := face_localization_bilinear μ F x r v
    rw [physical_face_bilinear] at h
    change cartesianBilinear A v-localFacePotential μ F x r v=cartesianBilinear B v at h
    linarith only [h]
  have step (v : Field d N) : localFacePotential μ F x r (quarterSpinField v)=localFacePotential μ F x r v := by
    rw [hb,hb,bilinear_quarter A hA,bilinear_quarter B hB]
  clear he h
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',step,ih]

/-- On an interior edge, subtracting the localized curl preserves the
quarter-turn covariance of the physical residual current. -/
theorem correctedFluxResidual_quarter_reads (hd : 0<d) (μ t δ : ℝ) (r k : ℕ)
    (e : PinnedEdgeSlot d N) (y : Site d N) (hy : edgeNext e=some y) (g h : Field d N)
    (hr : ∀ z, responseRadius e.1 z≤r+1 → h z=(quarterSpinField^[k]) g z) :
    correctedFluxResidual μ t δ r e h=correctedFluxResidual μ t δ r e g := by
  let j := (quarterSpinField^[k]) g
  rw [correctedFluxResidual_reads μ t δ r e h j hr]
  have hf : physicalCorrectedBondFlux μ t δ r e j=physicalCorrectedBondFlux μ t δ r e g :=
    (physical_bond_quarter_reads hd μ t δ r k g j e y hy (fun _ _ => rfl) (fun _ _ => rfl)).2.1
  have hq : (fun F : RelativeFace d N => localFacePotential μ F F.1.1 r j) =
      fun F => localFacePotential μ F F.1.1 r g :=
    funext fun F => localFacePotential_quarter_reads μ F F.1.1 r k g j (fun _ _ => rfl)
  simp only [correctedFluxResidual,hf,hq]

end
end RFHeisenberg
