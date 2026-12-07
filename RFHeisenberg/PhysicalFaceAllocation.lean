import RFHeisenberg.PhysicalFaceOverlap
import RFHeisenberg.FaceChargeMoments

/-! Redistribution of the signed local face flux among the live bonds
according to the squared shortest angular differences, including boundary faces. -/
namespace RFHeisenberg.Wall
open Real MeasureTheory Matrix
noncomputable section
variable {d N : ℕ}

/-- A translated edge wholly on the exterior has no interior bond slot. -/
def faceSlot (F : RelativeFace d N) : Fin 4 → Option (PinnedEdgeSlot d N) :=
  let x := F.val.1
  let i := F.val.2.1
  let j := F.val.2.2
  ![some (x,i),(sideEnd x i).map (fun y => (y,j)),(sideEnd x j).map (fun y => (y,i)),some (x,j)]

private theorem face_square_slot (F : RelativeFace d N) (u : PinnedEdgeSlot d N → ℝ) (i : Fin 4) :
    faceEdges u F i ^2=(faceSlot F i).elim 0 (fun e => u e^2) := by
  fin_cases i <;> cases h : sideEnd F.val.1 F.val.2.1 <;> cases k : sideEnd F.val.1 F.val.2.2 <;>
    simp [faceEdges,faceSlot,sideRead,h,k]

private def faceSquares (a : Config d N) (F : RelativeFace d N) :=
  ∑ i, faceEdges (Seed.labelBond a) F i ^ 2

def facePortion (a : Config d N) (F : RelativeFace d N) (t k : ℝ) (i : Fin 4) :=
  t^2*k*relativeCurl (Seed.labelBond a) F * (faceEdges (Seed.labelBond a) F i)^2 / faceSquares a F

theorem facePortion_sum (a : Config d N) (F : RelativeFace d N) (t k : ℝ) :
    ∑ i, facePortion a F t k i = t^2*k*relativeCurl (Seed.labelBond a) F := by
  let s := faceSquares a F
  let u := faceEdges (Seed.labelBond a) F
  have he (i) : u i^2≤s := Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
  simp only [facePortion,←Finset.sum_div,←Finset.mul_sum]
  change _*s/s=_
  by_cases hz : s=0
  · have hzero i : u i=0 := by nlinarith only [he i,hz,sq_nonneg (u i)]
    have hcurl : relativeCurl (Seed.labelBond a) F=0 := by rw [←sum_faceEdges];exact Finset.sum_eq_zero (fun i _ => hzero i)
    simp [hcurl]
  · exact mul_div_cancel_right₀ _ hz

/-- Each individual share is absorbable into its own edge plus the cubic
field payment at this face. -/
theorem facePortion_bound (a : Config d N) (F : RelativeFace d N) (t k : ℝ) {η : ℝ} (hη : 0<η) (i : Fin 4) :
    |facePortion a F t k i| ≤ (2/π)*η*(faceEdges (Seed.labelBond a) F i)^2+(4*π/η^2)*t^6*|k|^3 := by
  let s := faceSquares a F
  let p := (faceEdges (Seed.labelBond a) F i)^2
  let c := (4*π/η^2)*t^6*|k|^3
  have hp : 0≤p := sq_nonneg _
  have hs : 0≤s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hps : p≤s := Finset.single_le_sum (fun j _ => sq_nonneg (faceEdges (Seed.labelBond a) F j)) (Finset.mem_univ i)
  have hc : 0≤c := by dsimp [c];positivity
  have H := physical_face_winding_payment a F t k hη
  rw [relativeCurlMatrix_mulVec] at H
  change |t^2*k*relativeCurl (Seed.labelBond a) F|≤(2/π)*η*s+c at H
  change |t^2*k*relativeCurl (Seed.labelBond a) F*p/s|≤(2/π)*η*p+c
  rw [abs_div,abs_mul,abs_of_nonneg hp,abs_of_nonneg hs]
  rcases eq_or_lt_of_le hs with h|h
  · rw [←h,div_zero];positivity
  · apply (div_le_iff₀ h).mpr
    apply (mul_le_mul_of_nonneg_right H hp).trans
    nlinarith only [mul_le_mul_of_nonneg_left hps hc]

def allocatedFlux (a : Config d N) (t : ℝ) (k : RelativeFace d N → ℝ) (e : PinnedEdgeSlot d N) :=
  ∑ F, ∑ i, if faceSlot F i=some e then facePortion a F t (k F) i else 0

theorem allocatedFlux_sum (a : Config d N) (t : ℝ) (k : RelativeFace d N → ℝ) :
    ∑ e, allocatedFlux a t k e=∑ F, t^2*k F*relativeCurl (Seed.labelBond a) F := by
  classical
  simp only [allocatedFlux]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F _
  rw [Finset.sum_comm,←facePortion_sum a F]
  apply Finset.sum_congr rfl
  intro i _
  cases H : faceSlot F i with
  | none =>
    have hp := face_square_slot F (Seed.labelBond a) i
    simp only [H,Option.elim_none] at hp
    simp [facePortion,hp]
  | some e => simp

theorem slot_multiplicity (e : PinnedEdgeSlot d N) :
    (∑ F : RelativeFace d N, ∑ i : Fin 4, if faceSlot F i=some e then (1:ℝ) else 0)≤8*d := by
  let u (j : PinnedEdgeSlot d N) : ℝ := if j=e then 1 else 0
  have H := physical_face_overlap u
  have h (F : RelativeFace d N) (i : Fin 4) : faceEdges u F i^2=(if faceSlot F i=some e then 1 else 0) := by
    rw [face_square_slot];cases he : faceSlot F i with
    | none => simp
    | some j => by_cases hj : j=e <;> simp [u,hj]
  simpa [h,u,ite_pow] using H

theorem allocatedFlux_bound (a : Config d N) (t : ℝ) (k : RelativeFace d N → ℝ) {η : ℝ} (hη : 0<η)
    (e : PinnedEdgeSlot d N) :
    |allocatedFlux a t k e|≤(8*d)*((2/π)*η)*(Seed.labelBond a e)^2+
      ∑ F, ∑ i, if faceSlot F i=some e then (4*π/η^2)*t^6*|k F|^3 else 0 := by
  classical
  let E := (2/π)*η*(Seed.labelBond a e)^2
  let w (F : RelativeFace d N) (i : Fin 4) : ℝ := if faceSlot F i=some e then 1 else 0
  let C (F : RelativeFace d N) (i : Fin 4) := if faceSlot F i=some e then (4*π/η^2)*t^6*|k F|^3 else 0
  have h (F : RelativeFace d N) (i : Fin 4) :
      |if faceSlot F i=some e then facePortion a F t (k F) i else 0|≤w F i*E+C F i := by
    by_cases he : faceSlot F i=some e
    · have H := facePortion_bound a F t (k F) hη i
      rw [face_square_slot,he] at H
      simpa [w,C,E,he] using H
    · simp [w,C,he]
  have hsum := (Finset.abs_sum_le_sum_abs (fun F : RelativeFace d N =>
    ∑ i, if faceSlot F i=some e then facePortion a F t (k F) i else 0) Finset.univ).trans
    (Finset.sum_le_sum fun F _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => h F i)))
  simp only [Finset.sum_add_distrib,←Finset.sum_mul] at hsum
  have hE : 0≤E := by dsimp [E];positivity
  apply hsum.trans
  have hz := mul_le_mul_of_nonneg_right (slot_multiplicity e) hE
  dsimp only [w,E,C] at *
  linarith only [hz]

end
end RFHeisenberg.Wall
