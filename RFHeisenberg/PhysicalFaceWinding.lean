import RFHeisenberg.ActualSeedGeometry
import RFHeisenberg.RelativeCurl
import RFHeisenberg.PinnedBlockMean

/-! Winding estimates on the physical relative complex. The signed
principal differences may differ from real gradients by integer turns,
including bonds incident on upper and lower Dirichlet pins. -/

namespace RFHeisenberg.Wall
open Matrix
noncomputable section
variable {d N : ℕ}

private theorem labelBond_mod_gradient (a : Config d N) (e : PinnedEdgeSlot d N) :
    ((Seed.labelBond a e : ℝ) : Real.Angle) =
      ((pinnedGradient (fun x => (a x).toReal) e : ℝ) : Real.Angle) := by
  rcases e with ⟨x,i,b⟩
  cases b <;> cases hn : nextSite x i <;> by_cases h : (x i).val = 0 <;>
    simp [Seed.labelBond, pinnedGradient, principalBond, pinnedValue, hn, h]

private theorem sideRead_mod {u v : PinnedEdgeSlot d N → ℝ}
    (he : ∀ e, (u e : Real.Angle) = (v e : Real.Angle)) (x : Option (Site d N)) (i : Fin d × Bool) :
    ((sideRead u x i : ℝ) : Real.Angle) = ((sideRead v x i : ℝ) : Real.Angle) := by
  cases x with
  | none => rfl
  | some y => exact he (y,i)

/-- The circulation of the actual signed labels is an integer turn at
every physical face. Real lifts need not be consistent along any cycle. -/
theorem label_curl_mod (a : Config d N) (F : RelativeFace d N) :
    ((relativeCurl (Seed.labelBond a) F : ℝ) : Real.Angle) = 0 := by
  let f (x : Site d N) := (a x).toReal
  have H : ((relativeCurl (pinnedGradient f) F : ℝ) : Real.Angle) = 0 := by
    rw [relativeCurl_gradient, Real.Angle.coe_zero]
  simp only [relativeCurl,Real.Angle.coe_sub,Real.Angle.coe_add] at H ⊢
  exact (by
    simp_rw [sideRead_mod (labelBond_mod_gradient a), labelBond_mod_gradient a]
    exact H)

def faceEdges (u : PinnedEdgeSlot d N → ℝ) (F : RelativeFace d N) : Fin 4 → ℝ :=
  let x := F.val.1
  let i := F.val.2.1
  let j := F.val.2.2
  ![u (x,i), sideRead u (sideEnd x i) j, -sideRead u (sideEnd x j) i, -u (x,j)]

theorem sum_faceEdges (u : PinnedEdgeSlot d N → ℝ) (F : RelativeFace d N) :
    ∑ i, faceEdges u F i = relativeCurl u F := by
  simp [faceEdges,relativeCurl,Fin.sum_univ_four,sub_eq_add_neg]

theorem labelBond_le_pi (a : Config d N) (e : PinnedEdgeSlot d N) :
    |Seed.labelBond a e| ≤ Real.pi := by
  unfold Seed.labelBond
  split_ifs <;> first | exact Real.Angle.abs_toReal_le_pi _ | simpa using Real.pi_pos.le

theorem abs_faceEdge_le_pi (a : Config d N) (F : RelativeFace d N) (i : Fin 4) :
    |faceEdges (Seed.labelBond a) F i| ≤ Real.pi := by
  have hb (x : Option (Site d N)) (q : Fin d × Bool) : |sideRead (Seed.labelBond a) x q| ≤ Real.pi := by
    cases x with
    | none => simpa [sideRead] using Real.pi_pos.le
    | some y => exact labelBond_le_pi a (y,q)
  fin_cases i <;> simp [faceEdges, hb, labelBond_le_pi]

theorem physical_face_winding_payment (a : Config d N) (F : RelativeFace d N)
    (t k : ℝ) {η : ℝ} (hη : 0 < η) :
    |t^2*k*((relativeCurlMatrix d N *ᵥ Seed.labelBond a) F)| ≤
      (2/Real.pi)*η*(∑ i, (faceEdges (Seed.labelBond a) F i)^2) +
        (4*Real.pi/η^2)*t^6*|k|^3 := by
  rw [relativeCurlMatrix_mulVec, ← sum_faceEdges]
  exact face_winding_payment _ (by rw [sum_faceEdges]; exact label_curl_mod a F)
    (abs_faceEdge_le_pi a F) t k hη

theorem labelBond_square_sum (a : Config d N) :
    (∑ e : PinnedEdgeSlot d N, (Seed.labelBond a e)^2) = ∑ i, ∑ x, bondCost a i x := by
  have he (p q : Real.Angle) : principalBond p q ^ 2 = dist p q ^ 2 := by
    rw [dist_eq_norm, ← dist_zero_right, dist_zero_eq_abs_toReal, sq_abs]
    rfl
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (x i).val=0 <;> simp [Seed.labelBond,bondCost,h,he,add_comm]

end
end RFHeisenberg.Wall
