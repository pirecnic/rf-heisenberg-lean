import RFHeisenberg.ContourFamily
import RFHeisenberg.ContourChaining

/-! # Entropy of successive projections evaluated at physical sites

The family is indexed before either projection. Distinct indices can induce
the same map or the same pair on the observation box. Restriction can only
decrease the number of projection pairs.
-/

namespace RFHeisenberg.Chaining
open RFHeisenberg.Block
noncomputable section
open scoped Classical

def projectionEntropyCoeff (d : ℕ) : ℝ :=
  |codeEntropyConstant d (64*d^2) + 64*d^2| + 1

theorem projectionEntropyCoeff_pos (d : ℕ) : 0 < projectionEntropyCoeff d := by
  unfold projectionEntropyCoeff
  positivity

def evaluatedProjection {d N : ℕ} {ext : FieldColor} (cell : Site d N → LatticePoint d)
    (u : FiniteColoring d ext) (j : ℕ) : FieldMap d N :=
  fun x => projectedColor u.val (2^j) (ownerCell (2^j) (cell x))

private theorem fieldColor_card : Fintype.card FieldColor = 8 := by
  simp [FieldColor, Fintype.card_perm]

/-- Cardinalities of individual images, with their full-space support and
all their bounded complementary components retained until after counting. -/
theorem levelImage_entropy {d n : ℕ} (hd : 2 ≤ d) {I : Type*} [Fintype I]
    {ext : FieldColor} (color : I → FiniteColoring d ext)
    (hc : ∀ i, IsContourColoring n (color i)) (j : ℕ) :
    (((Finset.univ.image (fun i => projectedMap (color i) (2^j) (by positivity))).card : ℕ) : ℝ) ≤
      Real.exp (projectionEntropyCoeff d * n * ((j:ℝ)+1) / (2:ℝ)^(j*(d-1))) := by
  classical
  have h := contour_projection_entropy (s := 2^j) hd (by positivity) fieldColor_card
    (Finset.univ.image (fun i => projectedMap (color i) (2^j) (by positivity))) (n := n) (by
      intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨color i,hc i,rfl⟩)
  apply h.trans (Real.exp_le_exp.mpr ?_)
  have hc' : codeEntropyConstant d (64*d^2) + 64*d^2 ≤ projectionEntropyCoeff d :=
    (le_abs_self _).trans (by unfold projectionEntropyCoeff; linarith)
  have hlog : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  push_cast
  rw [Real.log_pow, ← pow_mul]
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc
    _ ≤ projectionEntropyCoeff d * ((n:ℝ)/2^(j*(d-1))) * (1+j*Real.log 2) := by gcongr
    _ ≤ projectionEntropyCoeff d * ((n:ℝ)/2^(j*(d-1))) * (1+j*1) := by
      have hh := projectionEntropyCoeff_pos d
      gcongr
    _ = _ := by ring

/-- Physical link count with the factor two for the two-sided probability
tail included. The cutoff condition is only needed to pay this factor. -/
theorem evaluatedProjection_link_entropy {d N n : ℕ} (hd : 2 ≤ d)
    {I : Type*} [Fintype I] {ext : FieldColor} (color : I → FiniteColoring d ext)
    (hc : ∀ i, IsContourColoring n (color i)) (cell : Site d N → LatticePoint d)
    (j K : ℕ) (hscale : (2^j)^(d-1) ≤ K*n) :
    2*((projectionLinks (fun i => evaluatedProjection cell (color i)) j).card : ℝ) ≤
      Real.exp ((K+3*projectionEntropyCoeff d)*n*((j:ℝ)+1)/(2:ℝ)^(j*(d-1))) := by
  classical
  let S (l : ℕ) := Finset.univ.image (fun i => projectedMap (color i) (2^l) (by positivity))
  let restrict (l : ℕ) (v : FiniteColoring d ext) : FieldMap d N :=
    fun x => v.val (ownerCell (2^l) (cell x))
  let both (v : FiniteColoring d ext × FiniteColoring d ext) :=
    (restrict j v.1, restrict (j+1) v.2)
  have hsub : projectionLinks (fun i => evaluatedProjection cell (color i)) j ⊆
      ((S j) ×ˢ (S (j+1))).image both := by
    intro e he
    obtain ⟨i,rfl⟩ := (mem_projectionLinks _ _ _).mp he
    exact Finset.mem_image.mpr ⟨(projectedMap (color i) (2^j) (by positivity),
      projectedMap (color i) (2^(j+1)) (by positivity)), Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
      Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, rfl⟩
  have hcount := (Finset.card_le_card hsub).trans (Finset.card_image_le)
  rw [Finset.card_product] at hcount
  let D := (2:ℝ)^(j*(d-1))
  let R := (n:ℝ)*((j:ℝ)+1)/D
  have hD : 0 < D := by dsimp [D]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hnext : D ≤ (2:ℝ)^((j+1)*(d-1)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (Nat.le_succ j))
  have h₁ : ((S j).card : ℝ) ≤ Real.exp (projectionEntropyCoeff d * R) := by
    simpa only [R,D,mul_div_assoc,mul_assoc] using levelImage_entropy hd color hc j
  have h₂ : ((S (j+1)).card : ℝ) ≤ Real.exp (2*projectionEntropyCoeff d * R) := by
    apply (levelImage_entropy hd color hc (j+1)).trans (Real.exp_le_exp.mpr ?_)
    calc
      _ ≤ projectionEntropyCoeff d * n * (((j+1:ℕ):ℝ)+1) / D := by
        apply div_le_div_of_nonneg_left _ hD hnext
        have hh := projectionEntropyCoeff_pos d
        positivity
      _ ≤ _ := by
        dsimp [R]
        push_cast
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hD.le
        nlinarith only [mul_nonneg (projectionEntropyCoeff_pos d).le
          (show 0 ≤ (n:ℝ)*(j:ℝ) by positivity)]
  have hbase : 1 ≤ K*R := by
    have hb : D ≤ (K:ℝ)*n := by
      dsimp [D]
      rw [pow_mul]
      exact_mod_cast hscale
    dsimp [R]
    rw [← mul_div_assoc, le_div_iff₀ hD, one_mul]
    nlinarith only [hb, mul_nonneg (by positivity : 0 ≤ (K:ℝ)*n) (by positivity : 0 ≤ (j:ℝ))]
  have htwo : (2:ℝ) ≤ Real.exp (K*R) := by linarith only [Real.add_one_le_exp ((K:ℝ)*R), hbase]
  calc
    _ ≤ 2 * (((S j).card : ℝ) * (S (j+1)).card) := by gcongr; exact_mod_cast hcount
    _ ≤ Real.exp (K*R) * (Real.exp (projectionEntropyCoeff d * R) *
      Real.exp (2*projectionEntropyCoeff d * R)) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [R,D]; ring

end
end RFHeisenberg.Chaining
