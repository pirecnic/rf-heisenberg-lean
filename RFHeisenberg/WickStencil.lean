import RFHeisenberg.HomogeneousField

/-! # A finite planar evaluation formula for the order-four Wick contraction

At a single site take the six equally weighted values -1,1,0,0,0,0
independently in each coordinate. Its variance is 1/3,
fourth moment 1/3. Rotation to the longitudinal/transverse frame preserves
every joint moment of total degree at most four.
-/

namespace RFHeisenberg
open MeasureTheory MvPolynomial
noncomputable section

def wickNode (i : Fin 6) : ℝ := if i.val = 0 then 1 else if i.val = 1 then -1 else 0
abbrev WickPair := Fin 6 × Fin 6

def rotatedWickSite (s : ℝ) (v : WickPair) (i : Fin 2) : ℝ :=
  if i = 0 then (Real.cos s)*wickNode v.1 - (Real.sin s)*wickNode v.2
  else (Real.sin s)*wickNode v.1 + (Real.cos s)*wickNode v.2

private theorem wick_small (k : ℕ) (hk : k ≤ 4) :
    wickMoment k = if k=0 then 1 else if k=2 ∨ k=4 then 1/3 else 0 := by
  letI := isProbabilityMeasure_fieldCoordinateLaw (by norm_num : (0:ℝ)<1)
  interval_cases k <;>
    norm_num [wickMoment,scalarMoment,integral_id_fieldCoordinateLaw (by norm_num : (0:ℝ)<1),
      integral_pow_fieldCoordinateLaw (by norm_num : (0:ℝ)<1)]

private theorem wick_node_sum (f : ℝ → ℝ) :
    (∑ i, f (wickNode i)) = f 1 + f (-1) + 4 * f 0 := by
  norm_num [Fin.sum_univ_succ,wickNode,Fin.val_succ]
  ring

private theorem two_four_moment (c b : ℝ) (hc : c^2+b^2=1) (i j : ℕ) (hij : i+j ≤ 4) :
    (∑ v : WickPair, (c*wickNode v.1-b*wickNode v.2)^i *
      (b*wickNode v.1+c*wickNode v.2)^j /36) = wickMoment i * wickMoment j := by
  rw [wick_small i (by omega),wick_small j (by omega),Fintype.sum_prod_type]
  let F (z w : ℝ) := (c*z-b*w)^i * (b*z+c*w)^j /36
  change (∑ t : Fin 6, ∑ k : Fin 6, F (wickNode t) (wickNode k)) = _
  have firstSum (t : Fin 6) :
      (∑ k : Fin 6, F (wickNode t) (wickNode k)) =
        F (wickNode t) 1 + F (wickNode t) (-1) + 4*F (wickNode t) 0 :=
    wick_node_sum (F (wickNode t))
  simp_rw [firstSum]
  rw [wick_node_sum (fun z => F z 1 + F z (-1) + 4*F z 0)]
  dsimp only [F]
  have hc4 : (c^2+b^2)^2=1 := by rw [hc]; norm_num
  have hi : i ≤ 4 := by omega
  have hj : j ≤ 4 := by omega
  interval_cases i <;> interval_cases j <;> first
  | omega
  | norm_num <;> nlinarith only [hc,hc4]

theorem rotatedWickSite_moment (s : ℝ) (e : Fin 2 → ℕ) (he : ∑ k, e k ≤ 4) :
    (∑ v : WickPair, (∏ k, (rotatedWickSite s v k)^(e k))/36) =
      ∏ k, wickMoment (e k) := by
  simp only [Fin.sum_univ_two] at he
  simpa [Fin.prod_univ_two,rotatedWickSite] using two_four_moment (Real.cos s) (Real.sin s)
    (Real.cos_sq_add_sin_sq s) (e 0) (e 1) he

def stencilAverage {ι : Type*} [Fintype ι] (f : (ι → WickPair) → ℝ) : ℝ := by
  classical
  exact (∑ v, f v) / 36^(Fintype.card ι)

variable {ι : Type*} [Fintype ι]

theorem stencilAverage_odd (f : (ι → WickPair) → ℝ) (R : (ι → WickPair) ≃ (ι → WickPair))
    (h : ∀ v, f (R v) = -f v) : stencilAverage f = 0 := by
  classical
  have hs := R.sum_comp f
  simp_rw [h] at hs
  rw [Finset.sum_neg_distrib] at hs
  unfold stencilAverage
  have hzero : (∑ v, f v) = 0 := by linarith only [hs]
  rw [hzero,zero_div]

theorem stencil_fieldMonomial (s : ℝ) (e : ι × Fin 2 → ℕ) (he : ∑ i, e i = 4) :
    stencilAverage (fun v => fieldMonomial e (fun x => rotatedWickSite s (v x))) =
      ∏ i, wickMoment (e i) := by
  classical
  have hsite (x : ι) : ∑ i, e (x,i) ≤ 4 := by
    rw [← he,Fintype.sum_prod_type]
    exact Finset.single_le_sum (fun y _ => Nat.zero_le (∑ i, e (y,i))) (Finset.mem_univ x)
  rw [Fintype.prod_prod_type]
  simp_rw [← rotatedWickSite_moment s (fun i => e (_,i)) (hsite _)]
  rw [Fintype.prod_sum]
  simp only [stencilAverage,fieldMonomial,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Finset.sum_div]

theorem wickField_eq_stencil (s : ℝ) (P : MvPolynomial (ι × Fin 2) ℝ) (hP : P.IsHomogeneous 4) :
    wickField P = stencilAverage (fun v => evalField P (fun x => rotatedWickSite s (v x))) := by
  classical
  have hs (e) (he : e ∈ P.support) : ∑ z, e z = 4 := by
    rw [← Finsupp.degree_eq_sum]
    by_contra hn
    exact (Finsupp.mem_support_iff.mp he) (hP.coeff_eq_zero hn)
  unfold wickField
  simp_rw [evalField_expansion]
  unfold stencilAverage
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.mul_sum, mul_div_assoc]
  congr 1
  exact (stencil_fieldMonomial s e (hs e he)).symm

end
end RFHeisenberg
