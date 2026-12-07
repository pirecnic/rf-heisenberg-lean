import RFHeisenberg.SquareFieldVariance
import RFHeisenberg.LocalFirstResponse

/-! Integrating only the unread sites of a physical field polynomial preserves
its total-degree bound. Both coordinates at each site are refreshed together. -/
namespace RFHeisenberg
open MeasureTheory MvPolynomial
noncomputable section
variable {ι : Type*} [Fintype ι]

def partialField (S : Finset ι) [DecidableEq ι] (g h : ι → Fin 2 → ℝ) (x : ι) :=
  if x∈S then g x else h x

def frozenFieldPolynomial [DecidableEq ι] (S : Finset ι) (P : MvPolynomial (ι × Fin 2) ℝ) :
    MvPolynomial (ι × Fin 2) ℝ :=
  ∑ e ∈ P.support, C (P.coeff e) * ∏ z, if z.1∈S then X z^(e z) else C (scalarMoment (e z))

theorem frozenFieldPolynomial_degree [DecidableEq ι] (S : Finset ι) (P : MvPolynomial (ι × Fin 2) ℝ) :
    (frozenFieldPolynomial S P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_finsetSum_le
  intro e he
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finset_prod ..).trans
  have H (z : ι × Fin 2) : (if z.1∈S then (X z : MvPolynomial (ι × Fin 2) ℝ)^(e z)
        else C (scalarMoment (e z))).totalDegree ≤ e z := by
    split
    · exact (totalDegree_pow ..).trans (by rw [totalDegree_X,mul_one])
    · simp
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun z _ => H z)
  apply h.trans
  rw [←e.sum_of_support_subset (Finset.subset_univ _) (fun _ k => k) (by simp)]
  exact le_totalDegree he

theorem frozenFieldPolynomial_eval [DecidableEq ι] (S : Finset ι) (P : MvPolynomial (ι × Fin 2) ℝ)
    (g : ι → Fin 2 → ℝ) :
    evalField (frozenFieldPolynomial S P) g =
      ∫ h, evalField P (partialField S g h) ∂squareFieldLaw ι 1 := by
  classical
  letI := isProbabilityMeasure_fieldSiteLaw (by norm_num : 0<(1:ℝ))
  letI := isProbabilityMeasure_fieldCoordinateLaw (by norm_num : 0<(1:ℝ))
  have hcont (h₀ : ι → Fin 2 → ℝ) : Continuous (partialField S h₀) := by
    apply continuous_pi
    intro y
    by_cases hy : y∈S <;> first
      | simpa only [partialField,if_pos hy] using (continuous_const : Continuous (fun _ : ι → Fin 2 → ℝ => h₀ y))
      | simpa only [partialField,if_neg hy] using (continuous_apply y : Continuous (fun h : ι → Fin 2 → ℝ => h y))
  have H (e : ι × Fin 2 →₀ ℕ) : (∫ h, fieldMonomial e (partialField S g h) ∂squareFieldLaw ι 1) =
      ∏ z : ι × Fin 2, if z.1∈S then g z.1 z.2^(e z) else scalarMoment (e z) := by
    let p (y : ι) (v : Fin 2 → ℝ) := ∏ k, (if y∈S then g y k else v k)^(e (y,k))
    change (∫ h, ∏ y, ∏ k, (partialField S g h y k)^e (y,k) ∂_) = _
    have he (h) (y : ι) : (∏ k, (partialField S g h y k)^e (y,k))=p y (h y) := by
      by_cases hy : y∈S <;> simp [partialField,p,hy]
    simp_rw [he]
    rw [squareFieldLaw,integral_fintype_prod_eq_prod p,Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro y _
    by_cases hy : y∈S
    · simp [p,hy]
    · simp only [p,hy,if_false,fieldSiteLaw,scalarMoment]
      exact integral_fintype_prod_eq_prod (fun k (u:ℝ) => u^e (y,k))
  simp_rw [evalField_expansion P]
  rw [integral_finset_sum _ (fun e _ => integrable_continuous_square (by norm_num) (by
    unfold fieldMonomial; have hc := hcont g;fun_prop))]
  simp only [integral_const_mul,H,evalField,frozenFieldPolynomial,map_sum,map_mul,eval_C,map_prod]
  apply Finset.sum_congr rfl;intro e _
  congr 1
  apply Finset.prod_congr rfl;intro z _
  split_ifs <;> simp_all only [map_pow,eval_X,eval_C]

theorem readBall_polynomial [DecidableEq ι] (S : Finset ι) (P : MvPolynomial (ι × Fin 2) ℝ) :
    ∃ Q : MvPolynomial (ι × Fin 2) ℝ, Q.totalDegree≤P.totalDegree ∧ ∀ g,
      evalField Q g=evalField P g - ∫ h, evalField P (partialField S g h) ∂squareFieldLaw ι 1 := by
  refine ⟨P-frozenFieldPolynomial S P,(totalDegree_sub ..).trans (max_le le_rfl (frozenFieldPolynomial_degree S P)),?_⟩
  intro g
  exact (map_sub (eval _) ..).trans (congrArg (fun z => evalField P g-z) (frozenFieldPolynomial_eval S P g))

end
end RFHeisenberg
