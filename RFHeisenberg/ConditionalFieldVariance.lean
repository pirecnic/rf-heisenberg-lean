import RFHeisenberg.FreezeFieldPolynomial
import Mathlib.Topology.Algebra.MvPolynomial

/-! Exterior-only coordinate Poincaré on the physical square. The field
inside the prescribed site set is fixed, both coordinates outside are
integrated against their original laws, and the original field is averaged
last. Thus an exponentially damped coordinate bound can be used on the tail. -/
namespace RFHeisenberg
open MeasureTheory MvPolynomial
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem partial_polynomial_cont (S : Finset ι) (P : MvPolynomial (ι×Fin 2) ℝ)
    (g : ι → Fin 2 → ℝ) : Continuous (fun h => evalField P (partialField S g h)) := by
  apply P.continuous_eval.comp
  apply continuous_pi
  intro z
  by_cases hz : z.1∈S
  · simpa only [partialField,if_pos hz] using (continuous_const : Continuous (fun _ : ι → Fin 2 → ℝ => g z.1 z.2))
  · simpa only [partialField,if_neg hz] using ((continuous_apply z.2).comp
      (continuous_apply z.1) : Continuous (fun h : ι → Fin 2 → ℝ => h z.1 z.2))

private theorem frozen_integral (S : Finset ι) (P : MvPolynomial (ι×Fin 2) ℝ) :
    let ν := squareFieldLaw ι 1
    (∫ g, ∫ h, evalField P (partialField S g h) ∂ν ∂ν) = ∫ g, evalField P g ∂ν := by
  let ν := squareFieldLaw ι 1
  letI : IsProbabilityMeasure (fieldSiteLaw 1) := isProbabilityMeasure_fieldSiteLaw (by norm_num)
  letI : IsProbabilityMeasure (fieldCoordinateLaw 1) := isProbabilityMeasure_fieldCoordinateLaw (by norm_num)
  dsimp only
  simp_rw [←frozenFieldPolynomial_eval]
  have hterm (e : ι×Fin 2 →₀ ℕ) (g : ι → Fin 2 → ℝ) :
      (∏ z : ι×Fin 2, eval (fun z : ι×Fin 2 => g z.1 z.2)
        (if z.1∈S then X z^e z else C (scalarMoment (e z)))) =
      ∏ x, ∏ k, if x∈S then (g x k)^e (x,k) else scalarMoment (e (x,k)) := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl;intro x _
    by_cases h : x∈S <;> simp [h]
  let f (e : ι×Fin 2 →₀ ℕ) (x : ι) (u : Fin 2 → ℝ) := ∏ k, if x∈S then u k^e (x,k) else scalarMoment (e (x,k))
  have hi (e x) : Continuous (f e x) := by by_cases h : x∈S <;> simp only [f,h,if_false,if_true] <;> fun_prop
  have hmon (e x) : (∫ u, f e x u ∂fieldSiteLaw 1) = ∏ k, scalarMoment (e (x,k)) := by
    by_cases h : x∈S
    · simp only [f,h,if_true,fieldSiteLaw,scalarMoment]
      exact integral_fintype_prod_eq_prod (fun k (a:ℝ) => a^e (x,k))
    · simp [f,h]
  conv_rhs => simp only [evalField_expansion]
  simp only [frozenFieldPolynomial,evalField,map_sum,map_mul,eval_C,map_prod,hterm]
  change (∫ g, ∑ e ∈ P.support, P.coeff e * ∏ x, f e x (g x) ∂ν) = _
  have hI (e : ι×Fin 2 →₀ ℕ) : Integrable (fun g => P.coeff e * ∏ x, f e x (g x)) ν :=
    integrable_continuous_square (by norm_num)
      (continuous_const.mul (continuous_finset_prod _ (fun x _ => (hi e x).comp (continuous_apply x))))
  rw [integral_finset_sum _ (fun e _ => hI e),
    integral_finset_sum _ (fun e _ => integrable_continuous_square (by norm_num) (by unfold fieldMonomial;fun_prop))]
  simp only [ν,squareFieldLaw,integral_const_mul,integral_fintype_prod_eq_prod,hmon]
  apply Finset.sum_congr rfl;intro e _
  rw [show (∫ g, fieldMonomial e g ∂Measure.pi (fun _ : ι => fieldSiteLaw 1))=∏ z, scalarMoment (e z) from
    integral_fieldMonomial e,Fintype.prod_prod_type]

private def sliceFull (S : Finset ι) (g : ι → Fin 2 → ℝ) (P : MvPolynomial (ι×Fin 2) ℝ) :=
  ∑ e ∈ P.support, C (P.coeff e)* ∏ z, if z.1∈S then C ((g z.1 z.2)^e z) else X z^e z

private theorem sliceFull_degree (S : Finset ι) (g : ι → Fin 2 → ℝ) (P : MvPolynomial (ι×Fin 2) ℝ) :
    (sliceFull S g P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_finsetSum_le
  intro e he
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finset_prod ..).trans
  have H (z : ι×Fin 2) : (if z.1∈S then C ((g z.1 z.2)^e z) else
      (X z : MvPolynomial (ι×Fin 2) ℝ)^e z).totalDegree ≤ e z := by
    split
    · rw [totalDegree_C];exact Nat.zero_le _
    · exact (totalDegree_pow ..).trans (by rw [totalDegree_X,mul_one])
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun z _ => H z)).trans
  rw [←e.sum_of_support_subset (Finset.subset_univ _) (fun _ k => k) (by simp)]
  exact le_totalDegree he

private theorem sliceFull_eval (S : Finset ι) (g h : ι → Fin 2 → ℝ) (P : MvPolynomial (ι×Fin 2) ℝ) :
    evalField (sliceFull S g P) h = evalField P (partialField S g h) := by
  unfold evalField
  conv_rhs => rw [eval_eq']
  simp only [sliceFull,map_sum,map_mul,eval_C,map_prod]
  apply Finset.sum_congr rfl;intro e _
  congr 1
  apply Finset.prod_congr rfl;intro z _
  by_cases hz : z.1∈S <;> simp [hz,partialField]

private theorem sliceFull_derivative (S : Finset ι) (g h : ι → Fin 2 → ℝ) (P : MvPolynomial (ι×Fin 2) ℝ)
    (i : ι×Fin 2) : evalField (pderiv i (sliceFull S g P)) h =
      if i.1∈S then 0 else evalField (pderiv i P) (partialField S g h) := by
  let coord (v : ι → Fin 2 → ℝ) (k : ι×Fin 2) := v k.1 k.2
  let update (r : ℝ) (y : ι) (k : Fin 2) := Function.update (coord h) i r (y,k)
  have hu (r) : coord (update r)=Function.update (coord h) i r := by funext ⟨y,k⟩;rfl
  have base : update (coord h i)=h := by
    funext y k;change Function.update (coord h) i (coord h i) (y,k)=_;rw [Function.update_eq_self]
  have H := (polynomial_coordinate_hasDerivAt (sliceFull S g P) (coord h) i (coord h i)).deriv
  rw [Function.update_eq_self] at H
  change deriv (fun r => eval (Function.update (coord h) i r) (sliceFull S g P)) (coord h i) = _ at H
  have hder : (fun r => eval (Function.update (coord h) i r) (sliceFull S g P)) =
      fun r => evalField P (partialField S g (update r)) := funext (fun r => by
        rw [←hu];exact sliceFull_eval ..)
  rw [hder] at H
  change eval (coord h) (pderiv i (sliceFull S g P)) = _
  rw [←H]
  by_cases hi : i.1∈S
  · rw [if_pos hi]
    have hfixed (r) : partialField S g (update r)=partialField S g h := by
      funext y k
      by_cases hy : y∈S
      · simp [partialField,hy]
      · have hne : (y,k)≠i := by
          rintro rfl;exact hy hi
        simp [partialField,hy,update,Function.update_of_ne hne,coord]
    simp only [hfixed,deriv_const]
  · rw [if_neg hi]
    have he (r) : coord (partialField S g (update r)) = Function.update (coord (partialField S g h)) i r := by
      funext ⟨y,k⟩
      by_cases hki : (y,k)=i
      · subst i;simp [coord,update,partialField,hi]
      · by_cases hy : y∈S <;> simp [coord,update,partialField,hy,Function.update_of_ne hki]
    change deriv (fun r => eval (coord (partialField S g (update r))) P) _ = _
    simp_rw [he]
    have hh : coord h i = coord (partialField S g h) i := by simp [coord,partialField,hi]
    rw [hh,(polynomial_coordinate_hasDerivAt ..).deriv,Function.update_eq_self]
    rfl

theorem physical_conditional_poincare (S : Finset ι) (P : MvPolynomial (ι×Fin 2) ℝ) (hd : P.totalDegree≤4) :
    let ν := squareFieldLaw ι 1
    (∫ g, (evalField P g - ∫ h, evalField P (partialField S g h) ∂ν)^2 ∂ν) ≤
      ∑ i : ι×Fin 2, if i.1∈S then 0 else ∫ g, (evalField (pderiv i P) g)^2 ∂ν := by
  let ν := squareFieldLaw ι 1
  let Q := P - frozenFieldPolynomial S P
  have q (g) : evalField Q g=evalField P g-∫ h, evalField P (partialField S g h) ∂ν := by
    change eval _ (P-_) = _
    rw [map_sub,frozenFieldPolynomial_eval (S:=S) (P:=P) g |>.symm]
    rfl
  have hstep (g) : (∫ h, (evalField Q (partialField S g h))^2 ∂ν) ≤
      ∑ i : ι×Fin 2, if i.1∈S then 0 else ∫ h, (evalField (pderiv i P) (partialField S g h))^2 ∂ν := by
    have Hp := physical_polynomial_poincare (sliceFull S g P) ((sliceFull_degree ..).trans hd)
    have rep (h k : ι → Fin 2 → ℝ) : partialField S (partialField S g h) k=partialField S g k := by
      funext y i;by_cases hy : y∈S <;> simp [partialField,hy]
    dsimp only at Hp
    simp only [sliceFull_eval,sliceFull_derivative,q,rep] at Hp ⊢
    apply Hp.trans_eq
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.1∈S <;> simp only [h,if_false,if_true,zero_pow (by decide : (2:ℕ)≠0),integral_zero] <;> rfl
  have hI (P : MvPolynomial (ι×Fin 2) ℝ) : Integrable (evalField (frozenFieldPolynomial S P)) ν :=
    integrable_continuous_square (by norm_num) ((frozenFieldPolynomial S P).continuous_eval.comp
      (continuous_pi fun i => (continuous_apply i.2).comp (continuous_apply i.1)))
  have hpow (P : MvPolynomial (ι×Fin 2) ℝ) (g) : evalField (P^2) g=(evalField P g)^2 := map_pow .. 
  have hh (i : ι×Fin 2) : Integrable (fun g => if i.1∈S then (0:ℝ) else
      ∫ h, (evalField (pderiv i P) (partialField S g h))^2 ∂ν) ν := by
    by_cases h : i.1∈S
    · simp [h]
    · simp only [if_neg h,←hpow,ν,←frozenFieldPolynomial_eval];exact hI _
  have H := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun g => integral_nonneg fun h => sq_nonneg _))
    (integrable_finset_sum Finset.univ (fun i _ => hh i)) (Filter.Eventually.of_forall hstep)
  dsimp only at H ⊢
  have refresh (p : MvPolynomial (ι×Fin 2) ℝ) : (∫ g, ∫ h, (evalField p (partialField S g h))^2 ∂ν ∂ν) =
      ∫ g, (evalField p g)^2 ∂ν := by
    have hh := frozen_integral S (p^2)
    dsimp only at hh
    simpa only [hpow] using hh
  rw [refresh,integral_finset_sum _ (fun i _ => hh i)] at H
  change (∫ g, (evalField P g-∫ h, evalField P (partialField S g h) ∂ν)^2 ∂ν) ≤ _
  simp_rw [←q]
  apply H.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.1∈S
  · simp only [if_pos h,integral_zero]
  · simp only [if_neg h];exact refresh _

end
end RFHeisenberg
