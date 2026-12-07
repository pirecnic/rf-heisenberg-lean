import RFHeisenberg.HomogeneousAngularResponse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Sampling a homogeneous angular polynomial on distinct finite slopes.
The interpolation weights and all of their derivative bounds depend only
on the degree and derivative order. -/
namespace RFHeisenberg
open Real Matrix MvPolynomial
noncomputable section

def angularBasis (n : ℕ) (j : Fin (n+1)) (s : ℝ) := cos s^(n-j.val)*sin s^j.val
def angularNode {n : ℕ} (i : Fin (n+1)) := arctan (i.val : ℝ)

def angularCardinal (n : ℕ) (i : Fin (n+1)) (s : ℝ) :=
  (∑ j, angularBasis n j s * (vandermonde (fun k : Fin (n+1) => (k.val:ℝ)))⁻¹ j i) /
    (cos (angularNode i))^n

theorem angular_interpolation {n : ℕ} (P : MvPolynomial (Fin 2) ℝ) (hp : P.IsHomogeneous n) :
    let f := fun s => eval (![cos s,sin s] : Fin 2 → ℝ) P
    ∀ s, f s=∑ i : Fin (n+1), f (angularNode i)*angularCardinal n i s := by
  classical
  let f := fun s => eval (![cos s,sin s] : Fin 2 → ℝ) P
  let b (j : Fin (n+1)) := ∑ e ∈ P.support, if e 1=j.val then P.coeff e else 0
  let V := vandermonde (fun k : Fin (n+1) => (k.val:ℝ))
  have hform (s) : f s = ∑ j, angularBasis n j s*b j := by
    simp only [f,eval_eq',Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,b,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    have hdeg : e 0+e 1=n := by
      rw [←Fin.sum_univ_two,← Finsupp.degree_eq_sum]
      by_contra h
      exact (Finsupp.mem_support_iff.mp he) (hp.coeff_eq_zero h)
    let j : Fin (n+1) := ⟨e 1,by omega⟩
    rw [Finset.sum_eq_single j]
    · simp [j,angularBasis,show n-e 1=e 0 by omega,mul_comm]
    · intro k _ hk
      have hne : e 1 ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · simp
  have hnode (i j : Fin (n+1)) :
      angularBasis n j (angularNode i) = (cos (angularNode i))^n*V i j := by
    have hs : sin (angularNode i) = cos (angularNode i)*(i.val:ℝ) := by
      simp only [angularNode,sin_arctan,cos_arctan,div_eq_mul_inv,one_mul,mul_comm]
    unfold angularBasis
    rw [hs,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : j.val≤n)]
    rfl
  let c (i : Fin (n+1)) := cos (angularNode i)^n
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr (fun i j h => by
    apply Fin.ext;exact_mod_cast h))
  have hb : b=V⁻¹ *ᵥ (fun i => f (angularNode i)/c i) := by
    have he (i : Fin (n+1)) : f (angularNode i)/c i=(V *ᵥ b) i := by
      have hc : c i ≠ 0 := pow_ne_zero _ (cos_arctan_pos _).ne'
      rw [hform]
      simp only [hnode,Matrix.mulVec,dotProduct, mul_assoc,←Finset.mul_sum]
      change c i*_ /c i=_
      field_simp
    simp only [he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hV,Matrix.one_mulVec]
  change ∀ s, f s=∑ i : Fin (n+1), f (angularNode i)*angularCardinal n i s
  intro s
  rw [hform]
  conv_lhs => rw [hb]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,angularCardinal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,c,V,mul_comm,mul_left_comm,mul_assoc]

theorem angularCardinal_smooth (n : ℕ) (i : Fin (n+1)) {v : ℕ} : ContDiff ℝ v (angularCardinal n i) := by
  unfold angularCardinal angularBasis
  fun_prop

theorem angularCardinal_deriv_bound (n v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (i : Fin (n+1)) (s : ℝ), |iteratedDeriv v (angularCardinal n i) s| ≤ C := by
  classical
  have H (i : Fin (n+1)) : ∃ c : ℝ, ∀ s, |iteratedDeriv v (angularCardinal n i) s| ≤ c := by
    let f := angularCardinal n i
    have hf : Function.Periodic f (2*π) := by
      intro s
      simp only [f,angularCardinal,angularBasis,cos_add_two_pi,sin_add_two_pi]
    have hd : Function.Periodic (iteratedDeriv v f) (2*π) := by
      intro s
      have h := congrFun (iteratedDeriv_comp_add_const v f (2*π)) s
      rw [show (fun z => f (z+2*π))=f from funext hf] at h
      exact h.symm
    have habs : Function.Periodic (fun s => |iteratedDeriv v f s|) (2*π) := fun s => congrArg abs (hd s)
    have hc : Continuous (iteratedDeriv v f) := (angularCardinal_smooth (v:=v) n i).continuous_iteratedDeriv' v
    obtain ⟨c,hc⟩ := (habs.compact_of_continuous (by positivity) hc.abs).bddAbove
    exact ⟨c,fun s => hc (Set.mem_range_self s)⟩
  choose c hc using H
  refine ⟨∑ i, |c i|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  exact fun i s => (hc i s).trans ((le_abs_self _).trans (Finset.single_le_sum (s:=Finset.univ)
    (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)))

theorem angular_samples_deriv {n : ℕ} (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (f : ℝ → ℝ),
    (∀ s, f s=∑ i : Fin (n+1), f (angularNode i)*angularCardinal n i s) →
    ∀ s, |iteratedDeriv v f s| ≤ C*∑ i : Fin (n+1), |f (angularNode i)| := by
  obtain ⟨C,hC,H⟩ := angularCardinal_deriv_bound n v
  refine ⟨C,hC,?_⟩
  intro f hf s
  have he (v : ℕ) : iteratedDeriv v f = fun s => ∑ i : Fin (n+1), f (angularNode i)*iteratedDeriv v (angularCardinal n i) s := by
    induction v with
    | zero => simpa only [iteratedDeriv_zero] using funext hf
    | succ v ih =>
      rw [iteratedDeriv_succ,ih]
      funext s
      have h (i : Fin (n+1)) := ((angularCardinal_smooth (v:=v+1) n i).differentiable_iteratedDeriv' v s).hasDerivAt.const_mul (f (angularNode i))
      simpa only [iteratedDeriv_succ] using (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => h i)).deriv
  rw [he,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => by
    rw [abs_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (H i s) (abs_nonneg _)))

end
end RFHeisenberg
