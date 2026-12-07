import RFHeisenberg.KilledWalkDomination
import Mathlib.Analysis.PSeries

/-! # Summability exponents for the spatial kernels of (M.7) and (M.8)

The proof factors an upper bound into one convergent series per coordinate.
The dimension is arbitrary and the exponent need not be integral.
-/

namespace RFHeisenberg
open KilledWalk
noncomputable section

def gridRadius {d : ℕ} (x : Grid d) : ℕ := Finset.univ.sup (fun i => (x i).natAbs)

def spatialKernel {d : ℕ} (j : ℕ) (x : Grid d) : ℝ :=
  (1+(gridRadius x : ℝ))^((j:ℝ)-d)

private theorem product_summable (f : ℤ → ℝ) (hf : Summable f) (hp : ∀ i, 0 ≤ f i) (d : ℕ) :
    Summable (fun x : Grid d => ∏ i, f (x i)) := by
  induction d with
  | zero => exact hasSum_fintype _ |>.summable
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d+1) => ℤ)
    apply e.summable_iff.mp
    have h := hf.mul_of_nonneg ih hp (fun _ => Finset.prod_nonneg (fun _ _ => hp _))
    apply h.congr
    rintro ⟨z,x⟩
    simp [e,Fin.prod_univ_succ,Fin.consEquiv]

theorem gridRadius_summable {d : ℕ} {p : ℝ} (hd : 0 < d) (hp : (d:ℝ) < p) :
    Summable (fun x : Grid d => (1+(gridRadius x : ℝ)) ^ (-p)) := by
  let q := p/d
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hq : 1 < q := (lt_div_iff₀ hdp).mpr (by simpa using hp)
  let f (z : ℤ) : ℝ := (1+|(z:ℝ)|)^(-q)
  have hf : Summable f := by
    have hm := (Real.summable_abs_int_rpow hq).add
      (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable
    apply hm.of_nonneg_of_le (fun z => Real.rpow_nonneg (by positivity) _)
    intro z
    by_cases hz : z=0
    · subst z
      simp [Real.zero_rpow (show -q ≠ 0 by linarith)]
    · have hne : (z:ℝ) ≠ 0 := by exact_mod_cast hz
      simp only [if_neg hz,add_zero]
      exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hne) (by linarith) (by linarith)
  have hf0 (z) : 0 ≤ f z := Real.rpow_nonneg (by positivity) _
  apply (product_summable f hf hf0 d).of_nonneg_of_le
    (fun x => Real.rpow_nonneg (by positivity) _)
  intro x
  let b := 1+(gridRadius x : ℝ)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have he : -p=(-q)*(d:ℝ) := by dsimp [q]; field_simp
  change b^(-p) ≤ _
  rw [he,Real.rpow_mul_natCast hb]
  calc _ = ∏ _ : Fin d, b^(-q) := by simp
       _ ≤ _ := by
         apply Finset.prod_le_prod (fun _ _ => Real.rpow_nonneg hb _)
         intro i _
         apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
         have h : (x i).natAbs ≤ gridRadius x := Finset.le_sup (s := Finset.univ) (f := fun i => (x i).natAbs) (Finset.mem_univ i)
         have hc : |((x i):ℝ)| ≤ (gridRadius x : ℝ) := by
           have hi : ((x i).natAbs:ℤ) ≤ (gridRadius x : ℤ) := by exact_mod_cast h
           rw [Int.natCast_natAbs] at hi
           exact_mod_cast hi
         dsimp [b]
         linarith

theorem spatialKernel_summable_power {d j : ℕ} (hd : 0 < d) {p : ℝ}
    (he : (d:ℝ) < ((d:ℝ)-j)*p) :
    Summable (fun x : Grid d => spatialKernel j x ^ p) := by
  apply (gridRadius_summable hd he).congr
  intro x
  simp only [spatialKernel,← Real.rpow_mul (by positivity : 0 ≤ 1+(gridRadius x : ℝ))]
  congr 1
  ring

theorem spatialKernel_two_square {d : ℕ} (hd : 5 ≤ d) :
    Summable (fun x : Grid d => (spatialKernel 2 x)^2) := by
  have hdim : (5:ℝ) ≤ d := by exact_mod_cast hd
  have h := spatialKernel_summable_power (d := d) (j := 2) (p := 2) (by omega) (by
    push_cast
    linarith only [hdim])
  simpa using h

end
end RFHeisenberg
