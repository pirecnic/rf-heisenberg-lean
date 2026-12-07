import RFHeisenberg.CoordinateHypercontractivity
import RFHeisenberg.ProductVariance
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Dimension-free moment comparison in the uniform-product Legendre basis -/

namespace RFHeisenberg
open MeasureTheory ProbabilityTheory Polynomial Set ProductVariance
noncomputable section

private local instance unitCoordinateProbability : IsProbabilityMeasure (fieldCoordinateLaw 1) :=
  isProbabilityMeasure_fieldCoordinateLaw (by norm_num)

theorem continuous_cube_integrable {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (productLaw (fieldCoordinateLaw 1) n) := by
  let K := Icc (fun _ : Fin n => (-1:ℝ)) (fun _ => 1)
  let μ := fieldCoordinateLaw 1
  have hi : ∀ᵐ x ∂μ, x ∈ Icc (-1:ℝ) 1 := ae_cond_mem measurableSet_Icc
  have hK : ∀ᵐ x ∂productLaw μ n, ∀ i, x i ∈ Icc (-1:ℝ) 1 :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hi
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := fun _ : Fin n => (-1:ℝ)) (b := fun _ => 1)).image hf.norm).bddAbove
  apply Integrable.of_bound hf.aestronglyMeasurable C
  filter_upwards [hK] with x hx
  exact hC (Set.mem_image_of_mem _ (show x ∈ K from ⟨fun i => (hx i).1,fun i => (hx i).2⟩))

/-- One orthogonal mode has squared norm 1/(2i+1). -/
def legendreMass (i : Fin 5) : ℝ := 1/(2*(i.val:ℝ)+1)

def dampMode (v : ℕ) (i : Fin 5) : ℝ := if i=0 then 1 else coordinateDamping v

private theorem coordinate_damped_sum (v : ℕ) (b : Fin 5 → ℝ) :
    (∫ x, (legendreSum (fun i => dampMode v i * b i) x)^(2*v+2) ∂fieldCoordinateLaw 1) ≤
      (∑ i, legendreMass i*(b i)^2)^(v+1) := by
  let B (i : Fin 5) := if i=0 then 0 else b i
  have hmean (i : Fin 5) : (∫ x : ℝ, (legendreQuartic i).eval x ∂fieldCoordinateLaw 1) =
      if i=0 then (1:ℝ) else 0 := by
    have h := legendreQuartic_orthogonal i 0
    have hz : legendreQuartic 0 = 1 := rfl
    simp only [hz,eval_one,mul_one] at h
    split_ifs at h ⊢ with he
    · simpa [he] using h
    · exact h
  have hc : (∫ x, legendreSum B x ∂fieldCoordinateLaw 1) = 0 := by
    unfold legendreSum
    rw [integral_finset_sum _ (fun i _ => integrable_continuous_unit_coordinate
      (continuous_const.mul (legendreQuartic i).continuous))]
    simp_rw [integral_const_mul,hmean]
    simp [B,mul_ite]
  have hsplit (x : ℝ) : legendreSum (fun i => dampMode v i * b i) x =
      b 0 + coordinateDamping v * legendreSum B x := by
    simp [legendreSum,dampMode,B,Fin.sum_univ_succ,legendreQuartic]
    ring
  have hnorm : (b 0)^2 + (∫ x, (legendreSum B x)^2 ∂fieldCoordinateLaw 1) =
      ∑ i, legendreMass i*(b i)^2 := by
    rw [legendreSum_second_moment]
    simp [legendreMass,B,Fin.sum_univ_succ,div_eq_mul_inv,mul_comm]
  simp_rw [hsplit]
  rw [← hnorm]
  exact damped_coordinate_moment v (b 0) B hc

/-- Finite Minkowski in moment form. A vanishing component budget implies
that the corresponding random variable vanishes almost everywhere. -/
theorem moment_sum_le {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) (q : ℕ) (hq : 0 < q) (F : ι → α → ℝ) (b : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hF : ∀ i x, 0 ≤ F i x)
    (hint : ∀ i, Integrable (fun x => (F i x)^q) μ)
    (hm : ∀ i, (∫ x, (F i x)^q ∂μ) ≤ (b i)^q) :
    (∫ x, (∑ i, F i x)^q ∂μ) ≤ (∑ i, b i)^q := by
  classical
  let S := ∑ i, b i
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => hb i)
  have hz (i) (h : b i=0) : ∀ᵐ x ∂μ, F i x=0 := by
    have he := le_antisymm ((hm i).trans (by simp [h, hq.ne'])) (integral_nonneg (fun x => pow_nonneg (hF i x) q))
    have ha := (integral_eq_zero_iff_of_nonneg (fun x => pow_nonneg (hF i x) q) (hint i)).mp he
    filter_upwards [ha] with x hx
    exact pow_eq_zero (by simpa using hx : (F i x)^q = 0)
  have hall : ∀ᵐ x ∂μ, ∀ i, b i=0 → F i x=0 := by
    apply ae_all_iff.mpr
    intro i
    by_cases h : b i=0
    · exact (hz i h).mono (fun x hx _ => hx)
    · exact Filter.Eventually.of_forall (fun _ hi => (h hi).elim)
  by_cases hzero : S=0
  · have hb0 (i) : b i=0 := by
      have hi := Finset.single_le_sum (s:=Finset.univ) (fun j _ => hb j) (Finset.mem_univ i)
      exact le_antisymm (hi.trans hzero.le) (hb i)
    have ha := integral_congr_ae (hall.mono (fun x hx => show (∑ i, F i x)^q=0 by simp [fun i => hx i (hb0 i),hq.ne']))
    simpa [ha,hb0,hq.ne']
  have hpos := lt_of_le_of_ne hS (Ne.symm hzero)
  let w (i : ι) := b i/S
  let Z (i : ι) (x : α) := F i x * (S / b i)
  have hw (i) : 0 ≤ w i := div_nonneg (hb i) hS
  have hw1 : ∑ i, w i=1 := by simp [w,← Finset.sum_div,S,hzero,div_self]
  have hrepr : ∀ᵐ x ∂μ, ∑ i, w i * Z i x = ∑ i, F i x := by
    filter_upwards [hall] with x hx
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : b i=0
    · simp [w,Z,hi,hx i hi]
    · dsimp [w,Z]; field_simp
  let c (i : ι) := w i * (S / b i)^q
  have hc (i) : 0 ≤ c i := mul_nonneg (hw i) (pow_nonneg (div_nonneg hS (hb i)) _)
  have hupper : ∀ᵐ x ∂μ, (∑ i, F i x)^q ≤ ∑ i, c i*(F i x)^q := by
    filter_upwards [hrepr] with x hx
    rw [← hx]
    have h := Real.pow_arith_mean_le_arith_mean_pow Finset.univ w (fun i => Z i x)
      (fun i _ => hw i) hw1 (fun i _ => mul_nonneg (hF i x) (div_nonneg hS (hb i))) q
    simpa [Z,c,mul_pow,mul_left_comm,mul_comm,mul_assoc] using h
  have hcap (i) : c i*(b i)^q ≤ w i*S^q := by
    by_cases hi : b i=0
    · simp [w,c,hi]
    · dsimp [c]; rw [mul_assoc,← mul_pow,div_mul_cancel₀ _ hi]
  calc
    _ ≤ ∫ x, ∑ i, c i*(F i x)^q ∂μ := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x => pow_nonneg (Finset.sum_nonneg (fun i _ => hF i x)) q)
      (integrable_finset_sum _ (fun i _ => (hint i).const_mul (c i))) hupper
    _ = ∑ i, c i*(∫ x, (F i x)^q ∂μ) := by
      rw [integral_finset_sum _ (fun i _ => (hint i).const_mul (c i))]
      simp only [integral_const_mul]
    _ ≤ ∑ i, w i*S^q := Finset.sum_le_sum (fun i _ =>
      (mul_le_mul_of_nonneg_left (hm i) (hc i)).trans (hcap i))
    _ = _ := by rw [← Finset.sum_mul,hw1,one_mul]

/-- Product of the five one-coordinate Legendre modes, by separating the
first coordinate. The index table has size 5^n in dimension n. -/
def tensorLegendre : (n : ℕ) → (Fin 5 → ℝ) → ((Fin n → Fin 5) → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, b, _ => b Fin.elim0
  | n+1, r, b, x => legendreSum (fun i =>
      r i * tensorLegendre n r (fun j => b (Fin.cons i j)) (fun j => x j.succ)) (x 0)

def tensorMass : (n : ℕ) → ((Fin n → Fin 5) → ℝ) → ℝ
  | 0, b => (b Fin.elim0)^2
  | n+1, b => ∑ i, legendreMass i * tensorMass n (fun j => b (Fin.cons i j))

theorem tensorMass_nonneg (n : ℕ) (b : (Fin n → Fin 5) → ℝ) : 0 ≤ tensorMass n b := by
  induction n with
  | zero => exact sq_nonneg _
  | succ n ih =>
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (by dsimp [legendreMass]; positivity) (ih _))

theorem tensorLegendre_continuous (n : ℕ) (r : Fin 5 → ℝ) (b : (Fin n → Fin 5) → ℝ) :
    Continuous (tensorLegendre n r b) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun x : Fin (n+1) → ℝ => ∑ i, (r i *
      tensorLegendre n r (fun j => b (Fin.cons i j)) (fun j => x j.succ)) *
      (legendreQuartic i).eval (x 0))
    apply continuous_finset_sum
    intro i _
    exact (continuous_const.mul ((ih _).comp (continuous_pi (fun j => continuous_apply j.succ)))).mul
      ((legendreQuartic i).continuous.comp (continuous_apply 0))

theorem tensorLegendre_cons (n : ℕ) (r : Fin 5 → ℝ) (b : (Fin (n+1) → Fin 5) → ℝ)
    (a : ℝ) (y : Fin n → ℝ) :
    tensorLegendre (n+1) r b (Fin.cons a y) =
      legendreSum (fun i => r i * tensorLegendre n r (fun j => b (Fin.cons i j)) y) a := by
  simp [tensorLegendre,Fin.cons_zero,Fin.cons_succ]

/-- Product probability contraction. The constant on the right equals
one for every number of coordinates. -/
theorem tensor_legendre_damped_moment (v n : ℕ) (b : (Fin n → Fin 5) → ℝ) :
    (∫ x, (tensorLegendre n (dampMode v) b x)^(2*v+2) ∂productLaw (fieldCoordinateLaw 1) n) ≤
      (tensorMass n b)^(v+1) := by
  let μ := fieldCoordinateLaw 1
  induction n with
  | zero =>
    simp [tensorLegendre,tensorMass,← pow_mul,Nat.mul_add]
  | succ n ih =>
    let F (i : Fin 5) := tensorLegendre n (dampMode v) (fun j => b (Fin.cons i j))
    let B (i : Fin 5) := tensorMass n (fun j => b (Fin.cons i j))
    have hF (i) : Continuous (F i) := tensorLegendre_continuous .. 
    have hI (i) := continuous_cube_integrable
      (((continuous_const (y := legendreMass i)).mul ((hF i).pow 2)).pow (v+1))
    have hm (i) : 0 ≤ legendreMass i := by dsimp [legendreMass]; positivity
    have hs (i) : (∫ x, (legendreMass i*(F i x)^2)^(v+1) ∂productLaw μ n) ≤
        (legendreMass i*B i)^(v+1) := by
      simp_rw [mul_pow,integral_const_mul,← pow_mul,Nat.mul_add]
      exact mul_le_mul_of_nonneg_left (ih _) (pow_nonneg (hm i) _)
    have hx := moment_sum_le (productLaw μ n) (v+1) (by omega)
      (fun i x => legendreMass i*(F i x)^2) (fun i => legendreMass i*B i)
      (fun i => mul_nonneg (hm i) (tensorMass_nonneg ..))
      (fun i x => mul_nonneg (hm i) (sq_nonneg _)) hI hs
    rw [cons_integral _ _ (continuous_cube_integrable ((tensorLegendre_continuous ..).pow _))]
    simp_rw [tensorLegendre_cons]
    apply le_trans _ hx
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun x => integral_nonneg (fun a =>
        by rw [show 2*v+2 = 2*(v+1) by omega,pow_mul]; positivity))
    · apply continuous_cube_integrable
      exact (continuous_finset_sum _ (fun i _ => continuous_const.mul ((hF i).pow 2))).pow _
    · exact Filter.Eventually.of_forall (fun x => coordinate_damped_sum v (fun i => F i x))

theorem tensor_legendre_square (n : ℕ) (b : (Fin n → Fin 5) → ℝ) :
    (∫ x, (tensorLegendre n (fun _ => 1) b x)^2 ∂productLaw (fieldCoordinateLaw 1) n) =
      tensorMass n b := by
  induction n with
  | zero => simp [tensorLegendre,tensorMass]
  | succ n ih =>
    rw [cons_integral _ _ (continuous_cube_integrable ((tensorLegendre_continuous ..).pow 2))]
    simp_rw [tensorLegendre_cons,legendreSum_second_moment,one_mul,div_eq_mul_inv]
    rw [integral_finset_sum _ (fun i _ => continuous_cube_integrable
      (((tensorLegendre_continuous n _ _).pow 2).mul continuous_const))]
    simp_rw [integral_mul_const,ih]
    simp [tensorMass,legendreMass,mul_comm]

theorem tensorLegendre_scale (n : ℕ) (r : Fin 5 → ℝ)
    (b : (Fin n → Fin 5) → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    tensorLegendre n r (fun j => c*b j) x = c*tensorLegendre n r b x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tensorLegendre,legendreSum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih (fun j => b (Fin.cons i j))]
    ring

theorem tensorLegendre_damping_eq (n : ℕ) (r : Fin 5 → ℝ)
    (b : (Fin n → Fin 5) → ℝ) (x : Fin n → ℝ) :
    tensorLegendre n r b x =
      tensorLegendre n (fun _ => 1) (fun j => (∏ i, r (j i))*b j) x := by
  induction n with
  | zero => simp [tensorLegendre]
  | succ n ih =>
    simp only [tensorLegendre,legendreSum,one_mul,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih (fun j => b (Fin.cons i j))]
    simp_rw [mul_assoc (r i),tensorLegendre_scale]
    ring

def modeCount {n : ℕ} (j : Fin n → Fin 5) : ℕ := (Finset.univ.filter fun i => j i ≠ 0).card

private theorem damping_product (n v : ℕ) (j : Fin n → Fin 5) :
    (∏ i, dampMode v (j i)) = (coordinateDamping v)^(modeCount j) := by
  classical
  unfold modeCount
  rw [← Finset.prod_const]
  simp only [Finset.prod_filter,dampMode,ite_not]

private theorem tensorMass_le (n : ℕ) (b c : (Fin n → Fin 5) → ℝ) (C : ℝ)
    (h : ∀ j, (b j)^2 ≤ C*(c j)^2) : tensorMass n b ≤ C*tensorMass n c := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [tensorMass,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih _ _ (fun j => h (Fin.cons i j))) (by dsimp [legendreMass]; positivity)

theorem coordinateDamping_pos (v : ℕ) : 0 < coordinateDamping v := by
  dsimp [coordinateDamping,dampingConstant]; positivity

theorem coordinateDamping_le_one (v : ℕ) : coordinateDamping v ≤ 1 := by
  have h : 0 ≤ dampingConstant v := by dsimp [dampingConstant]; positivity
  exact (div_le_one (by dsimp [dampingConstant]; positivity)).mpr (by linarith)

/-- Undamped finite-product polynomial. The loss depends only on its support
order k and the moment order, even when the coefficient table is arbitrarily large. -/
theorem tensor_legendre_moment (n k v : ℕ) (b : (Fin n → Fin 5) → ℝ)
    (hk : ∀ j, b j ≠ 0 → modeCount j ≤ k) :
    let f := tensorLegendre n (fun _ => 1) b
    let ν := productLaw (fieldCoordinateLaw 1) n
    (∫ x, (f x)^(2*v+2) ∂ν) ≤
      ((coordinateDamping v)⁻¹^(2*k) * ∫ x, (f x)^2 ∂ν)^(v+1) := by
  dsimp only
  let ρ := coordinateDamping v
  let B (j : Fin n → Fin 5) := ρ⁻¹^(modeCount j)*b j
  have hp : 0 < ρ := coordinateDamping_pos v
  have h1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hp).mpr (coordinateDamping_le_one v)
  have hcoef (j : Fin n → Fin 5) : (∏ i, dampMode v (j i))*B j = b j := by
    rw [damping_product]
    dsimp only [B]
    rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ hp.ne',one_pow,one_mul]
  have hf (x) := tensorLegendre_damping_eq n (dampMode v) B x
  simp_rw [hcoef] at hf
  have hM : tensorMass n B ≤ ρ⁻¹^(2*k)*tensorMass n b := by
    apply tensorMass_le
    intro j
    by_cases h : b j=0
    · simp [B,h]
    · simp only [B,mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by have := hk j h; omega)) (sq_nonneg _)
  have ht := tensor_legendre_damped_moment v n B
  simp_rw [hf] at ht
  rw [tensor_legendre_square]
  exact ht.trans (pow_le_pow_left₀ (tensorMass_nonneg ..) hM _)

end
end RFHeisenberg
