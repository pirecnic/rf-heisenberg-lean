import RFHeisenberg.SecondResponse
import RFHeisenberg.LocalFirstResponse

/-! # Exact conditional expectation and spatial tail of the quadratic Green response -/

namespace RFHeisenberg
open MeasureTheory ProbabilityTheory Real KilledWalk
noncomputable section
variable {d N : ℕ}

theorem pairTerm_mean_zero (s : ℝ) (y z : Site d N) :
    (∫ g, pairTerm s y z g ∂squareFieldLaw (Site d N) 1) = 0 := by
  classical
  by_cases h : y=z
  · subst z
    let e := fun _ : Site d N => Equiv.swap (0:Fin 2) 1
    let f := fun (_ : Site d N) (i : Fin 2) => decide (i=1)
    let T := fun (g : Field d N) x => signedAxisMap (e x) (f x) (g x)
    have hmap := integral_comp_fieldMap (t:=1) (by norm_num) e f (pairTerm s y y) (pairTerm_continuous ..).measurable
    have h0 (g : Field d N) : T g y 0 = g y 1 := by rfl
    have h1 (g : Field d N) : T g y 1 = -(g y 0) := by rfl
    have hf (g : Field d N) : pairTerm s y y (T g) = -pairTerm s y y g := by
      simp only [pairTerm,longitudinal,transverse,h0,h1]; ring
    change (∫ g, pairTerm s y y (T g) ∂_) = _ at hmap
    simp_rw [hf,integral_neg] at hmap
    linarith
  · let f := fun (x : Site d N) (_ : Fin 2) => decide (x=y)
    let T := fun (g : Field d N) x => signedAxisMap (Equiv.refl _) (f x) (g x)
    have hmap := integral_comp_fieldMap (t:=1) (by norm_num) (fun _ => Equiv.refl _) f (pairTerm s y z) (pairTerm_continuous ..).measurable
    have hy (g : Field d N) (i : Fin 2) : T g y i = -(g y i) := by simp [T,signedAxisMap,f]; rfl
    have hz (g : Field d N) (i : Fin 2) : T g z i = g z i := by simp [T,signedAxisMap,f,Ne.symm h]; rfl
    have hf (g : Field d N) : pairTerm s y z (T g) = -pairTerm s y z g := by
      simp only [pairTerm,longitudinal,transverse,hy,hz]; ring
    change (∫ g, pairTerm s y z (T g) ∂_) = _ at hmap
    simp_rw [hf,integral_neg] at hmap
    linarith

private theorem projection_means (s : ℝ) (x : Site d N) :
    let ν := squareFieldLaw (Site d N) 1
    (∫ g, longitudinal g s x ∂ν)=0 ∧ (∫ g, transverse g s x ∂ν)=0 := by
  let ν := squareFieldLaw (Site d N) 1
  have hi (i : Fin 2) : Integrable (fun g : Field d N => g x i) ν := by
    apply integrable_continuous_square (by norm_num); fun_prop
  have h0 (i : Fin 2) : (∫ g : Field d N, g x i ∂ν)=0 := by
    have H := measurePreserving_fieldCoordinate (Site d N) (by norm_num : (0:ℝ)<1) x i
    have E := integral_map (f:=fun a : ℝ => a) H.aemeasurable measurable_id.aestronglyMeasurable
    rw [H.map_eq] at E
    exact E.symm.trans (integral_id_fieldCoordinateLaw (by norm_num))
  change (∫ g, g x 0*cos s + g x 1*sin s ∂ν)=0 ∧ (∫ g, -(g x 0)*sin s + g x 1*cos s ∂ν)=0
  constructor
  · rw [integral_add ((hi 0).mul_const _) ((hi 1).mul_const _)]
    simp only [integral_mul_const,h0,zero_mul,add_zero]
  · have hneg : Integrable (fun g : Field d N => -(g x 0)*sin s) ν := (hi 0).neg.mul_const _
    rw [integral_add hneg ((hi 1).mul_const _)]
    simp only [integral_mul_const,integral_neg,h0,neg_zero,zero_mul,add_zero]

theorem conditioned_pairTerm (g : Field d N) (x y z : Site d N) (r : ℕ) (s : ℝ) :
    (∫ h, pairTerm s y z (readBallField x r g h) ∂squareFieldLaw (Site d N) 1) =
      if responseRadius x y ≤ r ∧ responseRadius x z ≤ r then pairTerm s y z g else 0 := by
  letI := isProbabilityMeasure_squareFieldLaw (Site d N) (by norm_num : 0<(1:ℝ))
  have hl (h : Field d N) : longitudinal (readBallField x r g h) s y =
      if responseRadius x y ≤ r then longitudinal g s y else longitudinal h s y := by
    split_ifs with hy <;> simp [longitudinal,readBallField,hy]
  have ht (h : Field d N) : transverse (readBallField x r g h) s z =
      if responseRadius x z ≤ r then transverse g s z else transverse h s z := by
    split_ifs with hz <;> simp [transverse,readBallField,hz]
  simp only [pairTerm,hl,ht]
  by_cases hy : responseRadius x y ≤ r <;> by_cases hz : responseRadius x z ≤ r <;>
    simp [hy,hz,integral_const_mul,integral_mul_const,(projection_means s y).1,
      (projection_means s z).2]
  exact pairTerm_mean_zero s y z

def localSecondResponse (μ : ℝ) (x : Site d N) (r : ℕ) (g : Field d N) (s : ℝ) :=
  ∫ h, (pinnedAngularJet (readBallField x r g h) μ s).second x ∂squareFieldLaw (Site d N) 1

def omittedSecondWeight (μ : ℝ) (x : Site d N) (r : ℕ) (u : Site d N × Site d N) :=
  if responseRadius x u.1 ≤ r ∧ responseRadius x u.2 ≤ r then 0
  else massiveColumn d N (μ^2) x u.1*massiveColumn d N (μ^2) u.1 u.2

theorem secondResponse_residual (μ s : ℝ) (x : Site d N) (r : ℕ) (g : Field d N) :
    (pinnedAngularJet g μ s).second x - localSecondResponse μ x r g s =
      -(∑ u, omittedSecondWeight μ x r u * pairTerm s u.1 u.2 g) := by
  let G := massiveColumn d N (μ^2)
  have hcont : Continuous (readBallField x r g) := by
    apply continuous_pi
    intro y
    by_cases hy : responseRadius x y ≤ r <;> simp [readBallField,hy,continuous_apply,continuous_const]
  have hint (u : Site d N × Site d N) : Integrable (fun h =>
      G x u.1*G u.1 u.2 * pairTerm s u.1 u.2 (readBallField x r g h)) (squareFieldLaw (Site d N) 1) :=
    integrable_continuous_square (by norm_num) (continuous_const.mul ((pairTerm_continuous ..).comp hcont))
  unfold localSecondResponse
  simp_rw [physical_second_kernel_expansion]
  rw [integral_neg,integral_finset_sum _ (fun u _ => hint u)]
  simp_rw [integral_const_mul,conditioned_pairTerm]
  rw [show ∀ a b : ℝ, -a - -b = -(a-b) by intros; ring,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : responseRadius x u.1 ≤ r ∧ responseRadius x u.2 ≤ r <;> simp [omittedSecondWeight,h,G]

theorem responseRadius_triangle (x y z : Site d N) :
    responseRadius x z ≤ responseRadius x y + responseRadius y z := by
  change Finset.univ.sup (fun i => (gridSite z i-gridSite x i).natAbs) ≤ _
  apply Finset.sup_le
  intro i _
  have hx : (gridSite y i-gridSite x i).natAbs ≤ responseRadius x y :=
    Finset.le_sup (s:=Finset.univ) (f:=fun j => (gridSite y j-gridSite x j).natAbs) (Finset.mem_univ i)
  have hy : (gridSite z i-gridSite y i).natAbs ≤ responseRadius y z :=
    Finset.le_sup (s:=Finset.univ) (f:=fun j => (gridSite z j-gridSite y j).natAbs) (Finset.mem_univ i)
  change (gridSite z i-gridSite x i).natAbs ≤ _
  rw [show gridSite z i-gridSite x i = (gridSite y i-gridSite x i)+(gridSite z i-gridSite y i) by ring]
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add hx hy)

/-- If one field coordinate is outside the read ball, at least one of the
two Green factors travels more than half its radius. -/
theorem omittedSecondWeight_square (d : ℕ) (hd : 5 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {μ : ℝ}, 0 < μ → μ ≤ 1 → ∀ (x : Site d N) (r : ℕ),
      (∑ u, (exp (μ*(r/2 : ℕ)/8) * omittedSecondWeight μ x r u)^2) ≤ C := by
  obtain ⟨b,hb,htail⟩ := tailGreenWeight_square d hd
  refine ⟨2*5.2*b, by positivity,?_⟩
  intro N μ hp h₁ x r
  let l := r/2
  let G := massiveColumn d N (μ^2)
  let T (y z : Site d N) := tailGreenWeight μ y l z
  have hG (y) : ∑ z, G y z^2 ≤ 5.2 := physical_weights_square hd (sq_nonneg μ) y
  have hT (y) : ∑ z, T y z^2 ≤ b := htail hp h₁ y l
  have how (u : Site d N × Site d N) :
      (exp (μ*(l:ℝ)/8)*omittedSecondWeight μ x r u)^2 ≤
        (T x u.1)^2*(G u.1 u.2)^2 + (G x u.1)^2*(T u.1 u.2)^2 := by
    by_cases hu : responseRadius x u.1 ≤ r ∧ responseRadius x u.2 ≤ r
    · simp only [omittedSecondWeight,if_pos hu,mul_zero,zero_pow (by decide : 2≠0)]
      positivity
    by_cases hy : responseRadius x u.1 ≤ l
    · have hz : ¬responseRadius u.1 u.2 ≤ l := by
        have ht := responseRadius_triangle x u.1 u.2
        dsimp [l] at hy ⊢; omega
      simp only [T,tailGreenWeight,if_neg hz,if_pos hy,omittedSecondWeight,if_neg hu,G]
      ring_nf
      exact le_rfl
    · have he : T x u.1 = exp (μ*l/8)*G x u.1 := if_neg hy
      rw [he]
      simp only [omittedSecondWeight,if_neg hu,G]
      calc _ = (exp (μ*(l:ℝ)/8)*massiveColumn d N (μ^2) x u.1)^2 *
            (massiveColumn d N (μ^2) u.1 u.2)^2 := by ring
           _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun u _ => how u)).trans
  rw [Finset.sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  have ha := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => mul_le_mul_of_nonneg_left (hG y) (sq_nonneg (T x y)))
  have hb' := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => mul_le_mul_of_nonneg_left (hT y) (sq_nonneg (G x y)))
  rw [← Finset.sum_mul] at ha hb'
  calc _ ≤ (∑ y, (T x y)^2)*5.2+(∑ y,(G x y)^2)*b := add_le_add ha hb'
       _ ≤ b*5.2+5.2*b := add_le_add (mul_le_mul_of_nonneg_right (hT x) (by norm_num))
         (mul_le_mul_of_nonneg_right (hG x) hb.le)
       _ = _ := by ring

theorem physical_second_local_L2 (d : ℕ) (hd : 5 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {μ : ℝ}, 0 < μ → μ ≤ 1 → ∀ (x : Site d N) (r : ℕ) (s : ℝ),
      (∫ g, (exp (μ*(r/2 : ℕ)/8)*((pinnedAngularJet g μ s).second x-localSecondResponse μ x r g s))^2
        ∂squareFieldLaw (Site d N) 1) ≤ C := by
  obtain ⟨b,hb,h⟩ := omittedSecondWeight_square d hd
  refine ⟨32*b,by positivity,?_⟩
  intro N μ hμ h₁ x r s
  let B (u : Site d N × Site d N) := exp (μ*(r/2 : ℕ)/8)*omittedSecondWeight μ x r u
  have hB (u) : 0 ≤ B u := by
    dsimp [B,omittedSecondWeight]
    split_ifs <;> first | simp | exact mul_nonneg (exp_pos _).le (mul_nonneg
      (massiveColumn_nonneg (by omega) (sq_nonneg μ) _ _) (massiveColumn_nonneg (by omega) (sq_nonneg μ) _ _))
  simp_rw [secondResponse_residual,mul_neg,neg_sq,Finset.mul_sum,← mul_assoc]
  exact (pairTerm_weighted_square s B hB).trans (mul_le_mul_of_nonneg_left (h hμ h₁ x r) (by norm_num))

end
end RFHeisenberg
