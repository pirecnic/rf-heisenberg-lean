import RFHeisenberg.CurrentSensitivity
import RFHeisenberg.FiniteIncidenceGreen
import RFHeisenberg.LocalFirstResponse
import RFHeisenberg.SharpSpatialConvolution
import RFHeisenberg.ProductHypercontractivity

/-! # Square-field moments of the physical first wedge in (QD.5c) -/

namespace RFHeisenberg
open MeasureTheory Real KilledWalk Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

def greenFieldComponent (μ : ℝ) (g : Field d N) (k : Fin 2) :=
  (angularOperator d N μ)⁻¹ *ᵥ (fun y => g y k)

def wedgeSourceColumn (μ : ℝ) (z : Site d N) (k i : Fin 2) (y : Site d N) :=
  if i=k then (angularOperator d N μ)⁻¹ y z else 0

def physicalWedgeVariation (μ : ℝ) (z : Site d N) (k : Fin 2) (g : Field d N) :=
  wedgeEdgeVariation (greenFieldComponent μ g 0) (greenFieldComponent μ g 1)
    (wedgeSourceColumn μ z k 0) (wedgeSourceColumn μ z k 1)

def oppositeCoord : Fin 2 → Fin 2 := ![1,0]

def gradientColumn (μ : ℝ) (z : Site d N) (e : PinnedEdgeSlot d N) :=
  (pinnedIncidence d N*(angularOperator d N μ)⁻¹) e z

theorem physicalWedgeVariation_abs (μ : ℝ) (z : Site d N) (k : Fin 2) (g : Field d N)
    (e : PinnedEdgeSlot d N) :
    |physicalWedgeVariation μ z k g e| = |gradientColumn μ z e| *
      |pinnedEndpointSum (greenFieldComponent μ g (oppositeCoord k)) e| := by
  have hz : pinnedGradient (fun _ : Site d N => (0:ℝ)) e = 0 := by
    cases h : nextSite e.1 e.2.1 <;> simp [pinnedGradient,h]
  have hcol : pinnedGradient (fun y => (angularOperator d N μ)⁻¹ y z) e =
      gradientColumn μ z e := by rw [← pinnedIncidence_mulVec]; rfl
  have hi (i j : Fin 2) : wedgeSourceColumn μ z j i =
      (if i=j then (fun y => (angularOperator d N μ)⁻¹ y z) else (fun _ => 0)) := by
    funext y
    by_cases h : i=j <;> simp [h,wedgeSourceColumn]
  fin_cases k <;> simp [physicalWedgeVariation,wedgeEdgeVariation,hi,oppositeCoord,hcol,hz,abs_mul]

theorem component_cont (μ : ℝ) (y : Site d N) (k : Fin 2) :
    Continuous (fun g : Field d N => greenFieldComponent μ g k y) := by
  simp only [greenFieldComponent,Matrix.mulVec,dotProduct]
  fun_prop

theorem endpoint_cont (μ : ℝ) (e : PinnedEdgeSlot d N) (k : Fin 2) :
    Continuous (fun g : Field d N => pinnedEndpointSum (greenFieldComponent μ g k) e) := by
  unfold pinnedEndpointSum
  split <;> cases h : nextSite e.1 e.2.1 <;>
    first | exact (component_cont ..).add (component_cont ..) | exact (component_cont ..).add continuous_const

def componentBudget := 2*(4*exp 10.4)

theorem component_moment (hd : 5 ≤ d) (μ : ℝ) (y : Site d N) (k : Fin 2) :
    (∫ g : Field d N, (greenFieldComponent μ g k y)^2 ∂squareFieldLaw (Site d N) 1) ≤ componentBudget := by
  let ν := squareFieldLaw (Site d N) 1
  have hI : Integrable (fun g : Field d N => (firstAngularAmplitude μ y g)^2) ν := by
    apply integrable_continuous_square (by norm_num)
    unfold firstAngularAmplitude physicalResponseCoordinate
    fun_prop
  have hpt (g : Field d N) : (greenFieldComponent μ g k y)^2 ≤ (firstAngularAmplitude μ y g)^2 := by
    rw [firstAngularAmplitude,Real.sq_sqrt (by positivity)]
    change (physicalResponseCoordinate μ y k g)^2 ≤ _
    fin_cases k
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hh := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hI
    (Filter.Eventually.of_forall hpt)
  refine hh.trans ?_
  simpa [componentBudget] using physical_first_amplitude_moment hd μ y 2

private theorem endpoint_moment (hd : 5 ≤ d) (μ : ℝ) (e : PinnedEdgeSlot d N) (k : Fin 2) :
    (∫ g : Field d N, (pinnedEndpointSum (greenFieldComponent μ g k) e)^2
      ∂squareFieldLaw (Site d N) 1) ≤ 4*componentBudget := by
  have hC : 0 ≤ componentBudget := by dsimp [componentBudget]; positivity
  let ν := squareFieldLaw (Site d N) 1
  let X (y : Site d N) (g : Field d N) := greenFieldComponent μ g k y
  have hI (y) : Integrable (fun g => (X y g)^2) ν :=
    integrable_continuous_square (by norm_num) ((component_cont ..).pow 2)
  have htwo (a b : Site d N) : (∫ g, (X a g+X b g)^2 ∂ν) ≤ 4*componentBudget := by
    have hpt (g) : (X a g+X b g)^2 ≤ 2*((X a g)^2+(X b g)^2) := by nlinarith only [sq_nonneg (X a g-X b g)]
    calc _ ≤ ∫ g, 2*((X a g)^2+(X b g)^2) ∂ν :=
           integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
             (((hI a).add (hI b)).const_mul _) (Filter.Eventually.of_forall hpt)
         _ ≤ _ := by
           rw [integral_const_mul,integral_add (hI a) (hI b)]
           have ha := component_moment hd μ a k
           have hb := component_moment hd μ b k
           change (∫ g, (X a g)^2 ∂ν) ≤ _ at ha
           change (∫ g, (X b g)^2 ∂ν) ≤ _ at hb
           linarith
  have hone := (component_moment hd μ e.1 k).trans (by linarith : componentBudget ≤ 4*componentBudget)
  unfold pinnedEndpointSum
  cases he : e.2.2 <;> cases hz : nextSite e.1 e.2.1 <;>
    simp only [he,hz,Bool.false_eq_true,if_false,if_true,Option.elim,add_zero] <;> first | exact hone | exact htwo .. 

theorem physicalWedgeVariation_second_moment (hd : 5 ≤ d) (μ : ℝ) (z : Site d N) (k : Fin 2)
    (e : PinnedEdgeSlot d N) :
    (∫ g, |physicalWedgeVariation μ z k g e|^2 ∂squareFieldLaw (Site d N) 1) ≤
      (8*(4*exp 10.4)) * |gradientColumn μ z e|^2 := by
  simp_rw [physicalWedgeVariation_abs,mul_pow,sq_abs,integral_const_mul]
  rw [mul_comm (8*_)]
  have hm := endpoint_moment hd μ e (oppositeCoord k)
  have hh : 4*componentBudget = 8*(4*exp 10.4) := by dsimp [componentBudget]; ring
  rw [hh] at hm
  exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)

/-- The source-field derivative at one genuine pinned edge has the full
one-difference spatial decay required by (QD.5c). -/
theorem physicalWedgeVariation_M7 (d : ℕ) (hd : 5 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {μ : ℝ}, 0 < μ → μ ≤ 1 → 1 ≤ μ*N →
      ∀ (z : Site d N) (k : Fin 2) (e : PinnedEdgeSlot d N),
      let off := gridSite z-gridSite e.1
      (∫ g, |physicalWedgeVariation μ z k g e|^2 ∂squareFieldLaw (Site d N) 1) ≤
        C*(spatialKernel 1 off*exp (-μ*gridRadius off/64))^2 := by
  obtain ⟨b,hb,h⟩ := pinnedIncidence_green_M7 d (by omega)
  let D := 8*(4*exp 10.4)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D*b^2,by positivity,?_⟩
  intro N μ hμ h₁ hN z k e
  let off := gridSite z-gridSite e.1
  have hm := (h hμ h₁ hN).1 e z
  change |gradientColumn μ z e| ≤ b*(1+‖fun i => (off i:ℝ)‖)^(1-(d:ℝ))*exp (-μ*‖fun i => (off i:ℝ)‖/64) at hm
  rw [← gridRadius_eq_norm (by omega)] at hm
  have hhK : (1+(gridRadius off:ℝ))^(1-(d:ℝ)) = spatialKernel 1 off := by simp [spatialKernel]
  rw [hhK] at hm
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hm 2) hD.le
  exact (physicalWedgeVariation_second_moment hd μ z k e).trans (hh.trans_eq (by ring))

def relativeFaceGreen (d N : ℕ) (μ : ℝ) :=
  relativeCurlMatrix d N * (edgeMassOperator d N μ)⁻¹

def faceFieldDerivative (μ : ℝ) (z : Site d N) (k : Fin 2) (F : RelativeFace d N) (g : Field d N) :=
  deriv (fun s => currentFacePotential (perturbField g z k s) μ F) 0

theorem faceFieldDerivative_sum {μ : ℝ} (hμ : 0 < μ) (z : Site d N) (k : Fin 2)
    (F : RelativeFace d N) (g : Field d N) :
    2*faceFieldDerivative μ z k F g =
      ∑ e, relativeFaceGreen d N μ F e * physicalWedgeVariation μ z k g e := by
  have h := physical_face_coordinate_derivative g hμ z k F
  rw [Matrix.mulVec_mulVec] at h
  exact h

private def wedgeBudget := 8*(4*exp 10.4)

theorem faceFieldDerivative_second_moment (hd : 5 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    (z : Site d N) (k : Fin 2) (F : RelativeFace d N) :
    let B := ∑ e, |relativeFaceGreen d N μ F e| * |gradientColumn μ z e|
    (∫ g, (2*faceFieldDerivative μ z k F g)^2 ∂squareFieldLaw (Site d N) 1) ≤
      (8*(4*exp 10.4))*B^2 := by
  let A := relativeFaceGreen d N μ F
  let a := gradientColumn μ z
  let u (e : PinnedEdgeSlot d N) (g : Field d N) := |A e| * |physicalWedgeVariation μ z k g e|
  let D := sqrt wedgeBudget
  let b (e : PinnedEdgeSlot d N) := D*(|A e| * |a e|)
  let ν := squareFieldLaw (Site d N) 1
  have hp : 0 ≤ wedgeBudget := by dsimp [wedgeBudget]; positivity
  have hD : 0 ≤ D := sqrt_nonneg _
  have hDsq : D^2 = wedgeBudget := sq_sqrt hp
  have hc (e) : Continuous (u e) := by
    unfold u
    simp_rw [physicalWedgeVariation_abs]
    exact continuous_const.mul (continuous_const.mul ((endpoint_cont μ e (oppositeCoord k)).abs))
  have hi (e) : Integrable (fun g => (u e g)^2) ν := integrable_continuous_square (by norm_num) ((hc e).pow 2)
  have hn (e g) : 0 ≤ u e g := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have H (e) : (∫ g, (u e g)^2 ∂ν) ≤ (b e)^2 := by
    simp only [u,b,mul_pow,hDsq,integral_const_mul]
    have h := mul_le_mul_of_nonneg_left (physicalWedgeVariation_second_moment hd μ z k e) (sq_nonneg |A e|)
    exact h.trans_eq (by dsimp [wedgeBudget,a]; ring)
  have hm := moment_sum_le ν 2 (by norm_num) u b (fun e => mul_nonneg hD (mul_nonneg (abs_nonneg _) (abs_nonneg _))) hn hi H
  have hupper (g) : (2*faceFieldDerivative μ z k F g)^2 ≤ (∑ e, u e g)^2 := by
    rw [faceFieldDerivative_sum hμ z k F g,← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    simpa only [u,A,abs_mul] using Finset.abs_sum_le_sum_abs (fun e => A e*physicalWedgeVariation μ z k g e) Finset.univ
  have hi' : Integrable (fun g => (∑ e, u e g)^2) ν :=
    integrable_continuous_square (by norm_num) ((continuous_finset_sum _ (fun e _ => hc e)).pow 2)
  dsimp only
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi'
    (Filter.Eventually.of_forall hupper)).trans
  apply hm.trans_eq
  simp only [b,← Finset.mul_sum,mul_pow,hDsq]
  rfl

/-- Translation-invariant convolution majorizes the actual sum over pinned
sites. All endpoint differences are measured at their physical base points. -/
theorem finite_edge_spatial_convolution (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} (x z : Site d N) (s : ℝ) (_ : 0 ≤ s),
      (∑ e : PinnedEdgeSlot d N,
        (spatialKernel 1 (gridSite e.1-gridSite x)*exp (-s*responseRadius x e.1))*
        (spatialKernel 1 (gridSite z-gridSite e.1)*exp (-s*responseRadius e.1 z))) ≤
        C*(spatialKernel 2 (gridSite z-gridSite x)*exp (-s*responseRadius x z)) := by
  obtain ⟨b,hb,h⟩ := spatialKernel_one_convolution d hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0<d)
  refine ⟨(2*d)*b,by positivity,?_⟩
  intro N x z s hs
  let R := gridSite z-gridSite x
  let off (y : Site d N) := gridSite y-gridSite x
  let f (y : Grid d) := spatialKernel 1 y*spatialKernel 1 (R-y)
  have inj : Function.Injective off := by
    intro a b h
    have hh : gridSite a = gridSite b := sub_left_inj.mp h
    funext i
    apply Fin.ext
    have hi := congrFun hh i
    change ((a i).val:ℤ)=((b i).val:ℤ) at hi
    exact_mod_cast hi
  have hpos (t : Grid d) : 0 ≤ spatialKernel 1 t := rpow_nonneg (by positivity) _
  have hsc := h R
  have hsum := Summable.tsum_le_tsum_of_inj (f:=fun y => f (off y)) (g:=f) off inj
    (fun y _ => mul_nonneg (hpos _) (hpos _)) (fun _ => le_rfl) (hasSum_fintype _).summable hsc.1
  rw [tsum_fintype] at hsum
  have hp (e : PinnedEdgeSlot d N) :
      (spatialKernel 1 (gridSite e.1-gridSite x)*exp (-s*responseRadius x e.1))*
      (spatialKernel 1 (gridSite z-gridSite e.1)*exp (-s*responseRadius e.1 z)) ≤
      f (off e.1)*exp (-s*responseRadius x z) := by
    have hi : responseRadius x z ≤ responseRadius x e.1 + responseRadius e.1 z := by
      unfold responseRadius gridRadius
      apply Finset.sup_le
      intro i _
      have he : (gridSite z-gridSite x) i =
          (gridSite e.1-gridSite x) i + (gridSite z-gridSite e.1) i := by simp
      rw [he]
      exact (Int.natAbs_add_le ..).trans (Nat.add_le_add
        (Finset.le_sup (s:=Finset.univ) (f:=fun j => ((gridSite e.1-gridSite x) j).natAbs) (Finset.mem_univ i))
        (Finset.le_sup (s:=Finset.univ) (f:=fun j => ((gridSite z-gridSite e.1) j).natAbs) (Finset.mem_univ i)))
    have hreal : (responseRadius x z:ℝ) ≤ (responseRadius x e.1:ℝ)+(responseRadius e.1 z:ℝ) := by exact_mod_cast hi
    have hex : exp (-s*responseRadius x e.1)*exp (-s*responseRadius e.1 z) ≤ exp (-s*responseRadius x z) := by
      rw [← exp_add,exp_le_exp]; nlinarith only [mul_le_mul_of_nonneg_left hreal hs]
    have hR : R-off e.1 = gridSite z-gridSite e.1 := by dsimp [R,off]; abel
    dsimp only [f]
    rw [hR]
    change _ ≤ (spatialKernel 1 (gridSite e.1-gridSite x)*_)*_
    calc _ = (spatialKernel 1 (gridSite e.1-gridSite x)*spatialKernel 1 (gridSite z-gridSite e.1))*
          (exp (-s*responseRadius x e.1)*exp (-s*responseRadius e.1 z)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hex (mul_nonneg (hpos _) (hpos _))
  apply (Finset.sum_le_sum fun e _ => hp e).trans
  have he : (∑ e : PinnedEdgeSlot d N, f (off e.1)*exp (-s*responseRadius x z)) =
      (2*(d:ℝ))*(∑ y, f (off y))*exp (-s*responseRadius x z) := by
    rw [← Finset.sum_mul]
    simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Nat.cast_mul,Fintype.card_bool,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum]
    ring
  rw [he]
  have he' : (∑ y, f (off y)) ≤ b*spatialKernel 2 (gridSite z-gridSite x) := hsum.trans hsc.2
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 2*(d:ℝ))) (exp_pos (-s*responseRadius x z)).le
  exact ht.trans_eq (by ring)

end
end RFHeisenberg
