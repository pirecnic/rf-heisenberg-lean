import RFHeisenberg.FiniteIncidenceGreen
import RFHeisenberg.RelativeGreen
import RFHeisenberg.CubicalCurlBlock
import RFHeisenberg.RelativeAxisAction

/-! Physical edge slots and the componentwise relative Green operator. -/

namespace RFHeisenberg
open KilledWalk Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

private theorem active_translated_side (x : Site d N) (i j : Direction d)
    (hij : i.1 ≠ j.1) (hj : ActivePinnedSlot (x,j)) {y : Site d N}
    (hy : sideEnd x i = some y) : ActivePinnedSlot (y,j) := by
  rcases hj with h | h
  · exact Or.inl h
  · right
    unfold sideEnd at hy
    split at hy
    next =>
      unfold nextSite at hy
      split at hy
      next =>
        cases hy
        simpa only [Function.update_of_ne hij.symm] using h
      next => contradiction
    next => contradiction

/-- No relative face uses an inactive edge slot, including on the boundary of the box. -/
theorem relativeCurlMatrix_inactive (e : PinnedEdgeSlot d N) (he : ¬ ActivePinnedSlot e)
    (F : RelativeFace d N) : relativeCurlMatrix d N F e = 0 := by
  rcases F with ⟨⟨x,i,j⟩,hij,hi,hj⟩
  have hne {q : PinnedEdgeSlot d N} (hq : ActivePinnedSlot q) : q ≠ e := by
    rintro rfl
    exact he hq
  have hz (i j : Direction d) (hij : i.1 ≠ j.1) (hj : ActivePinnedSlot (x,j)) :
      sideRead (fun q => if q=e then 1 else 0) (sideEnd x i) j = 0 := by
    cases hs : sideEnd x i with
    | none => rfl
    | some y => simp [sideRead, hne (active_translated_side x i j hij hj hs)]
  change (if (x,i)=e then 1 else 0) + _ - _ - (if (x,j)=e then 1 else 0) = 0
  rw [hz i j hij.ne hj, hz j i hij.ne.symm hi, if_neg (hne (q := (x,i)) hi),
    if_neg (hne (q := (x,j)) hj)]
  ring

/-- The massive operator is multiplication by the mass squared on each inactive slot. -/
theorem edgeMassOperator_inactive_column (μ : ℝ) (e : PinnedEdgeSlot d N)
    (he : ¬ ActivePinnedSlot e) :
    edgeMassOperator d N μ *ᵥ Pi.single e 1 = μ^2 • (Pi.single e 1 : PinnedEdgeSlot d N → ℝ) := by
  have hB : (pinnedIncidence d N)ᵀ *ᵥ Pi.single e 1 = 0 := by
    rw [Matrix.mulVec_single_one]
    exact (pinnedIncidence_row_eq e).trans (if_neg he)
  have hD : relativeCurlMatrix d N *ᵥ Pi.single e 1 = 0 := by
    rw [Matrix.mulVec_single_one]
    exact funext (relativeCurlMatrix_inactive e he)
  simp only [edgeMassOperator, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hB, hD,
    Matrix.mulVec_zero, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The Green column of an inactive slot is an isolated inverse-mass diagonal entry. -/
theorem edgeGreen_inactive_column {μ : ℝ} (hμ : 0 < μ) (e : PinnedEdgeSlot d N)
    (he : ¬ ActivePinnedSlot e) :
    (edgeMassOperator d N μ)⁻¹ *ᵥ Pi.single e 1 =
      (μ^2)⁻¹ • (Pi.single e 1 : PinnedEdgeSlot d N → ℝ) := by
  let K := edgeMassOperator d N μ
  have hK : K⁻¹*K = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (edgeMass_posDef hμ).det_pos.ne')
  have hw := congrArg (fun w => K⁻¹ *ᵥ w) (edgeMassOperator_inactive_column μ e he)
  change K⁻¹ *ᵥ (K *ᵥ Pi.single e 1) =
    K⁻¹ *ᵥ (μ^2 • (Pi.single e 1 : PinnedEdgeSlot d N → ℝ)) at hw
  rw [Matrix.mulVec_mulVec,hK,Matrix.one_mulVec,Matrix.mulVec_smul] at hw
  calc K⁻¹ *ᵥ Pi.single e 1 = (μ^2)⁻¹ • (μ^2 • (K⁻¹ *ᵥ Pi.single e 1)) := by
            rw [inv_smul_smul₀ (pow_ne_zero _ hμ.ne')]
       _ = _ := by rw [← hw]

/-- The curl of the relative Green matrix vanishes on every inactive source column. -/
theorem relativeCurl_green_inactive_column {μ : ℝ} (hμ : 0 < μ) (e : PinnedEdgeSlot d N)
    (he : ¬ ActivePinnedSlot e) (F : RelativeFace d N) :
    (relativeCurlMatrix d N * (edgeMassOperator d N μ)⁻¹) F e = 0 := by
  have hc := edgeGreen_inactive_column hμ e he
  rw [Matrix.mulVec_single_one] at hc
  change (relativeCurlMatrix d N *ᵥ (edgeMassOperator d N μ)⁻¹.col e) F = 0
  rw [hc,Matrix.mulVec_smul,Matrix.mulVec_single_one]
  simp [relativeCurlMatrix_inactive e he F]

private theorem bondPosition_injective_on_axis (x y : Site d N) (j : Fin d) (a b : Bool)
    (hx : ActivePinnedSlot (x,j,a)) (hy : ActivePinnedSlot (y,j,b)) :
    bondPosition (x,j,a) = bondPosition (y,j,b) ↔ (x,j,a)=(y,j,b) := by
  constructor
  · intro h
    have hsite (hp : gridSite x=gridSite y) : x=y := by
      funext i
      apply Fin.ext
      have := congrFun hp i
      simpa [gridSite] using this
    have hj := congrFun h j
    cases a <;> cases b
    · have hx0 : (x j).val=0 := by simpa [ActivePinnedSlot] using hx
      have hy0 : (y j).val=0 := by simpa [ActivePinnedSlot] using hy
      have hxy : x=y := by
        apply hsite
        funext i
        by_cases e : i=j
        · subst i; simp [gridSite,hx0,hy0]
        · simpa [bondPosition,step,e] using congrFun h i
      rw [hxy]
    · simp [ActivePinnedSlot] at hx
      simp [bondPosition,step,gridSite,hx] at hj
    · simp [ActivePinnedSlot] at hy
      simp [bondPosition,step,gridSite,hy] at hj
    · have hxy := hsite (by simpa [bondPosition] using h)
      rw [hxy]
  · rintro he
    exact congrArg bondPosition he

private theorem edgeMassOperator_symm (μ : ℝ) : (edgeMassOperator d N μ)ᵀ=edgeMassOperator d N μ := by
  simp [edgeMassOperator,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_smul]

private theorem kernel_column_equation (hd : 2 < d) {μ : ℝ} (hμ : 0<μ) (h₁ : μ≤1)
    (s : PinnedEdgeSlot d N) (hs : ActivePinnedSlot s) :
    let f := mixedImageGreen N s.2.1 (μ^2) (bondPosition s)
    edgeMassOperator d N μ *ᵥ componentLift s.2.1 f =
      bondOrientation s.2 • (Pi.single s 1 : PinnedEdgeSlot d N → ℝ) := by
  rcases s with ⟨z,j,a⟩
  let f := mixedImageGreen N j (μ^2) (bondPosition (z,j,a))
  change edgeMassOperator d N μ *ᵥ componentLift j f =
    bondOrientation (j,a) • (Pi.single (z,j,a) 1 : PinnedEdgeSlot d N → ℝ)
  funext e
  rcases e with ⟨y,i,b⟩
  by_cases he : ActivePinnedSlot (y,i,b)
  · by_cases hij : i=j
    · subst i
      let p := bondPosition (y,j,b)
      let T (k : Fin d) := 2*f p - f (step p (k,true)) - f (step p (k,false))
      have hlow (v : Grid d) (hv : v j = -1) : f (step v (j,false)) = f v :=
        mixedImageGreen_normal_lower j _ _ v hv
      have hupp (v : Grid d) (hv : v j = (N:ℤ)-1) : f (step v (j,true)) = f v :=
        mixedImageGreen_normal_upper j _ _ v hv
      have hnorm := normalBondGram j f hlow hupp y b he
      have htrans (k : Fin d) (hk : j≠k) := transverseBondGram j k hk.symm f (fun w hw =>
        mixedImageGreen_transverse_pin j k hk.symm _ _ w hw) y b he
      rw [edgeMassOperator_active_mulVec _ _ _ _ he,hnorm]
      change bondOrientation (j,b)*T j + (∑ k : Fin d, if j≠k then _ else 0) +
        μ^2*componentLift j f (y,j,b) = _
      have hsum : (∑ k : Fin d, if j≠k then ∑ c : Bool,
          (((directionalIncidence (k,c))ᵀ * directionalIncidence (k,c)) *ᵥ
            (fun w => componentLift j f (w,j,b))) y else 0) =
          ∑ k : Fin d, if j≠k then bondOrientation (j,b)*T k else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : j≠k
        · exact (if_pos hk).trans ((htrans k hk).trans (if_pos hk).symm)
        · rw [if_neg hk,if_neg hk]
      rw [hsum]
      have hall : bondOrientation (j,b)*T j +
          (∑ k, if j≠k then bondOrientation (j,b)*T k else 0) =
          bondOrientation (j,b)*∑ k, T k := by
        have hj : bondOrientation (j,b)*T j = ∑ k : Fin d, if j=k then bondOrientation (j,b)*T k else 0 := by simp
        rw [Finset.mul_sum,hj,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : j=k <;> simp [hk]
      rw [hall]
      have hrec := mixedImageGreen_equation hd hμ h₁ j (bondPosition (z,j,a)) p (bondPosition_mem hs) (bondPosition_mem he)
      change (2*(d:ℝ)+μ^2)*f p - ∑ t : Direction d, f (step p t) = _ at hrec
      rw [Fintype.sum_prod_type] at hrec
      simp only [Fintype.sum_bool] at hrec
      have hT : ∑ k, T k = (d:ℝ)*(2*f p) - ∑ k : Fin d, (f (step p (k,true))+f (step p (k,false))) := by
        simp only [T,sub_sub,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [hT]
      have hmass : componentLift j f (y,j,b)=bondOrientation (j,b)*f p := by simp [componentLift,he,p]
      rw [hmass]
      have hdgr : bondPosition (z,j,a)=p ↔ (z,j,a)=(y,j,b) := bondPosition_injective_on_axis z y j a b hs he
      by_cases hzy : (z,j,a)=(y,j,b)
      · have hab : a=b := congrArg (fun q : PinnedEdgeSlot d N => q.2.2) hzy
        rw [if_pos (hdgr.2 hzy)] at hrec
        simp [← hzy,Pi.single_eq_same,hab]
        linear_combination (norm := ring_nf) bondOrientation (j,b)*hrec
      · rw [if_neg (mt hdgr.mp hzy)] at hrec
        simp [Ne.symm hzy]
        linear_combination (norm := ring_nf) bondOrientation (j,b)*hrec
    · have hne : (y,i,b)≠(z,j,a) := fun h => hij (congrArg (fun q : PinnedEdgeSlot d N => q.2.1) h)
      change (∑ q, edgeMassOperator d N μ (y,i,b) q * componentLift j f q) = _
      rw [Finset.sum_eq_zero]
      · simp [hne]
      · intro q _
        by_cases hq : q.2.1=j
        · rw [edgeMassOperator_cross_axis μ y q.1 (i,b) q.2 (by simpa [hq] using hij),zero_mul]
        · simp [componentLift,hq]
  · have hne : (y,i,b)≠(z,j,a) := fun h => he (h ▸ hs)
    have hcol := edgeMassOperator_inactive_column μ (y,i,b) he
    rw [Matrix.mulVec_single_one] at hcol
    have hr : edgeMassOperator d N μ (y,i,b) = (edgeMassOperator d N μ).col (y,i,b) := by
      funext q
      exact congrFun (congrFun (edgeMassOperator_symm μ) q) (y,i,b)
    change edgeMassOperator d N μ (y,i,b) ⬝ᵥ componentLift j f = _
    rw [hr,hcol,smul_dotProduct,single_one_dotProduct]
    simp [componentLift,he,hne]

/-- Physical relative Green column on an active source, with its boundary orientation. -/
theorem edgeGreen_eq_mixedImage (hd : 2 < d) {μ : ℝ} (hμ : 0<μ) (h₁ : μ≤1)
    (s : PinnedEdgeSlot d N) (hs : ActivePinnedSlot s) (e : PinnedEdgeSlot d N) :
    (edgeMassOperator d N μ)⁻¹ e s = bondOrientation s.2 *
      componentLift s.2.1 (mixedImageGreen N s.2.1 (μ^2) (bondPosition s)) e := by
  let K := edgeMassOperator d N μ
  let U : PinnedEdgeSlot d N → ℝ := componentLift s.2.1 (mixedImageGreen N s.2.1 (μ^2) (bondPosition s))
  have hK : K⁻¹*K=1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (edgeMass_posDef hμ).det_pos.ne')
  have h := congrArg (fun w => K⁻¹ *ᵥ w) (kernel_column_equation hd hμ h₁ s hs)
  change K⁻¹ *ᵥ (K *ᵥ U) = K⁻¹ *ᵥ (bondOrientation s.2 • (Pi.single s 1 : PinnedEdgeSlot d N → ℝ)) at h
  rw [Matrix.mulVec_mulVec,hK,Matrix.one_mulVec,Matrix.mulVec_smul,Matrix.mulVec_single_one] at h
  have hc := congrFun h e
  change U e = bondOrientation s.2 * K⁻¹ e s at hc
  change K⁻¹ e s = bondOrientation s.2 * U e
  cases hb : s.2.2 <;> simp [bondOrientation,hb] at hc ⊢ <;> linarith

end
end RFHeisenberg
