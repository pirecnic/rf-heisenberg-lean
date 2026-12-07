import RFHeisenberg.RelativeImageComponent
import RFHeisenberg.LocalFirstResponse

/-! Pointwise bounds at the base points of actual pinned edges and relative faces. -/
namespace RFHeisenberg
open Matrix KilledWalk Real
open scoped Matrix BigOperators
noncomputable section
variable {d N : ℕ}

private abbrev rad (z : Grid d) := ‖fun i => (z i : ℝ)‖

private theorem position_error (e : PinnedEdgeSlot d N) (i : Fin d) :
    |gridSite e.1 i-bondPosition e i| ≤ 1 := by
  rcases e with ⟨x,j,b⟩
  by_cases h : i=j
  · subst i; cases b <;> simp [bondPosition,step]
  · cases b <;> simp [bondPosition,step,h]

private theorem anchor_shift (e f : PinnedEdgeSlot d N) :
    rad (gridSite e.1-gridSite f.1) ≤ rad (bondPosition e-bondPosition f)+2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  have h := norm_le_pi_norm (fun k => (((bondPosition e-bondPosition f) k:ℤ):ℝ)) i
  change ‖((bondPosition e i-bondPosition f i : ℤ):ℝ)‖ ≤ rad (bondPosition e-bondPosition f) at h
  have hx := position_error e i
  have hy := position_error f i
  have hxy : |gridSite e.1 i - gridSite f.1 i| ≤ |bondPosition e i - bondPosition f i| + 2 := by
    have h1 := abs_sub_le (gridSite e.1 i) (bondPosition e i) (gridSite f.1 i)
    have h2 := abs_sub_le (bondPosition e i) (bondPosition f i) (gridSite f.1 i)
    rw [abs_sub_comm (bondPosition f i) (gridSite f.1 i)] at h2
    linarith
  have hxy' : |((gridSite e.1 i - gridSite f.1 i : ℤ):ℝ)| ≤
    |((bondPosition e i-bondPosition f i : ℤ):ℝ)| + 2 := by exact_mod_cast hxy
  rw [Real.norm_eq_abs] at h ⊢
  exact hxy'.trans (add_le_add_right h 2)

private theorem lift_abs (f : Grid d → ℝ) (j : Fin d) (e : PinnedEdgeSlot d N) :
    |componentLift j f e| ≤ |f (bondPosition e)| := by
  unfold componentLift
  split
  · cases h : e.2.2 <;> simp [bondOrientation,h]
  · simp

private theorem abs_bondOrientation (s : Direction d) : |bondOrientation s|=1 := by
  cases h : s.2 <;> simp [bondOrientation,h]

private theorem sideRead_component (j : Fin d) (f : Grid d → ℝ)
    (hp : ∀ i, i≠j → ∀ y : Grid d, y i= -1 ∨ y i=N → f y=0)
    (x : Site d N) (s t : Direction d) (hst : s.1≠t.1)
    (hs : ActivePinnedSlot (x,s)) (ht : ActivePinnedSlot (x,t)) :
    sideRead (componentLift j f) (sideEnd x s) t =
      if t.1=j then bondOrientation t*f (step (bondPosition (x,t)) s) else 0 := by
  by_cases hj : t.1=j
  · subst j
    rw [if_pos rfl]
    rcases s with ⟨i,c⟩
    rcases t with ⟨j,b⟩
    change i≠j at hst
    have hpos : bondPosition (x,j,b) i = gridSite x i := by cases b <;> simp [bondPosition,step,hst]
    cases c
    · have hz : (x i).val=0 := by simpa [ActivePinnedSlot] using hs
      have hpin : step (bondPosition (x,j,b)) (i,false) i = -1 := by simp [step,hpos,gridSite,hz]
      simp [sideEnd,sideRead,hp i hst _ (Or.inl hpin)]
    · cases hn : nextSite x i with
      | none =>
        have hz : (x i).val+1 = N := by
          unfold nextSite at hn; split at hn <;> first | contradiction | have := (x i).isLt; omega
        have hpin : step (bondPosition (x,j,b)) (i,true) i = N := by simp [step,hpos,gridSite]; exact_mod_cast hz
        simp [sideEnd,sideRead,hn,hp i hst _ (Or.inr hpin)]
      | some v =>
        have hv := next_grid_position hn
        have hz := congrFun hv j
        have hj' : (v j).val=(x j).val := by simpa [step,gridSite,hst.symm] using hz
        have htv : ActivePinnedSlot (v,j,b) := by simpa [ActivePinnedSlot,hj'] using ht
        have hposition : bondPosition (v,j,b)=step (bondPosition (x,j,b)) (i,true) := by
          cases b <;> simp [bondPosition,hv,step,Function.update_of_ne hst,Function.update_of_ne hst.symm,
            Function.update_comm hst.symm]
        simp [sideEnd,sideRead,hn,componentLift,htv,hposition]
  · cases he : sideEnd x s <;> simp [sideRead,componentLift,hj]

private theorem curl_lift (j : Fin d) (f : Grid d → ℝ)
    (hp : ∀ i, i≠j → ∀ y : Grid d, y i= -1 ∨ y i=N → f y=0)
    (F : RelativeFace d N) :
    relativeCurl (componentLift j f) F =
      let x := F.val.1
      let s := F.val.2.1
      let t := F.val.2.2
      (if s.1=j then bondOrientation s*(f (bondPosition (x,s))-f (step (bondPosition (x,s)) t)) else 0) +
      (if t.1=j then bondOrientation t*(f (step (bondPosition (x,t)) s)-f (bondPosition (x,t))) else 0) := by
  rcases F with ⟨⟨x,s,t⟩,hst,hs,ht⟩
  simp only [relativeCurl]
  rw [sideRead_component j f hp x s t hst.ne hs ht,sideRead_component j f hp x t s hst.ne.symm ht hs]
  have hs' : ActivePinnedSlot (x,s) := hs
  have ht' : ActivePinnedSlot (x,t) := ht
  by_cases hsj : s.1=j <;> by_cases htj : t.1=j <;> simp [componentLift,hs',ht',hsj,htj] <;> ring

/-- The massive relative edge inverse on active physical sources and the differentiated
inverse on all sources. Distances are measured between interior anchor vertices. -/
theorem relativePhysicalGreen_M7 (d : ℕ) (hd : 2<d) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      (∀ e s : PinnedEdgeSlot d N, ActivePinnedSlot s →
        |(edgeMassOperator d N μ)⁻¹ e s| ≤ C*spatialKernel 2 (gridSite s.1-gridSite e.1)*
          exp (-(μ/64)*responseRadius e.1 s.1)) ∧
      (∀ (F : RelativeFace d N) (s : PinnedEdgeSlot d N),
        |(relativeCurlMatrix d N*(edgeMassOperator d N μ)⁻¹) F s| ≤
          C*spatialKernel 1 (gridSite s.1-gridSite F.val.1)*exp (-(μ/64)*responseRadius F.val.1 s.1)) := by
  obtain ⟨C,hC,H⟩ := mixedImageGreen_M7 d hd
  let K := (3:ℝ)^(d:ℝ)*exp (1/32)
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨2*(C*K),by positivity,?_⟩
  intro N μ hμ h₁ hm
  have hdim : (2:ℝ)<d := by exact_mod_cast hd
  have hb (s e : PinnedEdgeSlot d N) (hs : ActivePinnedSlot s) (he : ActivePinnedSlot e)
      (j : ℕ) (hj : j=1 ∨ j=2) :
      C*(1+rad (bondPosition s-bondPosition e))^((j:ℝ)-d)*exp (-μ*rad (bondPosition s-bondPosition e)/64) ≤
      C*K*spatialKernel j (gridSite s.1-gridSite e.1)*exp (-(μ/64)*responseRadius e.1 s.1) := by
    have hja : (j:ℝ)≤2 := by rcases hj with rfl | rfl <;> norm_num
    have h := mixedImage_weight_shift d (norm_nonneg _) (norm_nonneg _) (anchor_shift s e) hμ h₁
      (by linarith : (j:ℝ)-d ≤ 0) (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    unfold spatialKernel responseRadius
    rw [gridRadius_eq_norm (by omega)]
    simp only [rad] at h ⊢
    rw [show -(μ/64)*‖fun i => (((gridSite s.1-gridSite e.1) i : ℤ):ℝ)‖ =
      -μ*‖fun i => (((gridSite s.1-gridSite e.1) i : ℤ):ℝ)‖/64 by ring]
    convert mul_le_mul_of_nonneg_left h hC.le using 1 <;> dsimp only [K] <;> ring
  constructor
  · intro e s hs
    rw [edgeGreen_eq_mixedImage hd hμ h₁ s hs,abs_mul,abs_bondOrientation,one_mul]
    by_cases he : ActivePinnedSlot e
    · have hg := (H hμ h₁ hm s.2.1 (bondPosition s) (bondPosition e)
        (bondPosition_mem hs).mem_box (bondPosition_mem hs).step_mem_box (bondPosition_mem he).mem_box).1
      apply (lift_abs ..).trans (hg.trans ((hb s e hs he 2 (Or.inr rfl)).trans ?_))
      unfold spatialKernel
      have hW : 0 ≤ C*K*((1+((gridRadius (gridSite s.1-gridSite e.1)):ℝ))^(2-(d:ℝ)))*
          exp (-(μ/64)*responseRadius e.1 s.1) := by positivity
      push_cast
      linarith
    · simp [componentLift,he,spatialKernel]
      positivity
  · intro F s
    by_cases hs : ActivePinnedSlot s
    · let j := s.2.1
      let f := mixedImageGreen N j (μ^2) (bondPosition s)
      have hcol : (edgeMassOperator d N μ)⁻¹.col s = bondOrientation s.2 • componentLift j f := by
        funext e; exact edgeGreen_eq_mixedImage hd hμ h₁ s hs e
      change |(relativeCurlMatrix d N *ᵥ (edgeMassOperator d N μ)⁻¹.col s) F| ≤ _
      rw [hcol,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_bondOrientation,one_mul,
        relativeCurlMatrix_mulVec,curl_lift j f (fun i hi v hv => mixedImageGreen_transverse_pin j i hi _ _ v hv)]
      rcases F with ⟨⟨x,u,v⟩,huv,hu,hv⟩
      let B := C*K*spatialKernel 1 (gridSite s.1-gridSite x)*exp (-(μ/64)*responseRadius x s.1)
      have hB : 0≤B := by dsimp [B,spatialKernel]; positivity
      have hdiff (u t : Direction d) (hu : ActivePinnedSlot (x,u)) :
          |f (step (bondPosition (x,u)) t)-f (bondPosition (x,u))| ≤ B := by
        have h := H hμ h₁ hm j (bondPosition s) (bondPosition (x,u)) (bondPosition_mem hs).mem_box
          (bondPosition_mem hs).step_mem_box (bondPosition_mem hu).mem_box
        exact (h.2 t).trans (by simpa only [Nat.cast_one] using hb s (x,u) hs hu 1 (Or.inl rfl))
      apply (abs_add_le ..).trans
      have hu' := hdiff u v hu
      have hv' := hdiff v u hv
      rw [abs_sub_comm] at hu'
      dsimp only
      by_cases hj : u.1=j <;> by_cases hk : v.1=j <;>
        simp only [hj,hk,if_true,if_false,abs_mul,abs_bondOrientation,one_mul,abs_zero] <;>
        dsimp only [B] at * <;> linarith
    · rw [relativeCurl_green_inactive_column hμ s hs F,abs_zero]
      unfold spatialKernel
      positivity

/-- The mass-weighted kernel appearing in the current projection satisfies the
zeroth-order decay bound even on the isolated inactive slots. -/
theorem relativeMassGreen_allSlots_M7 (d : ℕ) (hd : 2<d) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ e s : PinnedEdgeSlot d N, |μ^2*(edgeMassOperator d N μ)⁻¹ e s| ≤
        C*spatialKernel 2 (gridSite s.1-gridSite e.1)*exp (-(μ/64)*responseRadius e.1 s.1) := by
  obtain ⟨C,hC,H⟩ := relativePhysicalGreen_M7 d hd
  refine ⟨max C 1,lt_of_lt_of_le hC (le_max_left ..),?_⟩
  intro N μ hμ h₁ hm e s
  by_cases hs : ActivePinnedSlot s
  · rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    have hμ' : μ^2≤1 := by nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr h₁)]
    apply (mul_le_of_le_one_left (abs_nonneg _) hμ').trans ((H hμ h₁ hm).1 e s hs |>.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 1)
      (by unfold spatialKernel; positivity)) (exp_pos _).le
  · have hcol := edgeGreen_inactive_column hμ s hs
    rw [Matrix.mulVec_single_one] at hcol
    have he := congrFun hcol e
    change (edgeMassOperator d N μ)⁻¹ e s = (μ^2)⁻¹ * (Pi.single s 1 : PinnedEdgeSlot d N → ℝ) e at he
    rw [he,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hμ.ne'),one_mul]
    by_cases hes : e=s
    · subst e
      have hz : gridRadius (0 : Grid d) = 0 := by
        apply Nat.eq_zero_of_le_zero
        exact Finset.sup_le (fun i _ => by simp)
      simp [responseRadius,spatialKernel,hz]
    · simp [hes,spatialKernel]
      positivity

end
end RFHeisenberg
