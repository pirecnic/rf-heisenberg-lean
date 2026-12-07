import RFHeisenberg.CubicalComponent
import RFHeisenberg.FiniteIncidenceGreen
import RFHeisenberg.RelativeImageResolvent

/-! The one-coordinate difference operators and their physical boundary terms. -/
namespace RFHeisenberg
open Matrix KilledWalk
open scoped Matrix BigOperators
noncomputable section
variable {d N : ℕ}

theorem directionalIncidence_mulVec (s : Direction d) (f : Site d N → ℝ) (y : Site d N) :
    (directionalIncidence s *ᵥ f) y = pinnedGradient f (y,s) := congrFun (pinnedIncidence_mulVec f) (y,s)

private theorem dir_forward_entry (i : Fin d) (x y : Site d N) :
    directionalIncidence (i,true) x y = (if x=y then 1 else 0) - (if nextSite x i=some y then 1 else 0) := by
  change pinnedGradient (fun z => if z=y then 1 else 0) (x,i,true) = _
  cases h : nextSite x i <;> simp [pinnedGradient,h]

theorem directionalIncidence_transpose_forward (i : Fin d) (f : Site d N → ℝ) (x : Site d N) :
    ((directionalIncidence (i,true))ᵀ *ᵥ f) x = f x - (prevSite x i).elim 0 f := by
  change (∑ y, directionalIncidence (i,true) y x * f y) = _
  simp_rw [dir_forward_entry,sub_mul,ite_mul,one_mul,zero_mul,nextSite_inverse]
  cases he : prevSite x i <;> simp [Finset.sum_sub_distrib]

theorem directionalIncidence_transpose_lower (i : Fin d) (f : Site d N → ℝ) (x : Site d N) :
    ((directionalIncidence (i,false))ᵀ *ᵥ f) x = if (x i).val=0 then f x else 0 := by
  change (∑ y, pinnedGradient (fun z => if z=x then 1 else 0) (y,i,false)*f y) = _
  simp only [pinnedGradient,Bool.false_eq_true,if_false,ite_mul,one_mul,zero_mul]
  have he (y : Site d N) : (if (y i).val=0 then if y=x then f y else 0 else 0) =
      if y=x then (if (x i).val=0 then f y else 0) else 0 := by
    by_cases hy : y=x <;> simp [hy]
  simp_rw [he]
  simp

theorem siteAxisGram (i : Fin d) (f : Site d N → ℝ) (x : Site d N) :
    (∑ b : Bool, (((directionalIncidence (i,b))ᵀ * directionalIncidence (i,b)) *ᵥ f) x) =
      2*f x - (nextSite x i).elim 0 f - (prevSite x i).elim 0 f := by
  simp only [Fintype.sum_bool,← Matrix.mulVec_mulVec,
    directionalIncidence_transpose_forward,directionalIncidence_transpose_lower,directionalIncidence_mulVec]
  cases hp : prevSite x i with
  | none =>
    have hx : (x i).val=0 := by
      unfold prevSite at hp; split at hp <;> first | contradiction | omega
    simp [pinnedGradient,hx]; ring
  | some z =>
    have hx : (x i).val≠0 := by
      intro hz; simp [prevSite,hz] at hp
    have hn := (nextSite_inverse (x:=x) (y:=z) i).mpr hp
    simp [directionalIncidence_mulVec,pinnedGradient,hx,hn]; ring

/-- Lower boundary bonds point outward in the stored orientation. Their reversed
positive-axis orientation starts one step below the interior site. -/
def bondPosition (e : PinnedEdgeSlot d N) : Grid d :=
  if e.2.2 then gridSite e.1 else step (gridSite e.1) (e.2.1,false)

def bondOrientation (s : Direction d) : ℝ := if s.2 then 1 else -1

theorem bondPosition_mem {e : PinnedEdgeSlot d N} (he : ActivePinnedSlot e) :
    InBondBox N e.2.1 (bondPosition e) := by
  rcases e with ⟨x,j,b⟩
  intro i
  have hi := gridSite_interior x i
  by_cases e : i=j
  · subst i; cases b <;> simp_all [bondPosition,step,gridSite,ActivePinnedSlot]
    omega
  · cases b <;> simpa [bondPosition,step,e] using hi

theorem next_grid_position {x z : Site d N} {i : Fin d} (h : nextSite x i=some z) :
    gridSite z=step (gridSite x) (i,true) := by
  unfold nextSite at h
  split at h
  next =>
    cases h; funext a; by_cases e : a=i
    · subst a; simp [gridSite,step]
    · simp [gridSite,step,e]
  next => contradiction

theorem prev_grid_position {x z : Site d N} {i : Fin d} (h : prevSite x i=some z) :
    gridSite z=step (gridSite x) (i,false) := by
  unfold prevSite at h
  split at h
  next hp =>
    cases h
    funext a
    by_cases e : a=i
    · subst a; simp [gridSite,step]; omega
    · simp [gridSite,step,e]
  next => contradiction

/-- Evaluation of a single physical normal component in the stored slot orientation. -/
def componentLift (j : Fin d) (f : Grid d → ℝ) (e : PinnedEdgeSlot d N) : ℝ :=
  if e.2.1=j ∧ ActivePinnedSlot e then bondOrientation e.2 * f (bondPosition e) else 0

private theorem normal_div (j : Fin d) (f : Grid d → ℝ) (y : Site d N) :
    (∑ b : Bool, ((directionalIncidence (j,b))ᵀ *ᵥ (fun z => componentLift j f (z,j,b))) y) =
      f (gridSite y) - f (step (gridSite y) (j,false)) := by
  simp only [Fintype.sum_bool,directionalIncidence_transpose_forward,directionalIncidence_transpose_lower]
  cases hp : prevSite y j with
  | none =>
    have hz : (y j).val=0 := by
      unfold prevSite at hp; split at hp <;> first | contradiction | omega
    simp [componentLift,ActivePinnedSlot,bondOrientation,bondPosition,hz,sub_eq_add_neg]
  | some v =>
    have hz : (y j).val≠0 := by intro hn; simp [prevSite,hn] at hp
    simp [componentLift,ActivePinnedSlot,bondOrientation,bondPosition,hz,prev_grid_position hp]

private theorem step_cancel (x : Grid d) (j : Fin d) (b : Bool) :
    step (step x (j,b)) (j,!b) = x := by
  funext i; by_cases e : i=j
  · subst i; cases b <;> simp [step]
  · simp [step,e]

theorem normalBondGram (j : Fin d) (f : Grid d → ℝ)
    (lo : ∀ y : Grid d, y j = -1 → f (step y (j,false)) = f y)
    (hi : ∀ y : Grid d, y j = (N:ℤ)-1 → f (step y (j,true)) = f y)
    (x : Site d N) (b : Bool) (hx : ActivePinnedSlot (x,j,b)) :
    (∑ c : Bool, ((directionalIncidence (j,b) * (directionalIncidence (j,c))ᵀ) *ᵥ
        (fun z => componentLift j f (z,j,c))) x) =
      let p := bondPosition (x,j,b)
      bondOrientation (j,b) * (2*f p-f (step p (j,true))-f (step p (j,false))) := by
  let w (z : Site d N) := ∑ c : Bool,
    ((directionalIncidence (j,c))ᵀ *ᵥ (fun q => componentLift j f (q,j,c))) z
  have hw : w = (fun z => f (gridSite z)-f (step (gridSite z) (j,false))) := funext (normal_div j f)
  have he : (∑ c : Bool, ((directionalIncidence (j,b) * (directionalIncidence (j,c))ᵀ) *ᵥ
      (fun z => componentLift j f (z,j,c))) x) = (directionalIncidence (j,b) *ᵥ w) x := by
    simp only [w,Fintype.sum_bool,← Matrix.mulVec_mulVec]
    exact congrFun (Matrix.mulVec_add _ _ _).symm x
  rw [he,hw,directionalIncidence_mulVec]
  cases b with
  | false =>
    have hz : (x j).val=0 := by simpa [ActivePinnedSlot] using hx
    have hp : step (gridSite x) (j,false) j = -1 := by simp [step,gridSite,hz]
    have hc := step_cancel (gridSite x) j false
    simp only [Bool.not_false] at hc
    simp [pinnedGradient,bondOrientation,bondPosition,hz,lo _ hp,hc]
    ring
  | true =>
    simp only [pinnedGradient,bondOrientation,bondPosition,if_true,one_mul]
    cases hn : nextSite x j with
    | some z =>
      rw [Option.elim_some,next_grid_position hn]
      have hc := step_cancel (gridSite x) j true
      simp only [Bool.not_true] at hc
      simp [hc]; ring
    | none =>
      have hp : gridSite x j = (N:ℤ)-1 := by
        unfold nextSite at hn; split at hn
        · contradiction
        · have := (x j).isLt; simp [gridSite]; omega
      simp [hi _ hp]; ring

private theorem step_comm (x : Grid d) (s t : Direction d) (hst : s.1≠t.1) :
    step (step x s) t = step (step x t) s := by
  simp only [step, Function.update_of_ne hst, Function.update_of_ne hst.symm,
    Function.update_comm hst.symm]

private theorem fiber_position (x z : Site d N) (j i : Fin d) (b c : Bool) (hij : i≠j)
    (hz : gridSite z = step (gridSite x) (i,c)) :
    bondPosition (z,j,b) = step (bondPosition (x,j,b)) (i,c) := by
  cases b <;> simp [bondPosition,hz,step_comm _ (i,c) (j,false) hij]

private theorem fiber_active (x z : Site d N) (j i : Fin d) (b c : Bool) (hij : i≠j)
    (hx : ActivePinnedSlot (x,j,b)) (hz : gridSite z = step (gridSite x) (i,c)) :
    ActivePinnedSlot (z,j,b) := by
  have he := congrFun hz j
  have hv : (z j).val = (x j).val := by simpa [step,gridSite,hij.symm] using he
  simpa [ActivePinnedSlot,hv] using hx

theorem transverseBondGram (j i : Fin d) (hij : i≠j) (f : Grid d → ℝ)
    (hp : ∀ y : Grid d, y i= -1 ∨ y i=N → f y=0)
    (x : Site d N) (b : Bool) (hx : ActivePinnedSlot (x,j,b)) :
    (∑ c : Bool, (((directionalIncidence (i,c))ᵀ * directionalIncidence (i,c)) *ᵥ
        (fun z => componentLift j f (z,j,b))) x) =
      let p := bondPosition (x,j,b)
      bondOrientation (j,b) * (2*f p-f (step p (i,true))-f (step p (i,false))) := by
  let p := bondPosition (x,j,b)
  have hpi : p i=gridSite x i := by cases b <;> simp [p,bondPosition,step,hij]
  have he (z : Site d N) (c : Bool) (hz : gridSite z=step (gridSite x) (i,c)) :
      componentLift j f (z,j,b) = bondOrientation (j,b)*f (step p (i,c)) := by
    simp [componentLift, fiber_active x z j i b c hij hx hz,fiber_position x z j i b c hij hz,p]
  rw [siteAxisGram]
  have hn : (nextSite x i).elim 0 (fun z => componentLift j f (z,j,b)) =
      bondOrientation (j,b) * f (step p (i,true)) := by
    cases hv : nextSite x i with
    | some z => exact he z true (next_grid_position hv)
    | none =>
      have ht : step p (i,true) i = N := by
        simp [step,hpi,gridSite]
        unfold nextSite at hv; split at hv
        · contradiction
        · have := (x i).isLt; omega
      simp [hp _ (Or.inr ht)]
  have hm : (prevSite x i).elim 0 (fun z => componentLift j f (z,j,b)) =
      bondOrientation (j,b) * f (step p (i,false)) := by
    cases hv : prevSite x i with
    | some z => exact he z false (prev_grid_position hv)
    | none =>
      have ht : step p (i,false) i = -1 := by
        simp [step,hpi,gridSite]
        unfold prevSite at hv; split at hv <;> first | contradiction | omega
      simp [hp _ (Or.inl ht)]
  rw [hn,hm]
  simp [componentLift,hx,p]
  ring

end
end RFHeisenberg
