import RFHeisenberg.CubicalComponent
import RFHeisenberg.FiniteIncidenceGreen

/-! Coordinate blocks of the actual relative curl matrix. -/
namespace RFHeisenberg
open Matrix KilledWalk
open scoped Matrix BigOperators
noncomputable section
variable {d N : ℕ}

def slotIndicator (s : Direction d) (x : Site d N) : ℝ := if ActivePinnedSlot (x,s) then 1 else 0

private theorem inc_as_sidediff (s : Direction d) (x y : Site d N) (hx : ActivePinnedSlot (x,s)) :
    directionalIncidence s x y =
      (if x=y then 1 else 0) - (sideEnd x s).elim 0 (fun z => if z=y then 1 else 0) := by
  rcases s with ⟨i,b⟩
  change pinnedGradient (fun z => if z=y then 1 else 0) (x,i,b) = _
  cases b <;> simp_all [ActivePinnedSlot,pinnedGradient,sideEnd]

private theorem sideRead_mass (x y : Site d N) (s t u : Direction d) :
    sideRead (fun e => if e=(y,u) then 1 else 0) (sideEnd x s) t =
    if u=t then (sideEnd x s).elim 0 (fun z => if z=y then 1 else 0) else 0 := by
  cases hs : sideEnd x s <;> by_cases he : u=t <;> simp_all [sideRead,eq_comm]

theorem relativeCurlMatrix_block (F : RelativeFace d N) (y : Site d N) (u : Direction d) :
    relativeCurlMatrix d N F (y,u) =
      (if u=F.val.2.1 then directionalIncidence F.val.2.2 F.val.1 y else 0) -
      (if u=F.val.2.2 then directionalIncidence F.val.2.1 F.val.1 y else 0) := by
  rcases F with ⟨⟨x,s,t⟩,hst,hs,ht⟩
  change (if (x,s)=(y,u) then 1 else 0) + sideRead _ (sideEnd x s) t -
      sideRead _ (sideEnd x t) s - (if (x,t)=(y,u) then 1 else 0) = _
  rw [sideRead_mass,sideRead_mass]
  simp only [inc_as_sidediff s x y hs,inc_as_sidediff t x y ht]
  have hsu : s=u ↔ u=s := eq_comm
  have htu : t=u ↔ u=t := eq_comm
  simp only [Prod.mk.injEq,hsu,htu]
  split_ifs <;> grind

/-- A raw face row has a zero contribution when either of its two component
slots is inactive. -/
private def rawCurl (x y : Site d N) (s t u : Direction d) : ℝ :=
  (if u=s then directionalIncidence t x y * slotIndicator s x else 0) -
  (if u=t then directionalIncidence s x y * slotIndicator t x else 0)

private theorem rawCurl_valid (F : RelativeFace d N) (y : Site d N) (u : Direction d) :
    rawCurl F.val.1 y F.val.2.1 F.val.2.2 u = relativeCurlMatrix d N F (y,u) := by
  rw [relativeCurlMatrix_block]
  simp [rawCurl,slotIndicator,show ActivePinnedSlot (F.val.1,F.val.2.1) from F.property.2.1,
    show ActivePinnedSlot (F.val.1,F.val.2.2) from F.property.2.2]

private theorem inc_inactive {s : Direction d} {x : Site d N} (hs : ¬ActivePinnedSlot (x,s))
    (y : Site d N) : directionalIncidence s x y = 0 := by
  have hp := pinnedIncidence_row_eq (x,s)
  rw [if_neg hs] at hp
  exact congrFun hp y

private theorem rawCurl_inactive (x y : Site d N) (s t u : Direction d)
    (h : ¬(ActivePinnedSlot (x,s) ∧ ActivePinnedSlot (x,t))) : rawCurl x y s t u = 0 := by
  by_cases hs : ActivePinnedSlot (x,s)
  · have ht : ¬ActivePinnedSlot (x,t) := fun ht => h ⟨hs,ht⟩
    simp [rawCurl,slotIndicator,ht,inc_inactive ht]
  · simp [rawCurl,slotIndicator,hs,inc_inactive hs]

private theorem curlGram_entry (y z : Site d N) (u v : Direction d) :
    ((relativeCurlMatrix d N)ᵀ * relativeCurlMatrix d N) (y,u) (z,v) =
      ∑ x : Site d N, ∑ s : Direction d, ∑ t : Direction d,
       if s.1<t.1 then rawCurl x y s t u * rawCurl x z s t v else 0 := by
  classical
  change (∑ F : RelativeFace d N, relativeCurlMatrix d N F (y,u) * relativeCurlMatrix d N F (z,v)) = _
  simp_rw [← rawCurl_valid]
  let P (q : Site d N × Direction d × Direction d) := q.2.1.1 < q.2.2.1 ∧
    ActivePinnedSlot (q.1,q.2.1) ∧ ActivePinnedSlot (q.1,q.2.2)
  let H (q : Site d N × Direction d × Direction d) := rawCurl q.1 y q.2.1 q.2.2 u * rawCurl q.1 z q.2.1 q.2.2 v
  change (∑ q : {q // P q}, H q.val) = _
  rw [← Finset.subtype_univ P,Finset.sum_subtype_eq_sum_filter H]
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro t _
  dsimp only [P,H]
  by_cases hs : s.1<t.1 <;> by_cases ha : ActivePinnedSlot (x,s) ∧ ActivePinnedSlot (x,t)
  · simp [hs,ha]
  · simp [hs,rawCurl_inactive x _ s t _ ha]
  · simp [hs]
  · simp [hs]

private theorem inc_indicator (s : Direction d) (x y : Site d N) :
    directionalIncidence s x y * slotIndicator s x = directionalIncidence s x y := by
  by_cases hs : ActivePinnedSlot (x,s)
  · simp [slotIndicator,hs]
  · simp [inc_inactive hs]

private theorem ordered_pair_cross (x y z : Site d N) (u v : Direction d) (h : u.1 ≠ v.1) :
    (∑ s : Direction d, ∑ t : Direction d,
      if s.1<t.1 then rawCurl x y s t u * rawCurl x z s t v else 0) =
      -(directionalIncidence v x y * directionalIncidence u x z) := by
  classical
  let p := -(directionalIncidence v x y * directionalIncidence u x z)
  have hterm (s t : Direction d) :
      (if s.1<t.1 then rawCurl x y s t u * rawCurl x z s t v else 0) =
      (if u.1<v.1 ∧ u=s ∧ v=t then p else 0) + (if v.1<u.1 ∧ v=s ∧ u=t then p else 0) := by
    have hr : u≠v := fun he => h (congrArg Prod.fst he)
    have hprod : directionalIncidence v x y * slotIndicator u x *
        (directionalIncidence u x z * slotIndicator v x) =
        directionalIncidence v x y * directionalIncidence u x z := by
      calc _ = (directionalIncidence v x y * slotIndicator v x) *
                 (directionalIncidence u x z * slotIndicator u x) := by ring
           _ = _ := by rw [inc_indicator,inc_indicator]
    by_cases huv : u=s ∧ v=t
    · rcases huv with ⟨rfl,rfl⟩
      by_cases hl : u.1<v.1 <;> simp [rawCurl,p,hr,Ne.symm hr,hl,hprod]
    by_cases hvu : v=s ∧ u=t
    · rcases hvu with ⟨rfl,rfl⟩
      by_cases hl : v.1<u.1 <;> simp [rawCurl,p,hr,Ne.symm hr,hl,hprod]
    by_cases hus : u=s <;> by_cases hut : u=t <;> by_cases hvs : v=s <;> by_cases hvt : v=t <;>
      simp_all [rawCurl]
  simp_rw [hterm,Finset.sum_add_distrib]
  rcases lt_or_gt_of_ne h with hl | hl <;> simp [hl,lt_asymm hl,ite_and,p]

/-- The divergence and curl contributions cancel exactly between different normal
directions of physical bonds. This also holds on inactive columns. -/
theorem edgeMassOperator_cross_axis (μ : ℝ) (y z : Site d N) (u v : Direction d) (h : u.1 ≠ v.1) :
    edgeMassOperator d N μ (y,u) (z,v) = 0 := by
  have hcross := congrFun (congrFun (directionalIncidence_transpose_commute (N:=N) u v h) y) z
  change (∑ x, directionalIncidence u y x * directionalIncidence v z x) =
    ∑ x, directionalIncidence v x y * directionalIncidence u x z at hcross
  have hn : (y,u) ≠ (z,v) := fun he => h (congrArg (fun q : Site d N × Direction d => q.2.1) he)
  change (∑ x, directionalIncidence u y x * directionalIncidence v z x) +
    ((relativeCurlMatrix d N)ᵀ * relativeCurlMatrix d N) (y,u) (z,v) +
      μ^2*(1 : Matrix (PinnedEdgeSlot d N) _ ℝ) (y,u) (z,v) = 0
  rw [curlGram_entry,hcross]
  simp_rw [ordered_pair_cross _ _ _ _ _ h]
  simp [hn]

private theorem transverse_indicator (x y : Site d N) (s t : Direction d) (h : s.1≠t.1)
    (hy : ActivePinnedSlot (y,s)) :
    directionalIncidence t x y * slotIndicator s x = directionalIncidence t x y := by
  rw [directionalIncidence_eq_axisMatrix]
  unfold axisMatrix
  split
  next he =>
    have hxy : x s.1=y s.1 := by simpa [Function.update_of_ne h] using congrFun he s.1
    have hx : ActivePinnedSlot (x,s) := by
      change s.2=true ∨ (x s.1).val=0
      rw [hxy]
      exact hy
    simp [slotIndicator,hx]
  next => simp

private theorem ordered_pair_same (x y z : Site d N) (u : Direction d) (hy : ActivePinnedSlot (y,u)) :
    (∑ s : Direction d, ∑ t : Direction d,
      if s.1<t.1 then rawCurl x y s t u * rawCurl x z s t u else 0) =
    ∑ t : Direction d, if u.1≠t.1 then directionalIncidence t x y * directionalIncidence t x z else 0 := by
  classical
  let a (s : Direction d) := directionalIncidence s x y * directionalIncidence s x z
  have hcoef (s : Direction d) (hs : u.1≠s.1) :
      (directionalIncidence s x y*slotIndicator u x)*(directionalIncidence s x z*slotIndicator u x) = a s := by
    rw [transverse_indicator x y u s hs hy]
    calc _ = (directionalIncidence s x y*slotIndicator u x)*directionalIncidence s x z := by ring
         _ = _ := by rw [transverse_indicator x y u s hs hy]
  have hterm (s t : Direction d) :
      (if s.1<t.1 then rawCurl x y s t u * rawCurl x z s t u else 0) =
      (if u=s then (if u.1<t.1 then a t else 0) else 0) +
      (if u=t then (if s.1<u.1 then a s else 0) else 0) := by
    by_cases hs : u=s
    · subst s
      by_cases ht : u=t
      · subst t; simp
      · by_cases hl : u.1<t.1 <;> simp [rawCurl,ht,hl]
        exact hcoef t hl.ne
    · by_cases ht : u=t
      · subst t; by_cases hl : s.1<u.1 <;> simp [rawCurl,hs,hl]
        exact hcoef s hl.ne.symm
      · simp [rawCurl,hs,ht]
  simp_rw [hterm,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rcases lt_trichotomy u.1 t.1 with h | h | h
  · simp [h,h.ne,lt_asymm h,a]
  · simp [h]
  · simp [h,h.ne.symm,lt_asymm h,a]

private theorem ordered_pair_same_axis_distinct (x y z : Site d N) (u v : Direction d)
    (h : u.1=v.1) (hn : u≠v) :
    (∑ s : Direction d, ∑ t : Direction d,
      if s.1<t.1 then rawCurl x y s t u * rawCurl x z s t v else 0) = 0 := by
  apply Finset.sum_eq_zero; intro s _
  apply Finset.sum_eq_zero; intro t _
  by_cases hl : s.1<t.1
  · by_cases hus : u=s <;> by_cases hut : u=t <;> by_cases hvs : v=s <;> by_cases hvt : v=t <;>
      simp_all [rawCurl]
  · simp [hl]

/-- Along one normal direction, the divergence part is the one-dimensional
bond Gram matrix. Each transverse axis contributes the site Dirichlet Gram. -/
theorem edgeMassOperator_parallel (μ : ℝ) (y z : Site d N) (u v : Direction d)
    (h : u.1=v.1) (hy : ActivePinnedSlot (y,u)) :
    edgeMassOperator d N μ (y,u) (z,v) =
      (directionalIncidence (N:=N) u * (directionalIncidence (N:=N) v)ᵀ) y z +
      (if u=v then ∑ t : Direction d, if u.1≠t.1 then
        ((directionalIncidence (N:=N) t)ᵀ * directionalIncidence (N:=N) t) y z else 0 else 0) +
      μ^2*(1 : Matrix (PinnedEdgeSlot d N) _ ℝ) (y,u) (z,v) := by
  change _ + ((relativeCurlMatrix d N)ᵀ * relativeCurlMatrix d N) (y,u) (z,v) + _ = _
  rw [curlGram_entry]
  by_cases he : u=v
  · subst v
    simp_rw [ordered_pair_same _ _ _ _ hy]
    rw [if_true,Finset.sum_comm]
    congr 2
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_ite_irrel]
    simp only [Finset.sum_const_zero]
    rfl
  · simp_rw [ordered_pair_same_axis_distinct _ _ _ _ _ h he]
    simp only [if_neg he,Finset.sum_const_zero]
    rfl

/-- Action of the massive matrix on an active component, in the original
outward-pointing boundary orientation. -/
theorem edgeMassOperator_active_mulVec (μ : ℝ) (U : PinnedEdgeSlot d N → ℝ)
    (y : Site d N) (u : Direction d) (hy : ActivePinnedSlot (y,u)) :
    (edgeMassOperator d N μ *ᵥ U) (y,u) =
      (∑ b : Bool, ((directionalIncidence u * (directionalIncidence (u.1,b))ᵀ) *ᵥ
        (fun z => U (z,u.1,b))) y) +
      (∑ i : Fin d, if u.1 ≠ i then ∑ b : Bool,
        (((directionalIncidence (i,b))ᵀ * directionalIncidence (i,b)) *ᵥ (fun z => U (z,u))) y else 0) +
      μ^2*U (y,u) := by
  classical
  let A (v : Direction d) := directionalIncidence (N:=N) u * (directionalIncidence (N:=N) v)ᵀ
  let L (t : Direction d) := (directionalIncidence (N:=N) t)ᵀ * directionalIncidence (N:=N) t
  have hp (z : Site d N) (v : Direction d) : edgeMassOperator d N μ (y,u) (z,v) =
      (if u.1=v.1 then A v y z else 0) +
      (if u=v then ∑ t, if u.1≠t.1 then L t y z else 0 else 0) +
      μ^2*(if (y,u)=(z,v) then 1 else 0) := by
    by_cases h : u.1=v.1
    · simpa only [A,L,if_pos h,Matrix.one_apply] using edgeMassOperator_parallel μ y z u v h hy
    · have hv : u≠v := fun e => h (congrArg Prod.fst e)
      have hne : (y,u)≠(z,v) := fun e => hv (congrArg Prod.snd e)
      simp [edgeMassOperator_cross_axis μ y z u v h,h,hv,hne]
  have hrow (q : PinnedEdgeSlot d N) := hp q.1 q.2
  change (∑ q, edgeMassOperator d N μ (y,u) q * U q) = _
  simp_rw [hrow,add_mul,Finset.sum_add_distrib]
  congr 1
  · congr 1
    · change (∑ q : Site d N × Direction d, (if u.1=q.2.1 then A q.2 y q.1 else 0)*U q) = _
      rw [Fintype.sum_prod_type,Finset.sum_comm,Fintype.sum_prod_type]
      simp only [ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
        Finset.mem_univ,if_true]
      rfl
    · change (∑ q : Site d N × Direction d,
        (if u=q.2 then ∑ t, if u.1≠t.1 then L t y q.1 else 0 else 0)*U q) = _
      rw [Fintype.sum_prod_type]
      simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_mul]
      rw [Finset.sum_comm,Fintype.sum_prod_type]
      simp only [Finset.sum_ite_irrel,Finset.sum_const_zero]
      rfl
  · simp [ite_mul]

end
end RFHeisenberg
