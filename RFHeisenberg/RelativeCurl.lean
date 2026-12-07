import RFHeisenberg.PinnedGreen
import RFHeisenberg.FaceWinding

/-! # Relative square faces and the pinned edge complex

A face is anchored at its lowest interior vertex in each of its two
directions. Positive sides start at the anchor; a negative side is used
only for a lower boundary pin. Ordering the two directions fixes one
orientation. A translated side entirely in the exterior contributes zero.
-/

namespace RFHeisenberg
open Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

abbrev RelativeFace (d N : ℕ) := {v : Site d N × (Fin d × Bool) × (Fin d × Bool) //
    v.2.1.1 < v.2.2.1 ∧ (v.2.1.2 = true ∨ (v.1 v.2.1.1).val = 0) ∧
    (v.2.2.2 = true ∨ (v.1 v.2.2.1).val = 0)}

def sideEnd (x : Site d N) (k : Fin d × Bool) : Option (Site d N) :=
  if k.2 then nextSite x k.1 else none

private theorem nextSite_other (x z : Site d N) {i j : Fin d} (hne : j ≠ i)
    (h : nextSite x i = some z) : z j = x j := by
  unfold nextSite at h
  split at h
  · cases h
    exact Function.update_of_ne hne _ _
  · contradiction

private theorem nextSite_commute (x : Site d N) {i j : Fin d} (hne : i ≠ j) :
    (nextSite x i).bind (fun z => nextSite z j) =
      (nextSite x j).bind (fun z => nextSite z i) := by
  by_cases hi : (x i).val+1<N <;> by_cases hj : (x j).val+1<N <;>
    simp [nextSite,hi,hj,Function.update_of_ne hne, Function.update_of_ne hne.symm]
  funext k
  by_cases hki : k=i
  · subst k
    simp [Function.update_of_ne hne]
  · by_cases hkj : k=j
    · subst k
      simp [Function.update_of_ne hne.symm]
    · simp [Function.update_of_ne hki, Function.update_of_ne hkj]

private theorem sideEnd_commute (x : Site d N) (i j : Fin d × Bool) (hne : i.1 ≠ j.1) :
    (sideEnd x i).bind (fun z => sideEnd z j) =
      (sideEnd x j).bind (fun z => sideEnd z i) := by
  obtain ⟨i,a⟩ := i
  obtain ⟨j,b⟩ := j
  cases a <;> cases b <;> simp [sideEnd, nextSite_commute x hne]

def sideRead (U : PinnedEdgeSlot d N → ℝ) (z : Option (Site d N)) (i : Fin d × Bool) : ℝ :=
  z.elim 0 (fun y => U (y,i))

def relativeCurl (U : PinnedEdgeSlot d N → ℝ) (F : RelativeFace d N) : ℝ :=
  let x := F.val.1
  let i := F.val.2.1
  let j := F.val.2.2
  U (x,i) + sideRead U (sideEnd x i) j - sideRead U (sideEnd x j) i - U (x,j)

private theorem side_gradient (f : Site d N → ℝ) (x : Site d N) (i : Fin d × Bool)
    (hi : i.2 = true ∨ (x i.1).val=0) :
    pinnedGradient f (x,i) = f x-(sideEnd x i).elim 0 f := by
  rcases i with ⟨i,a⟩
  cases a <;> simp_all [pinnedGradient,sideEnd]

private theorem next_side_gradient (f : Site d N → ℝ) (x : Site d N)
    (i j : Fin d × Bool) (hne : i.1 ≠ j.1) (hj : j.2 = true ∨ (x j.1).val = 0) :
    sideRead (pinnedGradient f) (sideEnd x i) j =
      (sideEnd x i).elim 0 f - ((sideEnd x i).bind (fun z => sideEnd z j)).elim 0 f := by
  cases h : sideEnd x i with
  | none => simp [sideRead]
  | some z =>
    simp only [sideRead,Option.elim_some,Option.bind_some]
    apply side_gradient
    rcases hj with hp | hp
    · exact Or.inl hp
    · right
      unfold sideEnd at h
      split at h
      · rw [nextSite_other x z hne.symm h,hp]
      · contradiction

theorem relativeCurl_gradient (f : Site d N → ℝ) (F : RelativeFace d N) :
    relativeCurl (pinnedGradient f) F = 0 := by
  obtain ⟨⟨x,i,j⟩,hij,hi,hj⟩ := F
  change pinnedGradient f (x,i) + sideRead (pinnedGradient f) (sideEnd x i) j -
    sideRead (pinnedGradient f) (sideEnd x j) i - pinnedGradient f (x,j) = 0
  rw [side_gradient f x i hi,side_gradient f x j hj,
    next_side_gradient f x i j hij.ne hj,next_side_gradient f x j i hij.ne.symm hi,
    sideEnd_commute x i j hij.ne]
  ring

def relativeCurlMatrix (d N : ℕ) : Matrix (RelativeFace d N) (PinnedEdgeSlot d N) ℝ :=
  fun F e => relativeCurl (fun e' => if e'=e then 1 else 0) F

theorem relativeCurlMatrix_mulVec (U : PinnedEdgeSlot d N → ℝ) :
    relativeCurlMatrix d N *ᵥ U = relativeCurl U := by
  classical
  funext F
  obtain ⟨⟨x,i,j⟩,hF⟩ := F
  simp only [relativeCurlMatrix,relativeCurl,Matrix.mulVec,dotProduct,sideRead]
  cases hi : sideEnd x i <;> cases hj : sideEnd x j <;>
    simp [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,ite_mul]

theorem relativeCurlMatrix_incidence :
    relativeCurlMatrix d N * pinnedIncidence d N = 0 := by
  ext F x
  change (relativeCurlMatrix d N *ᵥ fun e => pinnedIncidence d N e x) F = 0
  rw [relativeCurlMatrix_mulVec]
  exact relativeCurl_gradient _ F

end
end RFHeisenberg
