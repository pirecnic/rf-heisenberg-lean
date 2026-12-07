import RFHeisenberg.FaceOverlap
import Mathlib.Data.ZMod.Basic

/-! A square-closed lattice edge function is an exact gradient, by integration along coordinates. -/
namespace RFHeisenberg.Chaining
open Block
open scoped BigOperators
noncomputable section

private def linePrimitive {M : Type*} [AddCommGroup M] (f : ℤ → M) : ℤ → M
  | Int.ofNat n => ∑ k ∈ Finset.range n, f k
  | Int.negSucc n => -(∑ k ∈ Finset.range (n+1), f (-(k:ℤ)-1))

private theorem linePrimitive_step {M : Type*} [AddCommGroup M] (f : ℤ → M) (t : ℤ) :
    linePrimitive f (t+1)=linePrimitive f t+f t := by
  cases t with
  | ofNat n =>
    change (∑ k ∈ Finset.range (n+1), f k) = (∑ k ∈ Finset.range n, f k)+f n
    rw [Finset.sum_range_succ]
  | negSucc n =>
    cases n with
    | zero => simp [linePrimitive]
    | succ n =>
      change -(∑ k ∈ Finset.range (n+1), f (-(k:ℤ)-1)) =
        -(∑ k ∈ Finset.range (n+1+1), f (-(k:ℤ)-1))+f (Int.negSucc (n+1))
      rw [Finset.sum_range_succ (n:=n+1)]
      have he : -(↑(n+1):ℤ)-1=Int.negSucc (n+1) := by omega
      rw [he]
      abel

private theorem linePrimitive_difference {M : Type*} [AddCommGroup M] (f g v : ℤ → M)
    (h : ∀ t, g t-f t=v (t+1)-v t) (t : ℤ) :
    linePrimitive g t-linePrimitive f t=v t-v 0 := by
  have hpos (n : ℕ) : linePrimitive g (n:ℤ)-linePrimitive f n=v n-v 0 := by
    induction n with
    | zero => simp [linePrimitive]
    | succ n ih =>
      rw [Nat.cast_succ,linePrimitive_step,linePrimitive_step]
      have hh := h n
      abel_nf at ih hh ⊢
      grind
  have hneg (n : ℕ) : linePrimitive g (-(n:ℤ))-linePrimitive f (-(n:ℤ))=v (-(n:ℤ))-v 0 := by
    induction n with
    | zero => simp [linePrimitive]
    | succ n ih =>
      let s : ℤ := -((n+1:ℕ):ℤ)
      have hs : s+1=-(n:ℤ) := by dsimp [s]; omega
      have hg := linePrimitive_step g s
      have hf := linePrimitive_step f s
      have hv := h s
      rw [hs] at hg hf hv
      change linePrimitive g s-linePrimitive f s=v s-v 0
      grind
  cases t with
  | ofNat n => exact hpos n
  | negSucc n => exact hneg (n+1)

private def prefixPoint {d : ℕ} (k : ℕ) (x : LatticePoint d) : LatticePoint d :=
  fun j => if j.val<k then x j else 0

private def segmentPoint {d : ℕ} (x : LatticePoint d) (i : Fin d) (t : ℤ) : LatticePoint d :=
  Function.update (prefixPoint i x) i t

private theorem segment_zero {d : ℕ} (x : LatticePoint d) (i : Fin d) :
    segmentPoint x i 0=prefixPoint i x := by
  funext j
  by_cases hj : j=i
  · subst j; simp [segmentPoint,prefixPoint]
  · simp [segmentPoint,hj]

private theorem segment_end {d : ℕ} (x : LatticePoint d) (i : Fin d) :
    segmentPoint x i (x i)=prefixPoint (i.val+1) x := by
  funext j
  by_cases hj : j=i
  · subst j; simp [segmentPoint,prefixPoint]
  · have hne : j.val≠i.val := fun h => hj (Fin.ext h)
    have hh : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp only [segmentPoint,Function.update_of_ne hj,prefixPoint,hh]

private theorem segment_step {d : ℕ} (x : LatticePoint d) (i : Fin d) (t : ℤ) :
    segmentPoint x i (t+1)=bondTip (segmentPoint x i t,i) := by
  funext j
  by_cases hj : j=i
  · subst j; simp [segmentPoint,bondTip_apply]
  · simp [segmentPoint,bondTip_apply,hj]

private def potentialPrefix {M : Type*} [AddCommGroup M] {d : ℕ} (F : LatticeBond d → M)
    (x : LatticePoint d) : ℕ → M
  | 0 => 0
  | n+1 => potentialPrefix F x n + if h:n<d then
      linePrimitive (fun t => F (segmentPoint x ⟨n,h⟩ t,⟨n,h⟩)) (x ⟨n,h⟩) else 0

/-- An oriented function on lattice bonds integrating to zero around each
coordinate square is the gradient of a globally defined vertex potential. -/
theorem exists_lattice_potential {M : Type*} [AddCommGroup M] {d : ℕ} (F : LatticeBond d → M)
    (hsq : ∀ (x : LatticePoint d) (i j : Fin d),
      F (x,i)+F (bondTip (x,i),j)=F (x,j)+F (bondTip (x,j),i)) :
    ∃ v : LatticePoint d → M, ∀ e, v (bondTip e)-v e.1=F e := by
  refine ⟨fun x => potentialPrefix F x d,?_⟩
  rintro ⟨x,i⟩
  let y := bondTip (x,i)
  have hp (n : ℕ) (hn : n≤d) :
      potentialPrefix F y n-potentialPrefix F x n =
        if i.val<n then F (prefixPoint n x,i) else 0 := by
    induction n with
    | zero => simp [potentialPrefix]
    | succ n ih =>
      have hnd : n<d := by omega
      let j : Fin d := ⟨n,hnd⟩
      have hprev := ih (by omega)
      simp only [potentialPrefix,dif_pos hnd]
      change (potentialPrefix F y n+linePrimitive (fun t => F (segmentPoint y j t,j)) (y j))-
        (potentialPrefix F x n+linePrimitive (fun t => F (segmentPoint x j t,j)) (x j))=_
      by_cases hlt : i.val<n
      · have hij : i≠j := by intro hh; have := congrArg Fin.val hh; dsimp [j] at this; omega
        have hy : y j=x j := by simp [y,bondTip_apply,hij.symm]
        have hs (t) : segmentPoint y j t=bondTip (segmentPoint x j t,i) := by
          funext k
          by_cases hk : k=j
          · subst k; simp [segmentPoint,bondTip_apply,hij.symm]
          · by_cases hki : k=i
            · subst k; simp [segmentPoint,prefixPoint,bondTip_apply,hk,y,j,hlt]
            · simp [segmentPoint,prefixPoint,bondTip_apply,hk,hki,y]
        have hd := linePrimitive_difference (fun t => F (segmentPoint x j t,j))
          (fun t => F (segmentPoint y j t,j)) (fun t => F (segmentPoint x j t,i)) (by
            intro t
            dsimp only
            rw [hs,segment_step]
            have hh := hsq (segmentPoint x j t) i j
            grind) (x j)
        rw [segment_end,segment_zero] at hd
        simp only [if_pos hlt] at hprev
        rw [hy,if_pos (by omega : i.val<n+1)]
        change _=F (prefixPoint (j.val+1) x,i)
        grind
      · have hs (t) : segmentPoint y j t=segmentPoint x j t := by
          funext k
          by_cases hk : k=j
          · subst k; simp [segmentPoint]
          · by_cases hki : k=i
            · subst k; simp [segmentPoint,prefixPoint,hk,j,hlt]
            · simp [segmentPoint,prefixPoint,y,bondTip_apply,hk,hki]
        simp only [hs,if_neg hlt] at hprev ⊢
        by_cases he : i.val=n
        · have hij : i=j := Fin.ext he
          subst i
          have hy : y j=x j+1 := by simp [y,bondTip_apply]
          rw [hy,linePrimitive_step,if_pos (by dsimp [j]; omega : j.val<n+1),segment_end]
          grind
        · have hij : j≠i := by intro hh; exact he (congrArg Fin.val hh.symm)
          have hy : y j=x j := by simp [y,bondTip_apply,hij]
          rw [hy,if_neg (by omega : ¬i.val<n+1)]
          grind
  have h := hp d le_rfl
  have he : prefixPoint d x=x := by funext j; simp [prefixPoint]
  simpa only [if_pos i.isLt,he] using h

end
end RFHeisenberg.Chaining
