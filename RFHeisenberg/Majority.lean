import RFHeisenberg.BlockPoincare

/-! # Dyadic majority projection

The label cost is one on a disagreement and zero on agreement. On a
rectangle, the number of changes on replacing all labels by a modal label
is at most the longest side times the number of discordant internal edges.
This gives the scale dependence in (F.3).
-/

open scoped BigOperators
namespace RFHeisenberg.Block

variable {S : Type*} [DecidableEq S]

def mismatch (a b : S) : ℝ := if a = b then 0 else 1

private theorem mismatch_nn (a b : S) : 0 ≤ mismatch a b := by
  unfold mismatch
  split <;> norm_num

private theorem mismatch_path (f : ℕ → S) (n : ℕ) :
    mismatch (f 0) (f n) ≤ ∑ j ∈ Finset.range n, mismatch (f j) (f (j+1)) := by
  induction n with
  | zero => simp [mismatch]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : mismatch (f 0) (f (n+1)) ≤ mismatch (f 0) (f n) + mismatch (f n) (f (n+1)) := by
      unfold mismatch
      split_ifs <;> grind
    exact h.trans (add_le_add_right ih _)

private theorem mismatch_line {n : ℕ} (f : Fin n → S) (a b : Fin n) :
    mismatch (f a) (f b) ≤ ∑ k, mismatch (f k) (f (next k)) := by
  by_cases hab : f a = f b
  · simpa [mismatch, hab] using
      (Finset.sum_nonneg (s := Finset.univ) (fun (k : Fin n) _ => mismatch_nn (f k) (f (next k))))
  have hdiff : ∃ k, f k ≠ f (next k) := by
    by_contra! heq
    cases n with
    | zero => exact Fin.elim0 a
    | succ n =>
      have hall (j : Fin (n+1)) : f j = f 0 := by
        induction j using Fin.induction with
        | zero => rfl
        | succ i ih =>
          have hn : next i.castSucc = i.succ := by
            apply Fin.ext
            simp [next, i.isLt]
          exact ((heq i.castSucc).trans (congrArg f hn)).symm.trans ih
      exact hab ((hall a).trans (hall b).symm)
  obtain ⟨k, hk⟩ := hdiff
  have hsingle := Finset.single_le_sum (s := Finset.univ)
    (f := fun i => mismatch (f i) (f (next i))) (fun i _ => mismatch_nn _ _) (Finset.mem_univ k)
  simpa only [mismatch, if_neg hab, if_neg hk] using hsingle

variable {d : ℕ} {width : Fin d → ℕ}

def discordantEdge (u : Rect width → S) (i : Fin d) (x : Rect width) : ℝ :=
  mismatch (u x) (u (Function.update x i (next (x i))))

private theorem coordinate_mismatch (u : Rect width → S) (i : Fin d)
    (x : Rect width) (a : Fin (width i)) :
    mismatch (u x) (u (Function.update x i a)) ≤
      ∑ k, discordantEdge u i (Function.update x i k) := by
  simpa [discordantEdge, Function.update_idem] using
    mismatch_line (fun k => u (Function.update x i k)) (x i) a

private theorem sum_mismatch_step (u : Rect width → S) (i : Fin d) :
    (∑ z : Rect width × Rect width,
      mismatch (u (prefixSwap i.val z).1) (u (prefixSwap (i.val+1) z).1)) ≤
      (Fintype.card (Rect width) : ℝ) * ((width i : ℝ) * ∑ x, discordantEdge u i x) := by
  let line (x : Rect width) := ∑ a, discordantEdge u i (Function.update x i a)
  calc
    _ ≤ ∑ z : Rect width × Rect width, line (prefixSwap i.val z).1 := by
      apply Finset.sum_le_sum
      intro z _
      simpa only [line, prefixSwap_step] using
        coordinate_mismatch u i (prefixSwap i.val z).1 (z.2 i)
    _ = ∑ z : Rect width × Rect width, line z.1 :=
      (prefixSwap (width := width) i.val).sum_comp (fun z => line z.1)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [show (∑ x, line x) = (width i : ℝ) * ∑ x, discordantEdge u i x from sum_lines i _]

/-- A modal label minimizes total mismatch. The factor here is L; the
sharper L/2 in the manuscript additionally counts paths on each cut. -/
theorem majority_error_le [Nonempty (Rect width)] (u : Rect width → S) (q : S)
    (hq : ∀ y, (∑ x, mismatch (u x) q) ≤ ∑ x, mismatch (u x) (u y))
    (L : ℕ) (hL : ∀ i, width i ≤ L) :
    (∑ x, mismatch (u x) q) ≤ (L : ℝ) * ∑ i, ∑ x, discordantEdge u i x := by
  let V : ℝ := Fintype.card (Rect width)
  have hV : 0 < V := by
    dsimp [V]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Rect width))
  have path (z : Rect width × Rect width) : mismatch (u z.1) (u z.2) ≤
      ∑ i : Fin d, mismatch (u (prefixSwap i.val z).1) (u (prefixSwap (i.val+1) z).1) := by
    have hz : (prefixSwap 0 z).1 = z.1 := by funext i; simp [prefixSwap]
    have hd : (prefixSwap d z).1 = z.2 := by funext i; simp [prefixSwap]
    simpa [hz, hd, ← Fin.sum_univ_eq_sum_range] using
      mismatch_path (fun j => u (prefixSwap j z).1) d
  apply le_of_mul_le_mul_left _ hV
  calc
    _ = ∑ _y : Rect width, ∑ x, mismatch (u x) q := by simp [V]
    _ ≤ ∑ y, ∑ x, mismatch (u x) (u y) := Finset.sum_le_sum (fun y _ => hq y)
    _ = ∑ z : Rect width × Rect width, mismatch (u z.1) (u z.2) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum (fun z _ => path z)
    _ = _ := Finset.sum_comm
    _ ≤ ∑ i, V * ((width i : ℝ) * ∑ x, discordantEdge u i x) :=
      Finset.sum_le_sum (fun i _ => sum_mismatch_step u i)
    _ ≤ ∑ i, V * ((L : ℝ) * ∑ x, discordantEdge u i x) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ hV.le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL i)
        (Finset.sum_nonneg fun x _ => mismatch_nn _ _)
    _ = _ := by simp only [← Finset.mul_sum]

/-- A modal label exists even if the ambient label type is infinite, since
only labels seen in the rectangle can minimize the mismatch count. -/
theorem exists_majority [Nonempty (Rect width)] (u : Rect width → S) :
    ∃ q ∈ Set.range u, ∀ y, (∑ x, mismatch (u x) q) ≤ ∑ x, mismatch (u x) (u y) := by
  obtain ⟨z, _, hz⟩ := Finset.exists_min_image Finset.univ
    (fun y => ∑ x, mismatch (u x) (u y)) Finset.univ_nonempty
  exact ⟨u z, ⟨z, rfl⟩, fun y => hz y (Finset.mem_univ y)⟩

/-- A most frequent color occupies at least a reciprocal fraction of the
number of colors; applied to the eight clock symmetries in (F.4). -/
theorem modal_count {ι : Type*} [Fintype ι] [Fintype S] (u : ι → S) (q : S)
    (hq : ∀ c, (Finset.univ.filter (fun x => u x = c)).card ≤
      (Finset.univ.filter (fun x => u x = q)).card) :
    Fintype.card ι ≤ Fintype.card S * (Finset.univ.filter (fun x => u x = q)).card := by
  classical
  calc
    _ = ∑ c : S, (Finset.univ.filter (fun x => u x = c)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    _ ≤ ∑ _c : S, (Finset.univ.filter (fun x => u x = q)).card :=
      Finset.sum_le_sum fun c _ => hq c
    _ = _ := by simp

end RFHeisenberg.Block
