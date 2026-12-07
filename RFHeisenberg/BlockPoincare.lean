import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic

/-! # Metric Poincaré inequality for lattice rectangles

The coordinates can have different side lengths. Squared distances do not
require a global real lift of the spins. Internal edges are counted once, in
the positive coordinate directions; the terminal self-loop contributes zero.
-/

open scoped BigOperators

namespace RFHeisenberg.Block

abbrev Rect {d : ℕ} (width : Fin d → ℕ) := (i : Fin d) → Fin (width i)

/-- Next vertex in an interval, fixed at its right-hand endpoint. -/
def next {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else i

section Interval

variable {S : Type*} [PseudoMetricSpace S]

/-- Cauchy--Schwarz converts the length of a path to nearest-neighbour energy. -/
theorem path_dist_sq (f : ℕ → S) (n : ℕ) :
    dist (f 0) (f n) ^ 2 ≤ (n : ℝ) *
      ∑ i ∈ Finset.range n, dist (f i) (f (i + 1)) ^ 2 := by
  calc
    dist (f 0) (f n) ^ 2 ≤ (∑ i ∈ Finset.range n, dist (f i) (f (i + 1))) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (dist_le_range_sum_dist f n) _
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
        (fun _ => (1 : ℝ)) (fun i => dist (f i) (f (i + 1)))

/-- A path restricted to a subinterval uses at most the full interval energy. -/
theorem line_dist_sq {n : ℕ} (f : Fin n → S) (a b : Fin n) :
    dist (f a) (f b) ^ 2 ≤ (n : ℝ) * ∑ k, dist (f k) (f (next k)) ^ 2 := by
  have forward (a b : Fin n) (hab : a.val ≤ b.val) :
      dist (f a) (f b) ^ 2 ≤ (n : ℝ) * ∑ k, dist (f k) (f (next k)) ^ 2 := by
    let p (i : ℕ) : Fin n := if h : i < n then ⟨i,h⟩ else b
    have hp (k : Fin n) : p k.val = k := by simp [p, k.isLt]
    have hpath := dist_le_Ico_sum_dist (fun i => f (p i)) hab
    have hpath' : dist (f a) (f b) ≤
        ∑ i ∈ Finset.Ico a.val b.val, dist (f (p i)) (f (p (i + 1))) := by
      simpa only [hp] using hpath
    let E (k : ℕ) : ℝ := dist (f (p k)) (f (p (k+1))) ^ 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico a.val b.val)
      (fun _ => (1 : ℝ)) (fun i => dist (f (p i)) (f (p (i+1))))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsub : (∑ k ∈ Finset.Ico a.val b.val, E k) ≤
        ∑ k : Fin n, dist (f k) (f (next k)) ^ 2 := by
      let L (k : ℕ) := dist (f (p k)) (f (next (p k))) ^ 2
      calc
        (∑ k ∈ Finset.Ico a.val b.val, E k) = ∑ k ∈ Finset.Ico a.val b.val, L k := by
          apply Finset.sum_congr rfl
          intro i hi
          have hlt : i+1 < n := lt_of_le_of_lt (Finset.mem_Ico.mp hi).2 b.isLt
          have hi' : i < n := by omega
          simp [E, L, p, next, hi', hlt]
        _ ≤ ∑ k ∈ Finset.range n, L k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            exact Finset.mem_range.mpr (lt_trans (Finset.mem_Ico.mp hk).2 b.isLt)
          · intro k _ _
            exact sq_nonneg _
        _ = _ := by rw [← Fin.sum_univ_eq_sum_range L]; simp [L, hp]
    have hc : ((Finset.Ico a.val b.val).card : ℝ) ≤ n := by
      rw [Nat.card_Ico]
      exact_mod_cast (show b.val - a.val ≤ n by omega)
    calc
      dist (f a) (f b) ^ 2 ≤ _ := pow_le_pow_left₀ dist_nonneg hpath' 2
      _ ≤ _ := hcs
      _ ≤ _ := mul_le_mul hc hsub (Finset.sum_nonneg (fun i hi => sq_nonneg _)) (Nat.cast_nonneg _)
  rcases le_total a.val b.val with h | h
  · exact forward a b h
  · simpa only [dist_comm] using forward b a h

end Interval

section Rectangle

variable {d : ℕ} {width : Fin d → ℕ}

/-- Swap two independent configurations on the first k coordinate axes. -/
def prefixSwap (k : ℕ) : Rect width × Rect width ≃ Rect width × Rect width where
  toFun z := (fun i => if i.val < k then z.2 i else z.1 i,
              fun i => if i.val < k then z.1 i else z.2 i)
  invFun z := (fun i => if i.val < k then z.2 i else z.1 i,
               fun i => if i.val < k then z.1 i else z.2 i)
  left_inv z := by apply Prod.ext <;> funext i <;> by_cases h : i.val < k <;> simp [h]
  right_inv z := by apply Prod.ext <;> funext i <;> by_cases h : i.val < k <;> simp [h]

/-- Swap an independent line index with the corresponding coordinate of a site. -/
def lineSwap (i : Fin d) : Rect width × Fin (width i) ≃ Rect width × Fin (width i) where
  toFun z := (Function.update z.1 i z.2, z.1 i)
  invFun z := (Function.update z.1 i z.2, z.1 i)
  left_inv z := by apply Prod.ext <;> simp [Function.update_idem]
  right_inv z := by apply Prod.ext <;> simp [Function.update_idem]

variable {S : Type*} [PseudoMetricSpace S]

/-- Energy of the positive internal edge at a vertex, zero at the right face. -/
def edgeSq (u : Rect width → S) (i : Fin d) (x : Rect width) : ℝ :=
  dist (u x) (u (Function.update x i (next (x i)))) ^ 2

/-- Sum over the other coordinate axes is not required: the same line through
    each site is counted exactly its side length many times. -/
theorem sum_lines (i : Fin d) (g : Rect width → ℝ) :
    ∑ x : Rect width, ∑ a : Fin (width i), g (Function.update x i a) =
      (width i : ℝ) * ∑ x : Rect width, g x := by
  calc
    _ = ∑ z : Rect width × Fin (width i), g ((lineSwap i z).1) := by
      rw [Fintype.sum_prod_type]; rfl
    _ = ∑ z : Rect width × Fin (width i), g z.1 :=
      (lineSwap i).sum_comp (fun z => g z.1)
    _ = _ := by simp [Fintype.sum_prod_type, Finset.mul_sum]

/-- Change in a single coordinate is paid by that coordinate line's edges. -/
theorem coordinate_dist_sq (u : Rect width → S) (i : Fin d) (x : Rect width)
    (a : Fin (width i)) :
    dist (u x) (u (Function.update x i a)) ^ 2 ≤
      (width i : ℝ) * ∑ b, edgeSq u i (Function.update x i b) := by
  simpa [edgeSq, Function.update_idem] using
    line_dist_sq (fun k => u (Function.update x i k)) (x i) a

/-- Change coordinates in their fixed order, from x to y. -/
theorem prefixSwap_step (z : Rect width × Rect width) (i : Fin d) :
    (prefixSwap (i.val + 1) z).1 = Function.update (prefixSwap i.val z).1 i (z.2 i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [prefixSwap]
  · have hne : j.val ≠ i.val := fun e => h (Fin.ext e)
    have hp : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [prefixSwap, Function.update_of_ne h, hp]

/-- A single one of the d coordinate displacements inside the path. -/
def jumpSq (u : Rect width → S) (i : Fin d) (z : Rect width × Rect width) : ℝ :=
  dist (u (prefixSwap i.val z).1) (u (prefixSwap (i.val+1) z).1) ^ 2

/-- Under uniform summation over both endpoints, the intermediate vertex
    is uniform, and the full coordinate-line energies occur width(i) times. -/
theorem sum_jumpSq (u : Rect width → S) (i : Fin d) :
    ∑ z : Rect width × Rect width, jumpSq u i z ≤
      (width i : ℝ) * ((Fintype.card (Rect width) : ℝ) *
        ((width i : ℝ) * ∑ x : Rect width, edgeSq u i x)) := by
  let line (x : Rect width) := ∑ a, edgeSq u i (Function.update x i a)
  calc
    _ ≤ ∑ z : Rect width × Rect width, (width i : ℝ) * line (prefixSwap i.val z).1 := by
      apply Finset.sum_le_sum
      intro z _
      simpa [jumpSq, prefixSwap_step, line] using
        coordinate_dist_sq u i (prefixSwap i.val z).1 (z.2 i)
    _ = (width i : ℝ) * ∑ z : Rect width × Rect width, line (prefixSwap i.val z).1 :=
      (Finset.mul_sum ..).symm
    _ = (width i : ℝ) * ∑ z : Rect width × Rect width, line z.1 := by
      rw [(prefixSwap (width := width) i.val).sum_comp (fun z => line z.1)]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [show (∑ x, line x) = (width i : ℝ) * ∑ x, edgeSq u i x from sum_lines i (edgeSq u i)]

/-- The pair-distance version of block Poincaré: there is exactly one
    volume on the right, while the scale factor is the longest side squared. -/
theorem pair_poincare (u : Rect width → S) (L : ℕ) (hL : ∀ i, width i ≤ L) :
    (∑ z : Rect width × Rect width, dist (u z.1) (u z.2) ^ 2) ≤
      (Fintype.card (Rect width) : ℝ) * ((d : ℝ) * (L : ℝ)^2 * ∑ i, ∑ x, edgeSq u i x) := by
  have hpoint (z : Rect width × Rect width) : dist (u z.1) (u z.2) ^ 2 ≤
      (d : ℝ) * ∑ i, jumpSq u i z := by
    let f := fun k : ℕ => u (prefixSwap k z).1
    have hzero : (prefixSwap 0 z).1 = z.1 := by funext i; simp [prefixSwap]
    have hlast : (prefixSwap d z).1 = z.2 := by funext i; simp [prefixSwap]
    simpa [f, hzero, hlast, ← Fin.sum_univ_eq_sum_range, jumpSq] using path_dist_sq f d
  let V : ℝ := Fintype.card (Rect width)
  let E (i : Fin d) : ℝ := ∑ x, edgeSq u i x
  have hdir (i : Fin d) : (∑ z, jumpSq u i z) ≤ V * (L : ℝ)^2 * E i := by
    have hscale : ((width i : ℝ)^2) ≤ (L : ℝ)^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hL i) 2
    have hpos : 0 ≤ E i := Finset.sum_nonneg (fun x _ => sq_nonneg _)
    calc
      _ ≤ _ := sum_jumpSq u i
      _ = (width i : ℝ)^2 * (V * E i) := by dsimp [V,E]; ring
      _ ≤ (L : ℝ)^2 * (V * E i) :=
        mul_le_mul_of_nonneg_right hscale
          (mul_nonneg (by positivity) hpos)
      _ = _ := by ring
  calc
    _ ≤ ∑ z : Rect width × Rect width, (d : ℝ) * ∑ i, jumpSq u i z :=
      Finset.sum_le_sum (fun z _ => hpoint z)
    _ = (d : ℝ) * ∑ i, ∑ z, jumpSq u i z := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (d : ℝ) * ∑ i, V * (L : ℝ)^2 * E i := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hdir i)) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; dsimp [V,E]; ring

/-- If q minimizes the sum of squared arc distances, each spin value is
    a competitor. This removes one volume factor from the pair inequality. -/
theorem representative_poincare [Nonempty (Rect width)] (u : Rect width → S) (q : S)
    (hq : ∀ y : Rect width, (∑ x, dist (u x) q ^ 2) ≤ ∑ x, dist (u x) (u y) ^ 2)
    (L : ℕ) (hL : ∀ i, width i ≤ L) :
    (∑ x, dist (u x) q ^ 2) ≤ (d : ℝ) * (L : ℝ)^2 * ∑ i, ∑ x, edgeSq u i x := by
  have hV : 0 < (Fintype.card (Rect width) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (le_of_mul_le_mul_left _ hV)
  calc
    _ = ∑ _y : Rect width, ∑ x, dist (u x) q ^ 2 := by simp
    _ ≤ ∑ y, ∑ x, dist (u x) (u y) ^ 2 := Finset.sum_le_sum (fun y _ => hq y)
    _ = ∑ z : Rect width × Rect width, dist (u z.1) (u z.2) ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ ≤ _ := pair_poincare u L hL

end Rectangle
end RFHeisenberg.Block
