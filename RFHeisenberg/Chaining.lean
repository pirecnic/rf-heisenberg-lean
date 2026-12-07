import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Tactic

/-! # Finite chains of contour projections in (F.1)

Each level only pays for the distinct links in its projection image. The
random variables at all levels can depend on the same field sample.
-/

namespace RFHeisenberg.Chaining
open MeasureTheory Set
open scoped ENNReal BigOperators

theorem endpoint_le_sum (x : ℕ → ℝ) (n : ℕ) :
    |x n - x 0| ≤ ∑ j ∈ Finset.range n, |x (j+1) - x j| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc
      _ = |(x n - x 0) + (x (n+1) - x n)| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add_right ih _)

/-- Bounds for one link, multiplied by the number of distinct links, bound
the event that any chain exceeds its entire threshold budget. -/
theorem measure_endpoint_event_le {Ω S I : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : S → Ω → ℝ) (π : I → ℕ → S) (n : ℕ) (links : ℕ → Finset (S × S))
    (cost : ℕ → ℝ) (tail : ℕ → ℝ≥0∞)
    (hlink : ∀ i j, j < n → (π i j, π i (j+1)) ∈ links j)
    (htail : ∀ j < n, ∀ e ∈ links j, μ {ω | cost j < |X e.2 ω - X e.1 ω|} ≤ tail j) :
    μ {ω | ∃ i, (∑ j ∈ Finset.range n, cost j) < |X (π i n) ω - X (π i 0) ω|} ≤
      ∑ j ∈ Finset.range n, (links j).card • tail j := by
  classical
  let bad (j : ℕ) (e : S × S) := {ω | cost j < |X e.2 ω - X e.1 ω|}
  let layer (j : ℕ) := ⋃ e ∈ links j, bad j e
  have contained : {ω | ∃ i, (∑ j ∈ Finset.range n, cost j) < |X (π i n) ω - X (π i 0) ω|} ⊆
      ⋃ j ∈ Finset.range n, layer j := by
    rintro ω ⟨i, hi⟩
    by_contra h
    have hstep (j : ℕ) (hj : j ∈ Finset.range n) : |X (π i (j+1)) ω - X (π i j) ω| ≤ cost j := by
      apply le_of_not_gt
      intro he
      exact h (mem_iUnion₂.mpr ⟨j, hj, mem_iUnion₂.mpr
        ⟨(π i j, π i (j+1)), hlink i j (Finset.mem_range.mp hj), he⟩⟩)
    exact (not_lt_of_ge ((endpoint_le_sum (fun j => X (π i j) ω) n).trans
      (Finset.sum_le_sum hstep))) hi
  refine (measure_mono contained).trans ((measure_biUnion_finset_le _ _).trans ?_)
  apply Finset.sum_le_sum
  intro j hj
  calc
    μ (layer j) ≤ ∑ e ∈ links j, μ (bad j e) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _e ∈ links j, tail j := Finset.sum_le_sum (htail j (Finset.mem_range.mp hj))
    _ = _ := by simp

end RFHeisenberg.Chaining
