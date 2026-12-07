import RFHeisenberg.Chaining
import RFHeisenberg.DyadicBudget
import RFHeisenberg.FieldTail

/-! # Chaining the optimized physical energy over projected field transformations

The two geometric inputs concern a deterministic family of label maps:
the number of distinct successive projection pairs and the number of
microscopic sites at which each pair differs. The probability estimate uses
the actual two-coordinate uniform fields on the pinned box.
-/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace RFHeisenberg.Chaining
noncomputable section

abbrev FieldColor := Equiv.Perm (Fin 2) × (Fin 2 → Bool)
abbrev FieldMap (d N : ℕ) := Site d N → FieldColor

def identityFieldMap {d N : ℕ} : FieldMap d N := fun _ => (Equiv.refl _, fun _ => false)

def mapMinimum {d N : ℕ} (C : Set (Config d N)) (J : ℝ) (m : FieldMap d N) (g : Field d N) : ℝ :=
  minimumEnergy C J (fun x => signedAxisMap (m x).1 (m x).2 (g x))

theorem mapMinimum_identity {d N : ℕ} (C : Set (Config d N)) (J : ℝ) (g : Field d N) :
    mapMinimum C J identityFieldMap g = minimumEnergy C J g := by
  unfold mapMinimum
  congr 1

/-- The microscopic Hamming disagreement set of two transformation maps. -/
def differingSites {d N : ℕ} (a b : FieldMap d N) : Finset (Site d N) := by
  classical
  exact Finset.univ.filter (fun x => a x ≠ b x)

/-- Image of all pairs of successive projections at a single level, counted
once per distinct pair. The index type may contain repeated trajectories. -/
def projectionLinks {S I : Type*} [Fintype I] (π : I → ℕ → S) (j : ℕ) : Finset (S × S) := by
  classical
  exact Finset.univ.image (fun i => (π i j, π i (j+1)))

theorem mem_projectionLinks {S I : Type*} [Fintype I] (π : I → ℕ → S) (j : ℕ) (e : S × S) :
    e ∈ projectionLinks π j ↔ ∃ i, (π i j, π i (j+1)) = e := by
  classical
  simp [projectionLinks]

/-- Fixed-box chaining with the geometric count and Hamming bounds made
explicit. The entropy includes the factor two in the absolute tail.
`L` is the last dyadic level and `v = 128 * h * t^2` incorporates the
microscopic site budget `h*n*2^j` at each adjacent pair. -/
theorem optimized_projection_chaining {d N : ℕ} (hd : 3 ≤ d)
    {C : Set (Config d N)} (hC : IsCompact C) (hne : C.Nonempty) (J : ℝ)
    {t : ℝ} (ht : 0 < t) {I : Type*} [Fintype I] (π : I → ℕ → FieldMap d N)
    (L : ℕ) (hend : ∀ i, π i L = identityFieldMap)
    (A u n h : ℝ) (hA : 0 ≤ A) (hu : 32*A ≤ u) (hn : 0 < n) (hh : 0 < h)
    (hsize : ∀ j < L, ∀ e ∈ projectionLinks π j,
      ((differingSites e.1 e.2).card : ℝ) ≤ h*n*2^j)
    (hcount : ∀ j < L, 2*((projectionLinks π j).card : ℝ) ≤
      Real.exp (A^2*n*((j : ℝ)+1)/((128*h*t^2)*(2:ℝ)^(j*(d-1))))) :
    squareFieldLaw (Site d N) t {g | ∃ i, u*n <
       |minimumEnergy C J g - mapMinimum C J (π i 0) g|} ≤
      ENNReal.ofReal ((L : ℝ)*Real.exp (-(u/6)^2*n/((128*h*t^2)*2^L))) := by
  classical
  let v := 128*h*t^2
  have hv : 0 < v := by dsimp [v]; positivity
  have hu' : 0 ≤ u := by linarith
  let cost (j : ℕ) := A*n*Real.sqrt (((j : ℝ)+1)/(2:ℝ)^(j*(d-2))) +
    (u*n/6)*Real.sqrt ((2:ℝ)^j/2^L)
  let tail (j : ℕ) := 2 * Real.exp (-(cost j)^2/(v*n*2^j))
  let H (j : ℕ) := A^2*n*((j : ℝ)+1)/(v*(2:ℝ)^(j*(d-1)))
  let q := Real.exp (-(u/6)^2*n/(v*2^L))
  have htail (j : ℕ) (hj : j < L) (e : FieldMap d N × FieldMap d N)
      (he : e ∈ projectionLinks π j) :
      squareFieldLaw (Site d N) t {g | cost j < |mapMinimum C J e.2 g - mapMinimum C J e.1 g|} ≤
          ENNReal.ofReal (tail j) := by
    let D := differingSites e.1 e.2
    have agree (x : Site d N) (hx : x ∉ D) : e.2 x = e.1 x := by
      simpa [D, differingSites, eq_comm] using hx
    have hy : 0 ≤ cost j := by dsimp [cost]; positivity
    have ht' := minimumEnergy_fieldMap_increment_tail hC hne J ht D
      (fun x => (e.2 x).1) (fun x => (e.1 x).1) (fun x => (e.2 x).2) (fun x => (e.1 x).2)
      (fun x hx => congrArg Prod.fst (agree x hx)) (fun x hx => congrArg Prod.snd (agree x hx))
      (h*n*2^j) (cost j) (by positivity) (hsize j hj e he) hy
    simpa only [mapMinimum, tail, v, show 128*(h*n*2^j)*t^2 = (128*h*t^2)*n*2^j by ring]
      using ht'
  have hpass := measure_endpoint_event_le (squareFieldLaw (Site d N) t) (mapMinimum C J) π L
    (projectionLinks π) cost (fun j => ENNReal.ofReal (tail j))
    (fun i j _ => by simp only [projectionLinks, Finset.mem_image, Finset.mem_univ, true_and];
                     exact ⟨i, rfl⟩) htail
  have hbudget : ∑ j ∈ Finset.range L, cost j ≤ u*n :=
    total_threshold_budget d L hd A u n hA hn.le hu
  have hevent : {g | ∃ i, u*n < |minimumEnergy C J g - mapMinimum C J (π i 0) g|} ⊆
      {g | ∃ i, (∑ j ∈ Finset.range L, cost j) < |mapMinimum C J (π i L) g - mapMinimum C J (π i 0) g|} := by
    rintro g ⟨i, hi⟩
    exact ⟨i, by rw [hend i, mapMinimum_identity]; exact hbudget.trans_lt hi⟩
  have hlevel (j : ℕ) (hj : j < L) : (projectionLinks π j).card • ENNReal.ofReal (tail j) ≤
      ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (2*((projectionLinks π j).card : ℝ)) * Real.exp (-(cost j)^2/(v*n*2^j)) := by dsimp [tail]; ring
      _ ≤ Real.exp (H j) * Real.exp (-(cost j)^2/(v*n*2^j)) :=
        mul_le_mul_of_nonneg_right (hcount j hj) (Real.exp_pos _).le
      _ = Real.exp (H j - (cost j)^2/(v*n*2^j)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ q := entropy_paid_layer_probability d j L hd A u n v (H j) hA hu' hn hv le_rfl
  refine ((measure_mono hevent).trans hpass).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range L, ENNReal.ofReal q :=
      Finset.sum_le_sum (fun j hj => hlevel j (Finset.mem_range.mp hj))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]

end
end RFHeisenberg.Chaining
