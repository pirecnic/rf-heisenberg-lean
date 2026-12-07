import RFHeisenberg.LocalFieldAnimals
import RFHeisenberg.RectangularCollarGeometry

/-! The range of local field dependence in units of the wall block width. -/

namespace RFHeisenberg.Collar
open Seed Chaining KilledWalk MeasureTheory
noncomputable section
variable {d N w : ℕ}

/-- All microscopic coordinates owned by a cell within `k` coarse steps
of the given cell, with the actual rectangular end blocks. -/
def rectMarkReads (hw : 0 < w) (hN : w ≤ N) (v : Cell d) (k : ℕ) :
    Finset (Site d N) :=
  Finset.univ.filter (fun y => rectOwner hw hN y ∈ cube v k)

/-- A microscopic radius at most `k*w` is covered by `k` coarse layers. -/
theorem mem_rectMarkReads_of_responseRadius (hw : 0 < w) (hN : w ≤ N)
    {x y : Site d N} {r k : ℕ} (hxy : responseRadius x y ≤ r) (hr : r ≤ k*w) :
    y ∈ rectMarkReads hw hN (rectOwner hw hN x) k := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, rectOwner_near hw hN y x k ?_⟩
  intro i
  have h := (Finset.le_sup (s := Finset.univ)
    (f := fun j => ((gridSite y - gridSite x) j).natAbs) (Finset.mem_univ i)).trans (hxy.trans hr)
  change (gridSite y i - gridSite x i).natAbs ≤ k*w at h
  have hc : (↑(gridSite y i - gridSite x i).natAbs : ℤ) ≤ (k : ℤ)*w := by exact_mod_cast h
  simpa using hc

/-- Reads from separated coarse cells see disjoint physical sites. This
gives finite-range independence with `R=2*k`, independent of the box and
wall widths and of the number of sites in the terminal blocks. -/
theorem rectMarkReads_rangeIndependent (hw : 0 < w) (hN : w ≤ N) (k : ℕ)
    (f : (v : Cell d) → (rectMarkReads hw hN v k → Fin 2 → ℝ) → ℝ)
    (hf : ∀ v, Measurable (f v)) {t : ℝ} (ht : 0 < t) :
    RangeIndependent (squareFieldLaw (Site d N) t)
      (fun v g => f v (fun y => g y.val)) (2*k) := by
  intro L hsep
  apply iIndepFun_disjoint_field_reads (fun v : L => rectMarkReads hw hN v.val k)
    _ (fun v => f v.val) (fun v => hf v.val) ht
  intro a b hab
  apply Finset.disjoint_left.mpr
  intro y ha hb
  obtain ⟨i, hi⟩ := hsep a a.property b b.property (fun e => hab (Subtype.ext e))
  have h₁ := (mem_cube ..).mp (Finset.mem_filter.mp ha).2 i
  have h₂ := (mem_cube ..).mp (Finset.mem_filter.mp hb).2 i
  omega

/-- For a mark already defined on the full field, it suffices to verify
samplewise invariance under changes outside the stated read set. Its
factorization through the restriction follows by extending by zero. -/
theorem rectMark_rangeIndependent_of_local (hw : 0 < w) (hN : w ≤ N) (k : ℕ)
    (Z : Cell d → Field d N → ℝ) (hm : ∀ v, Measurable (Z v))
    (hlocal : ∀ v g g', (∀ y ∈ rectMarkReads hw hN v k, g y = g' y) → Z v g = Z v g')
    {t : ℝ} (ht : 0 < t) : RangeIndependent (squareFieldLaw (Site d N) t) Z (2*k) := by
  classical
  let S (v : Cell d) := rectMarkReads hw hN v k
  let extend (v : Cell d) (s : S v → Fin 2 → ℝ) : Field d N :=
    fun y => if hy : y ∈ S v then s ⟨y, hy⟩ else 0
  have hext (v : Cell d) : Measurable (extend v) := by
    refine measurable_pi_lambda _ (fun y => ?_)
    by_cases hy : y ∈ S v
    · simpa only [extend, dif_pos hy] using (measurable_pi_apply (⟨y, hy⟩ : S v))
    · simp only [extend, dif_neg hy]
      exact measurable_const
  have heq : (fun v (g : Field d N) => Z v (extend v (fun (y : S v) => g y.val))) = Z := by
    funext v g
    apply hlocal
    intro y hy
    simp [extend, show y ∈ S v from hy]
  have h := rectMarkReads_rangeIndependent hw hN k (fun v s => Z v (extend v s))
    (fun v => (hm v).comp (hext v)) ht
  rwa [heq] at h

end
end RFHeisenberg.Collar
