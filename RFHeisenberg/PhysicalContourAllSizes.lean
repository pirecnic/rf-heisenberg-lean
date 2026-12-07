import RFHeisenberg.PhysicalContourTail
import RFHeisenberg.PhysicalProjection
import RFHeisenberg.PhysicalTailSum

/-! Simultaneous optimized-energy control over all physical contour sizes (F.2). -/

namespace RFHeisenberg.Chaining

open MeasureTheory RFHeisenberg.Block
noncomputable section
open scoped Classical

def allSizesThreshold (d : ℕ) : ℝ := 32*Real.sqrt ((128*(6*d:ℝ))*contourEntropyFactor d)

def allSizesRate (d : ℕ) : ℝ := 1 / ((36*128*(6*d:ℝ))*(2*contourLastScaleCoeff d))

def allSizesPrefactor (d : ℕ) : ℝ := physicalTailPrefactor (1-contourRadiusExponent d)
  (allSizesRate d) (allSizesThreshold d) (2*(contourLastScaleCoeff d)^2)

private theorem coefficients_pos {d : ℕ} (hd : 3 ≤ d) :
    0 < 1-contourRadiusExponent d ∧ 0 < contourLastScaleCoeff d ∧
    0 < allSizesRate d ∧ 0 < allSizesThreshold d := by
  have hd0 : 0 < d := by omega
  have hd' : (0:ℝ) < d := by exact_mod_cast hd0
  have hk : 0 < contourCutoffFactor d := by unfold contourCutoffFactor; positivity
  have hk' : (0:ℝ) < contourCutoffFactor d := by exact_mod_cast hk
  have hb : 0 < contourLastScaleCoeff d := by unfold contourLastScaleCoeff; positivity
  have he : 0 < contourEntropyFactor d := by
    unfold contourEntropyFactor
    have hp := projectionEntropyCoeff_pos d
    positivity
  have hdim : (1:ℝ) < ((d-1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 < d-1)
  refine ⟨?_, hb, ?_, ?_⟩
  · unfold contourRadiusExponent
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hdim)
  · unfold allSizesRate; positivity
  · unfold allSizesThreshold; positivity

theorem allSizesConstants_pos {d : ℕ} (hd : 3 ≤ d) :
    0 < allSizesPrefactor d ∧ 0 < allSizesRate d / 2 ∧ 0 < allSizesThreshold d := by
  obtain ⟨hq,hb,hc,hu⟩ := coefficients_pos hd
  exact ⟨physicalTailPrefactor_pos hq hc hu (by positivity), by positivity, hu⟩

/-- A bad field admits some integer size `l+1` and some anchored coloring with
at most `K*(l+1)` supporting sites, whose energy change exceeds `U*(l+1)`. -/
def physicalAllSizesEvent {d N : ℕ} (C : Set (Config d N)) (J : ℝ)
    (cell : Site d N → LatticePoint d) (K : ℕ) (U : ℝ) : Set (Field d N) :=
  {g | ∃ l : ℕ, ∃ v : FiniteColoring d exteriorSymmetry,
    IsContourColoring (K*(l+1)) v ∧ U*((l:ℝ)+1) <
      |minimumEnergy C J g - mapMinimum C J (fun x => v.val (cell x)) g|}

theorem physical_contour_all_sizes {d N : ℕ} (hd : 3 ≤ d) {C : Set (Config d N)}
    (hC : IsCompact C) (hne : C.Nonempty) (J : ℝ) {t : ℝ} (ht : 0 < t)
    (cell : Site d N → LatticePoint d) (m : ℕ) (hm : 0 < m)
    (hocc : ∀ z, (Finset.univ.filter (fun x : Site d N => cell x = z)).card ≤ m)
    (K : ℕ) (hK : 1 ≤ K) (U : ℝ)
    (hU : allSizesThreshold d * (K:ℝ) * (t*Real.sqrt m) ≤ U) :
    squareFieldLaw (Site d N) t (physicalAllSizesEvent C J cell K U) ≤ ENNReal.ofReal
      (allSizesPrefactor d * Real.exp (-(allSizesRate d/2)*(U/((K:ℝ)*(t*Real.sqrt m)))^2)) := by
  have hk : (K:ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hsub : physicalAllSizesEvent C J cell K U ⊆
      ⋃ l : ℕ, contourFieldEvent C J cell (K*(l+1)) (U/K) := by
    rintro g ⟨l,v,hv,hg⟩
    apply Set.mem_iUnion.mpr
    refine ⟨l,v,hv,?_⟩
    rw [show (U/K)*((K*(l+1):ℕ):ℝ) = U*((l:ℝ)+1) by push_cast; field_simp]
    exact hg
  obtain ⟨hq,hb,hc,hu⟩ := coefficients_pos hd
  apply (measure_mono hsub).trans
  apply physical_simultaneous_tail (squareFieldLaw (Site d N) t) (contourFieldEvent C J cell)
    K hq hc hu (by positivity) (by positivity) hK hU
  intro n hn u hth
  have ht' := physical_contour_tail hd hC hne J ht cell m hm hocc n (by omega) u hth
  convert ht' using 1
  congr 3
  unfold allSizesRate
  ring

theorem regular_physical_contour_all_sizes {d N : ℕ} (hd : 3 ≤ d)
    {C : Set (Config d N)} (hC : IsCompact C) (hne : C.Nonempty)
    (J : ℝ) {t : ℝ} (ht : 0 < t) (ell : ℕ) (hell : 0 < ell) (o : Grid d)
    (K : ℕ) (hK : 1 ≤ K) (U : ℝ)
    (hU : allSizesThreshold d * (K:ℝ) * (t*Real.sqrt (ell^d:ℕ)) ≤ U) :
    squareFieldLaw (Site d N) t (physicalAllSizesEvent C J (physicalCell ell o) K U) ≤ ENNReal.ofReal
      (allSizesPrefactor d * Real.exp
        (-(allSizesRate d/2)*(U/((K:ℝ)*(t*Real.sqrt (ell^d:ℕ))))^2)) :=
  physical_contour_all_sizes hd hC hne J ht _ _ (pow_pos hell _) (physicalCell_occupancy ell hell o)
    K hK U hU

end
end RFHeisenberg.Chaining
