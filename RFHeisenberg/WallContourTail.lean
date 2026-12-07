import RFHeisenberg.WallPartition
import RFHeisenberg.PhysicalContourAllSizes

/-! Applying (F.2) to the same nonuniform end blocks as the deterministic
wall estimate. The coarse origin is the observation block. -/

namespace RFHeisenberg.Wall
open RFHeisenberg.Block RFHeisenberg.Chaining
noncomputable section
variable {d N w : ℕ}

def translatedCell (hw : 0 < w) (hN : w ≤ N) (o : Cell d N w) (x : Site d N) : Grid d :=
  fun i => ((owner hw hN (x i)).val:ℤ) - (o i).val

theorem translatedCell_occupancy (hw : 0 < w) (hN : w ≤ N) (o : Cell d N w) (z : Grid d) :
    (Finset.univ.filter (fun x => translatedCell hw hN o x = z)).card ≤ (2*w)^d := by
  let lo (b : Grid d) (i : Fin d) := (b i + (o i).val) * (w:ℤ)
  apply rectangularCell_occupancy (2*w) (by omega) (translatedCell hw hN o) lo _ _ z
  · intro x i
    have h := owner_start_le hw hN (x i)
    simpa only [lo,translatedCell,sub_add_cancel,boxDisplacement] using
      (show ((owner hw hN (x i)).val:ℤ)*w ≤ (x i).val by exact_mod_cast h)
  · intro x i
    have h := lt_owner_end hw hN (x i)
    have hwidth := (width_bounds hw (owner hw hN (x i))).2
    simp only [lo, translatedCell, sub_add_cancel, boxDisplacement]
    exact_mod_cast (show (x i).val < (owner hw hN (x i)).val*w + 2*w by omega)

/-- Uniform in the physical box, its remainder modulo the wall width and
the position of the observation block, including blocks meeting the pins. -/
theorem wall_contour_all_sizes (hd : 3 ≤ d) (hw : 0 < w) (hN : w ≤ N)
    (o : Cell d N w) (J : ℝ) {t : ℝ} (ht : 0 < t) (K : ℕ) (hK : 1 ≤ K) (U : ℝ)
    (hU : allSizesThreshold d * (K:ℝ) * (t*Real.sqrt ((2*w)^d:ℕ)) ≤ U) :
    squareFieldLaw (Site d N) t (physicalAllSizesEvent Set.univ J (translatedCell hw hN o) K U) ≤
      ENNReal.ofReal (allSizesPrefactor d * Real.exp
        (-(allSizesRate d/2)*(U/((K:ℝ)*(t*Real.sqrt ((2*w)^d:ℕ))))^2)) := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  letI : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2*Real.pi)))
  exact physical_contour_all_sizes hd isCompact_univ Set.univ_nonempty J ht _ _
    (pow_pos (by omega) _) (translatedCell_occupancy hw hN o) K hK U hU

end
end RFHeisenberg.Wall
