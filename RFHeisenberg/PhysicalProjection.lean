import RFHeisenberg.ContourLinks
import RFHeisenberg.ProjectionChanges

/-! # Physical cells and the disagreement bound for actual field maps

A site of the pinned box has coordinates `1+xᵢ`. Regular cells start at the
physical origin `(1,…,1)`. A translated coarse origin changes cell indices
so the observed block can have index zero. A separate result applies to
rectangles of varying widths by using their lower corners.
-/

namespace RFHeisenberg.Chaining
open RFHeisenberg.Block
noncomputable section
open scoped Classical

variable {d N : ℕ}

/-- Lattice displacement of a microscopic site from the first box corner. -/
def boxDisplacement (x : Site d N) : Grid d := fun i => (x i).val

theorem boxDisplacement_injective : Function.Injective (boxDisplacement (d := d) (N := N)) := by
  intro x y h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  change ((x i).val : ℤ) = ((y i).val : ℤ) at hi
  exact_mod_cast hi

/-- Regular physical boxes, truncated at the physical boundary. `o` is the
owner of the observation point in the original indexing. -/
def physicalCell (ell : ℕ) (o : Grid d) (x : Site d N) : Grid d :=
  ownerCell ell (boxDisplacement x) - o

theorem physicalCell_occupancy (ell : ℕ) (hell : 0 < ell) (o z : Grid d) :
    (Finset.univ.filter (fun x : Site d N => physicalCell ell o x = z)).card ≤ ell^d := by
  let F := Finset.univ.filter (fun x : Site d N => physicalCell ell o x = z)
  let enc (x : F) := cellRemainder hell (boxDisplacement x.val)
  have hinj : Function.Injective enc := by
    intro x y h
    have hcell (w : F) : ownerCell ell (boxDisplacement w.val) - o = z :=
      (Finset.mem_filter.mp w.property).2
    have he := sub_left_inj.mp ((hcell x).trans (hcell y).symm)
    apply Subtype.ext
    apply boxDisplacement_injective
    rw [← placed_owner_remainder hell (boxDisplacement x.val)]
    change placed (w := fun _ => ell) ell (ownerCell ell (boxDisplacement x.val)) (enc x) = _
    rw [he,h]
    exact placed_owner_remainder hell (boxDisplacement y.val)
  change F.card ≤ ell ^ d
  rw [← Fintype.card_coe F]
  simpa only [Cube, Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective enc hinj

/-- For side lengths between `w` and `2w`, this lemma uses `ell = 2w`.
Each assigned site lies in the half-open ell-cube at its cell's lower
corner. It applies equally to incomplete cells on the exterior boundary. -/
theorem rectangularCell_occupancy (ell : ℕ) (hell : 0 < ell)
    (cell : Site d N → Grid d) (lo : Grid d → Grid d)
    (hle : ∀ x i, lo (cell x) i ≤ boxDisplacement x i)
    (hlt : ∀ x i, boxDisplacement x i < lo (cell x) i + (ell : ℤ)) (z : Grid d) :
    (Finset.univ.filter (fun x : Site d N => cell x = z)).card ≤ ell^d := by
  let F := Finset.univ.filter (fun x : Site d N => cell x = z)
  let off (x : F) := boxDisplacement x.val - lo z
  let enc (x : F) := cellRemainder hell (off x)
  have ho (x : F) : ownerCell ell (off x) = 0 := by
    funext i
    have he : cell x.val = z := (Finset.mem_filter.mp x.property).2
    have h₁ := hle x.val i
    have h₂ := hlt x.val i
    rw [he] at h₁ h₂
    apply Int.ediv_eq_zero_of_lt
    · exact sub_nonneg.mpr h₁
    · change boxDisplacement x.val i - lo z i < (ell : ℤ)
      omega
  have hinj : Function.Injective enc := by
    intro x y h
    have hx := placed_owner_remainder hell (off x)
    have hy := placed_owner_remainder hell (off y)
    change placed (w := fun _ => ell) ell _ (enc x) = off x at hx
    change placed (w := fun _ => ell) ell _ (enc y) = off y at hy
    rw [ho x,h] at hx
    rw [ho y] at hy
    exact Subtype.ext (boxDisplacement_injective (sub_left_inj.mp (hx.symm.trans hy)))
  change F.card ≤ ell ^ d
  rw [← Fintype.card_coe F]
  simpa only [Cube, Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective enc hinj

@[simp] theorem physical_fieldColor_card : Fintype.card FieldColor = 8 := by
  simp [FieldColor, Fintype.card_perm]

/-- The Hamming hypothesis of optimized-energy chaining at two successive
dyadic projections. The support can contain arbitrarily large holes. -/
theorem evaluatedProjection_microscopic_budget {n : ℕ} {ext : FieldColor}
    (u : FiniteColoring d ext) (hu : IsContourColoring n u)
    (cell : Site d N → Grid d) (m : ℕ)
    (hocc : ∀ z, (Finset.univ.filter (fun x : Site d N => cell x = z)).card ≤ m) (j : ℕ) :
    (differingSites (evaluatedProjection cell u j) (evaluatedProjection cell u (j+1))).card ≤
      (6*d*m)*n*2^j := by
  obtain ⟨S,hs,_,_,hbond⟩ := hu
  have hb := (supported_boundary_count u S hbond).trans (Nat.mul_le_mul_left _ hs)
  have h := microscopic_dyadic_disagreement_card u (by positivity : 0 < 2^j) cell m hocc
  have he : 2^(j+1) = 2*(2:ℕ)^j := by rw [pow_succ, Nat.mul_comm]
  change (Finset.univ.filter (fun x : Site d N =>
    projectedColor u.val (2^j) (ownerCell (2^j) (cell x)) ≠
    projectedColor u.val (2^(j+1)) (ownerCell (2^(j+1)) (cell x)))).card ≤ _
  rw [he]
  calc
    _ ≤ _ := h
    _ ≤ m*(3*2^j*(2*d*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
    _ = _ := by ring

/-- Actual physical sites of a fixed box, with at most ell^d inputs in a cell. -/
theorem physical_projection_disagreement {n : ℕ} {ext : FieldColor} (u : FiniteColoring d ext)
    (hu : IsContourColoring n u) (ell : ℕ) (hell : 0 < ell) (o : Grid d) (j : ℕ) :
    (differingSites (evaluatedProjection (physicalCell (N := N) ell o) u j)
      (evaluatedProjection (physicalCell ell o) u (j+1))).card ≤ (6*d*ell^d)*n*2^j :=
  evaluatedProjection_microscopic_budget u hu _ _ (physicalCell_occupancy ell hell o) j

end
end RFHeisenberg.Chaining
