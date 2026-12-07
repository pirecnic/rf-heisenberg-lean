import RFHeisenberg.ContourGeometry

/-! # The first and last modal projections in the contour chain

A unit cube contains just its basepoint. At a scale where even one changed
face would exceed the support budget, a positive-dimensional projected map
has no changed faces and hence agrees everywhere with its exterior color.
-/

namespace RFHeisenberg.Block

variable {d s n : ℕ} {C : Type*} [Fintype C] [Nonempty C] [DecidableEq C] {ext : C}

@[simp] theorem projectedColor_one (u : Grid d → C) (z : Grid d) :
    projectedColor u 1 z = u z := by
  have hcube : cubeColor u 1 z = fun _ => u z := by
    funext x
    apply congrArg u
    funext j
    simp [placed]
  unfold projectedColor
  rw [hcube]
  by_contra h
  have hm := modalLabel_max (fun _ : Cube d 1 => u z) (u z)
  simp [frequency, Ne.symm h] at hm

@[simp] theorem ownerCell_one (z : Grid d) : ownerCell 1 z = z := by
  funext j
  simp [ownerCell]

/-- The finest projected map is the input finite coloring itself. -/
@[simp] theorem projectedMap_one (u : FiniteColoring d ext) : projectedMap u 1 (by decide) = u :=
  Subtype.ext (funext (projectedColor_one u.val))

/-- Once the scale exceeds the fine support's face budget, every coarse cell
has the exterior color. Pulling this map back by `ownerCell` therefore also
gives the exterior color at every physical site. -/
theorem projectedMap_eq_exterior_of_scale (u : FiniteColoring d ext)
    (S : Finset (Grid d)) (hd : 0 < d) (hs : 0 < s) (hn : S.card ≤ n)
    (hS : ∀ e ∈ discordantBonds u, e.1 ∈ S ∨ bondTip e ∈ S)
    (hscale : 8 * Fintype.card C * d^2 * n < s^(d-1)) :
    (projectedMap u s hs).val = fun _ => ext := by
  let v := projectedMap u s hs
  have hfine := (supported_boundary_count u S hS).trans (Nat.mul_le_mul_left _ hn)
  have hbound : (discordantBonds v).card * s^(d-1) ≤ 8 * Fintype.card C * d^2 * n := by
    have h := projected_boundary_bound u hs
    have hnat : (discordantBonds v).card * s^(d-1) ≤
        4 * Fintype.card C * d * (discordantBonds u).card := by exact_mod_cast h
    calc
      _ ≤ _ := hnat
      _ ≤ 4 * Fintype.card C * d * (2*d*n) := Nat.mul_le_mul_left _ hfine
      _ = _ := by ring
  have hnone (e : LatticeBond d) : e ∉ discordantBonds v := by
    intro he
    have hpos : 0 < (discordantBonds v).card := Finset.card_pos.mpr ⟨e,he⟩
    have hle : 1 * s^(d-1) ≤ (discordantBonds v).card * s^(d-1) := Nat.mul_le_mul_right _ hpos
    omega
  apply eq_of_decoratedFaces_eq ⟨0,hd⟩ v.property
  ext face
  constructor
  · intro hf
    exact (hnone face.1 ((mem_discordantBonds v face.1).mpr hf.1)).elim
  · exact fun hf => (hf.1 rfl).elim

end RFHeisenberg.Block
