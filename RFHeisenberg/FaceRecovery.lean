import RFHeisenberg.FaceOverlap

/-! # Recovery of a finite-support coloring from its decorated faces

The code records each positive bond on which the color changes, together with
its two endpoint colors in order. In positive dimension, an alleged last
disagreement along an axis must agree with its neighbor's reconstruction.
-/

namespace RFHeisenberg.Block

variable {d : ℕ} {C : Type*}

/-- Colors away from a finite set of lattice points equal the fixed exterior color. -/
def FiniteColoring (d : ℕ) {C : Type*} (exterior : C) :=
  {u : LatticePoint d → C // {x | u x ≠ exterior}.Finite}

/-- A changed positive bond and its ordered pair of colors. -/
def decoratedFaces (u : LatticePoint d → C) : Set (LatticeBond d × (C × C)) :=
  {p | u p.1.1 ≠ u (bondTip p.1) ∧ p.2 = (u p.1.1, u (bondTip p.1))}

private theorem recover_at_bond {u v : LatticePoint d → C} (f : LatticeBond d)
    (hc : decoratedFaces u = decoratedFaces v) (ht : u (bondTip f) = v (bondTip f)) :
    u f.1 = v f.1 := by
  have changed {a b : LatticePoint d → C} (hab : decoratedFaces a = decoratedFaces b)
      (h : a f.1 ≠ a (bondTip f)) : a f.1 = b f.1 := by
    have hm : (f, (a f.1, a (bondTip f))) ∈ decoratedFaces a := ⟨h, rfl⟩
    rw [hab] at hm
    exact congrArg Prod.fst hm.2
  by_cases hu : u f.1 = u (bondTip f)
  · by_cases hv : v f.1 = v (bondTip f)
    · exact hu.trans (ht.trans hv.symm)
    · exact (changed hc.symm hv).symm
  · exact changed hc hu

/-- If the two fields disagree at only finitely many sites, identical decorated
face sets determine them everywhere. One axis suffices for reconstruction. -/
theorem eq_of_decoratedFaces_eq (i : Fin d) {u v : LatticePoint d → C}
    (hfin : {x | u x ≠ v x}.Finite) (hc : decoratedFaces u = decoratedFaces v) : u = v := by
  classical
  by_contra hne
  obtain ⟨z, hz⟩ : ∃ z, u z ≠ v z := Function.ne_iff.mp hne
  let s := hfin.toFinset
  have hmem (x : LatticePoint d) : x ∈ s ↔ u x ≠ v x := hfin.mem_toFinset
  obtain ⟨x, hx, hmax⟩ := s.exists_max_image (fun y => y i) ⟨z, (hmem z).mpr hz⟩
  apply (hmem x).mp hx (recover_at_bond (x, i) hc ?_)
  by_contra ht
  have hle := hmax _ ((hmem _).mpr ht)
  simp [bondTip_apply] at hle

/-- Every changed bond is either outgoing or incoming at a non-exterior site.
This proves finiteness even when the set of colors is infinite. -/
theorem decoratedFaces_finite {exterior : C} (u : FiniteColoring d exterior) :
    (decoratedFaces u.val).Finite := by
  let star : Set (LatticeBond d) := {x | u.val x ≠ exterior} ×ˢ Set.univ
  let previous (f : LatticeBond d) : LatticeBond d := (f.1 - axisStep f.2, f.2)
  have hs : star.Finite := u.property.prod Set.finite_univ
  have hfaces := hs.union (hs.image previous)
  apply (hfaces.image (fun f => (f, (u.val f.1, u.val (bondTip f))))).subset
  rintro ⟨f, colors⟩ ⟨hchange, hcolors⟩
  refine ⟨f, ?_, Prod.ext rfl hcolors.symm⟩
  by_cases h : u.val f.1 = exterior
  · right
    have ht : u.val (bondTip f) ≠ exterior := fun he => hchange (h.trans he.symm)
    exact ⟨(bondTip f, f.2), ⟨ht, Set.mem_univ _⟩, by simp [previous, bondTip]⟩
  · exact Or.inl ⟨h, Set.mem_univ _⟩

/-- The finite code consists exactly of the decorated changed faces. -/
noncomputable def decoratedFaceCode {exterior : C} (u : FiniteColoring d exterior) :
    Finset (LatticeBond d × (C × C)) := (decoratedFaces_finite u).toFinset

@[simp] theorem coe_decoratedFaceCode {exterior : C} (u : FiniteColoring d exterior) :
    (decoratedFaceCode u : Set (LatticeBond d × (C × C))) = decoratedFaces u.val :=
  (decoratedFaces_finite u).coe_toFinset

/-- No two distinct finite-support colorings with the same exterior color
share the same decorated face code in dimension at least one. -/
theorem decoratedFaceCode_injective (hd : 0 < d) (exterior : C) :
    Function.Injective (decoratedFaceCode (d := d) (exterior := exterior)) := by
  intro u v h
  apply Subtype.ext
  apply eq_of_decoratedFaces_eq ⟨0, hd⟩
  · apply (u.property.union v.property).subset
    intro x hx
    by_cases hu : u.val x = exterior
    · exact Or.inr (fun hv => hx (hu.trans hv.symm))
    · exact Or.inl hu
  · simpa only [coe_decoratedFaceCode] using congrArg Finset.toSet h

end RFHeisenberg.Block
