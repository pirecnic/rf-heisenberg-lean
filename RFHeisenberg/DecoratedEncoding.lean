import RFHeisenberg.EntropyEncoding
import RFHeisenberg.FaceRecovery

/-! # Fixed-length enumeration of decorated coarse faces in (F.5)

The basepoints of the enumerated faces are visited starting at the origin.
Their signed increments determine all basepoints, while the axis and ordered
pair of colors determine the remaining information at each visit.
-/

namespace RFHeisenberg.Chaining

open RFHeisenberg.Block

variable {d q T : ℕ} {C : Type*}

abbrev FaceEnumeration (d q : ℕ) (C : Type*) := Fin q → LatticeBond d × (C × C)

/-- Consecutive displacements of an ordered sequence, with an extra origin
prepended so that the displacement to the first point is counted. -/
def tourIncrement (p : Fin q → LatticePoint d) (j : Fin q) : LatticePoint d :=
  Fin.cons (α := fun _ => LatticePoint d) 0 p j.succ -
    Fin.cons (α := fun _ => LatticePoint d) 0 p j.castSucc

/-- Total lattice ℓ¹ length from the origin through the face basepoints. -/
def faceTourLength (v : FaceEnumeration d q C) : ℕ :=
  ∑ j, ∑ i, (tourIncrement (fun j => (v j).1.1) j i).natAbs

private theorem tourIncrement_injective :
    Function.Injective (tourIncrement (d := d) (q := q)) := by
  intro p r h
  have hpath (j : Fin (q+1)) : Fin.cons (α := fun _ => LatticePoint d) 0 p j =
      Fin.cons (α := fun _ => LatticePoint d) 0 r j := by
    induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      have hj := congrFun h j
      unfold tourIncrement at hj
      rw [ih] at hj
      funext i
      exact sub_left_inj.mp (congrFun hj i)
  funext j
  simpa using hpath j.succ

private def tourSteps (v : FaceEnumeration d q C) (hv : faceTourLength v ≤ T) :
    SignedStepVector (d*q) T := by
  let delta (s : Fin d × Fin q) := tourIncrement (fun j => (v j).1.1) s.2 s.1
  refine ⟨fun h => delta (finProdFinEquiv.symm h), ?_⟩
  calc
    _ = ∑ s : Fin d × Fin q, (delta s).natAbs :=
      finProdFinEquiv.symm.sum_comp (fun s => (delta s).natAbs)
    _ = faceTourLength v := by rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
    _ ≤ T := hv

private def tourCode (v : {v : FaceEnumeration d q C // faceTourLength v ≤ T}) :
    (Fin q → Fin d × (C × C)) × SignedStepVector (d*q) T :=
  (fun j => ((v.val j).1.2, (v.val j).2), tourSteps v.val v.property)

private theorem tourCode_injective :
    Function.Injective (tourCode (d := d) (q := q) (T := T) (C := C)) := by
  intro v w h
  have hlabels := congrArg Prod.fst h
  have hsteps := congrArg (fun z : (Fin q → Fin d × (C × C)) × SignedStepVector (d*q) T =>
    z.2.val) h
  have hpos : (fun j => (v.val j).1.1) = (fun j => (w.val j).1.1) := by
    apply tourIncrement_injective
    funext j i
    simpa only [tourCode, tourSteps, Equiv.symm_apply_apply] using
      congrFun hsteps (finProdFinEquiv (i, j))
  apply Subtype.ext
  funext j
  have hlabel := congrFun hlabels j
  exact Prod.ext (Prod.ext (congrFun hpos j) (Prod.ext_iff.mp hlabel).1) (Prod.ext_iff.mp hlabel).2

/-- The cardinality bound in (F.5) for any finite family admitting a fixed
number of visits and a common increment budget. An enumeration may repeat
a face, since reconstruction uses only its range. -/
theorem card_coloring_family_le_of_face_tours [Fintype C] {exterior : C}
    (hd : 0 < d) (family : Finset (FiniteColoring d exterior)) (q T : ℕ)
    (htour : ∀ u ∈ family, ∃ v : FaceEnumeration d q C,
      Set.range v = decoratedFaces u.val ∧ faceTourLength v ≤ T) :
    family.card ≤ (d * Fintype.card C ^ 2)^q * 2^(d*q) * (T+d*q).choose (d*q) := by
  classical
  choose v hfaces hbudget using fun u : ↥family => htour u.val u.property
  let tour (u : ↥family) : {w : FaceEnumeration d q C // faceTourLength w ≤ T} :=
    ⟨v u, hbudget u⟩
  have hinj : Function.Injective tour := by
    intro u w h
    have hv : v u = v w := congrArg Subtype.val h
    apply Subtype.ext
    apply decoratedFaceCode_injective hd exterior
    apply Finset.coe_injective
    rw [coe_decoratedFaceCode, coe_decoratedFaceCode, ← hfaces u, ← hfaces w, hv]
  calc
    family.card ≤ Fintype.card ((Fin q → Fin d × (C × C)) × SignedStepVector (d*q) T) := by
      simpa only [Fintype.card_coe] using
        Fintype.card_le_of_injective _ (tourCode_injective.comp hinj)
    _ = (d * Fintype.card C ^ 2)^q * Fintype.card (SignedStepVector (d*q) T) := by
      simp [Fintype.card_prod, pow_two]
    _ ≤ _ := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (card_signedStepVector_le (d*q) T)

end RFHeisenberg.Chaining
