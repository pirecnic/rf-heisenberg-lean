import Mathlib.Tactic

/-! # Counting the overlap of merged coarse cells

A positive lattice bond is specified by its first endpoint and axis. A fine
bond inside a merged pair of coarse cells is charged to the cell containing
its first endpoint. Each cell is incident to at most two faces per axis.
-/

namespace RFHeisenberg.Block

abbrev LatticePoint (d : ℕ) := Fin d → ℤ
abbrev LatticeBond (d : ℕ) := LatticePoint d × Fin d

/-- The positive unit vector on axis `i`. -/
def axisStep {d : ℕ} (i : Fin d) : LatticePoint d := fun j => if j = i then 1 else 0

/-- A positive bond `(a,i)` joins `a` to `a + eᵢ`. For coarse cells it
represents their common face, with `a` on the lower side. -/
def bondTip {d : ℕ} (f : LatticeBond d) : LatticePoint d := f.1 + axisStep f.2

theorem bondTip_apply {d : ℕ} (f : LatticeBond d) (j : Fin d) :
    bondTip f j = f.1 j + if j = f.2 then 1 else 0 := rfl

def Incident {d : ℕ} (c : LatticePoint d) (f : LatticeBond d) : Prop :=
  c = f.1 ∨ c = bondTip f

instance {d : ℕ} (c : LatticePoint d) (f : LatticeBond d) : Decidable (Incident c f) := by
  unfold Incident
  infer_instance

/-- From the axis and one bit recording which side contains `c`, one recovers
the face's first endpoint as `c` or `c - eᵢ`. -/
def incidentFaceEncoding {d : ℕ} (c : LatticePoint d) :
    {f : LatticeBond d // Incident c f} ↪ Fin d × Bool := by
  let encode (f : {f : LatticeBond d // Incident c f}) :=
    (f.val.2, decide (c = f.val.1))
  let recover (s : Fin d × Bool) : LatticeBond d :=
    (if s.2 then c else c - axisStep s.1, s.1)
  have hrecover (f : {f : LatticeBond d // Incident c f}) : recover (encode f) = f.val := by
    apply Prod.ext
    · by_cases h : c = f.val.1
      · simp [recover, encode, h]
      · have ht := f.property.resolve_left h
        simp [recover, encode, ht, bondTip]
    · rfl
  exact ⟨encode, fun x y h => Subtype.ext ((hrecover x).symm.trans
    ((congrArg recover h).trans (hrecover y)))⟩

/-- At most `2*d` faces of any finite collection are incident to `c`. -/
theorem card_incidentFaces_le {d : ℕ} (faces : Finset (LatticeBond d)) (c : LatticePoint d) :
    (faces.filter (Incident c)).card ≤ 2 * d := by
  let includeFace (f : ↥(faces.filter (Incident c))) : {f : LatticeBond d // Incident c f} :=
    ⟨f.val, (Finset.mem_filter.mp f.property).2⟩
  have hinj : Function.Injective includeFace := fun _ _ h =>
    Subtype.ext (congrArg (fun f : {f : LatticeBond d // Incident c f} => f.val) h)
  have h := Fintype.card_le_of_injective _ ((incidentFaceEncoding c).injective.comp hinj)
  simpa [Fintype.card_prod, Nat.mul_comm] using h

/-- Weighted double counting for any choice of charged edges on each face.
An edge can be charged only if its owner is incident to that face. -/
theorem sum_face_charges_le {d : ℕ} {E : Type*} (faces : Finset (LatticeBond d))
    (edges : Finset E) (charged : LatticeBond d → Finset E) (owner : E → LatticePoint d)
    (w : E → ℝ) (hw : ∀ e ∈ edges, 0 ≤ w e)
    (hsub : ∀ f ∈ faces, charged f ⊆ edges)
    (howner : ∀ f ∈ faces, ∀ e ∈ charged f, Incident (owner e) f) :
    (∑ f ∈ faces, ∑ e ∈ charged f, w e) ≤ (2 * d : ℝ) * ∑ e ∈ edges, w e := by
  classical
  calc
    _ ≤ ∑ f ∈ faces, ∑ e ∈ edges, if Incident (owner e) f then w e else 0 := by
      apply Finset.sum_le_sum
      intro f hf
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun e he => Finset.mem_filter.mpr ⟨hsub f hf he, howner f hf e he⟩
      · exact fun e he _ => hw e (Finset.mem_filter.mp he).1
    _ = ∑ e ∈ edges, ((faces.filter (Incident (owner e))).card : ℝ) * w e := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ edges, (2 * d : ℝ) * w e := by
      apply Finset.sum_le_sum
      intro e he
      apply mul_le_mul_of_nonneg_right _ (hw e he)
      exact_mod_cast card_incidentFaces_le faces (owner e)
    _ = _ := (Finset.mul_sum ..).symm

/-- Both endpoints of each fine bond lie in the merged coarse cells. Charge it
to the coarse cell of its first endpoint to bound the repeated energy. -/
theorem sum_merged_bond_weights_le {d : ℕ} (faces bonds : Finset (LatticeBond d))
    (coarseCell : LatticePoint d → LatticePoint d) (w : LatticeBond d → ℝ)
    (hw : ∀ e ∈ bonds, 0 ≤ w e) :
    (∑ f ∈ faces, ∑ e ∈ bonds.filter (fun e =>
      Incident (coarseCell e.1) f ∧ Incident (coarseCell (bondTip e)) f), w e) ≤
      (2 * d : ℝ) * ∑ e ∈ bonds, w e := by
  apply sum_face_charges_le faces bonds _ (fun e => coarseCell e.1) w hw
  · exact fun f _ => Finset.filter_subset _ _
  · exact fun f _ e he => (Finset.mem_filter.mp he).2.1

end RFHeisenberg.Block
