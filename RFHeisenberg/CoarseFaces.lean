import RFHeisenberg.Majority
import RFHeisenberg.FaceOverlap

/-! # What a change of modal color costs across two adjacent cubes (F.4)

The fine coloring is defined on the integer lattice. We identify each of
the two actual adjacent cubes with one half of a single rectangle, so that
its interior edges include the whole interface between the cubes.
-/

namespace RFHeisenberg.Block
open scoped BigOperators

abbrev Grid := LatticePoint
abbrev Cube (d s : ℕ) := Fin d → Fin s

abbrev gridSucc {d : ℕ} (b : Grid d) (i : Fin d) : Grid d := bondTip (b, i)

def placed {d : ℕ} {w : Fin d → ℕ} (s : ℕ) (b : Grid d) (x : Rect w) : Grid d :=
  fun j => (s : ℤ) * b j + (x j).val

def cubeColor {d : ℕ} {S : Type*} (u : Grid d → S) (s : ℕ) (b : Grid d) (x : Cube d s) : S :=
  u (placed (w := fun _ => s) s b x)

def mergedWidth {d : ℕ} (s : ℕ) (axis j : Fin d) : ℕ := if j = axis then 2*s else s

/-- The upper cube has an offset of exactly one side length in the face
normal direction. All other coordinates are identical in the two charts. -/
def halfCube {d s : ℕ} (axis : Fin d) (upper : Bool) :
    Cube d s ↪ Rect (mergedWidth s axis) where
  toFun x j := ⟨(x j).val + (if upper = true ∧ j = axis then s else 0), by
    have h := (x j).isLt
    simp only [mergedWidth]
    split_ifs <;> omega⟩
  inj' := by
    intro x y h
    funext j
    apply Fin.ext
    have he := congrArg (fun v : Rect (mergedWidth s axis) => (v j).val) h
    exact Nat.add_right_cancel he

variable {d s : ℕ} {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]

def frequency {α : Type*} [Fintype α] (v : α → S) (q : S) : ℕ :=
  (Finset.univ.filter (fun x => v x = q)).card

/-- A fixed choice for every coloring, including ties. -/
noncomputable def modalLabel {α : Type*} [Fintype α] (v : α → S) : S :=
  Classical.choose (Finset.exists_max_image Finset.univ (frequency v) Finset.univ_nonempty)

theorem modalLabel_max {α : Type*} [Fintype α] (v : α → S) (q : S) :
    frequency v q ≤ frequency v (modalLabel v) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ (frequency v)
    Finset.univ_nonempty)).2 _ (Finset.mem_univ q)

private theorem sum_on_embedding {α β : Type*} [Fintype α] [Fintype β] (e : α ↪ β)
    (f : β → ℝ) (hn : ∀ x, 0 ≤ f x) : ∑ x, f (e x) ≤ ∑ y, f y := by
  classical
  rw [← Finset.sum_map]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hn y)

/-- If the mode of a subdomain differs from q, the whole domain has at
least one subdomain volume divided by the number of colors in mismatches. -/
private theorem volume_le_mismatches {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (v : β → S) (q : S) (hne : modalLabel (v ∘ e) ≠ q) :
    (Fintype.card α : ℝ) ≤ (Fintype.card S : ℝ) * ∑ y, mismatch (v y) q := by
  have hm := modal_count (v ∘ e) (modalLabel (v ∘ e)) (modalLabel_max _)
  have hcount : (frequency (v ∘ e) (modalLabel (v ∘ e)) : ℝ) ≤
      ∑ x, mismatch (v (e x)) q := by
    rw [frequency, Finset.natCast_card_filter]
    apply Finset.sum_le_sum
    intro x _
    change (if v (e x) = modalLabel (v ∘ e) then (1 : ℝ) else 0) ≤ _
    simp only [mismatch]
    split_ifs <;> grind
  have hfull := hcount.trans (sum_on_embedding e (fun y => mismatch (v y) q)
    (fun y => by by_cases h : v y = q <;> simp [mismatch, h]))
  calc
    _ ≤ (Fintype.card S : ℝ) * (frequency (v ∘ e) (modalLabel (v ∘ e)) : ℝ) := by
      exact_mod_cast hm
    _ ≤ _ := mul_le_mul_of_nonneg_left hfull (Nat.cast_nonneg _)

def mergedColor (u : Grid d → S) (s : ℕ) (b : Grid d) (axis : Fin d)
    (x : Rect (mergedWidth s axis)) : S := u (placed s b x)

omit [Fintype S] [Nonempty S] [DecidableEq S] in
private theorem lowerHalf_color (u : Grid d → S) (s : ℕ) (b : Grid d) (i : Fin d) :
    mergedColor u s b i ∘ halfCube i false = cubeColor u s b := by
  funext x
  apply congrArg u
  funext j
  simp [placed, halfCube]

omit [Fintype S] [Nonempty S] [DecidableEq S] in
private theorem upperHalf_color (u : Grid d → S) (s : ℕ) (b : Grid d) (i : Fin d) :
    mergedColor u s b i ∘ halfCube i true = cubeColor u s (gridSucc b i) := by
  funext x
  apply congrArg u
  funext j
  by_cases h : j = i
  · simp [placed, halfCube, gridSucc, bondTip_apply, h, Int.mul_add]
    ring
  · simp [placed, halfCube, gridSucc, bondTip_apply, h]

/-- The local charging inequality. In dimension d with K colors it reads
    s^d ≤ 2 K s times the number of discordant fine edges in the rectangle. -/
theorem discordant_face_cost (u : Grid d → S) (hs : 0 < s) (b : Grid d) (i : Fin d)
    (hf : modalLabel (cubeColor u s b) ≠ modalLabel (cubeColor u s (gridSucc b i))) :
    (s : ℝ)^d ≤ (Fintype.card S : ℝ) * (2*s) *
      ∑ j, ∑ x, discordantEdge (mergedColor u s b i) j x := by
  let v := mergedColor u s b i
  let lo := halfCube (s := s) i false
  let hi := halfCube (s := s) i true
  letI : Nonempty (Rect (mergedWidth s i)) := ⟨lo (fun _ => ⟨0, hs⟩)⟩
  obtain ⟨q, _, hq⟩ := exists_majority v
  have hvol : (Fintype.card (Cube d s) : ℝ) ≤ (Fintype.card S : ℝ) * ∑ x, mismatch (v x) q := by
    by_cases h : modalLabel (cubeColor u s b) = q
    · apply volume_le_mismatches hi v q
      rw [show v ∘ hi = _ from upperHalf_color u s b i]
      exact fun eq => hf (h.trans eq.symm)
    · apply volume_le_mismatches lo v q
      rwa [show v ∘ lo = _ from lowerHalf_color u s b i]
  have hwidth (j : Fin d) : mergedWidth s i j ≤ 2*s := by
    unfold mergedWidth; split <;> omega
  have hrect := majority_error_le v q hq (2*s) hwidth
  have hv : (Fintype.card (Cube d s) : ℝ) = (s : ℝ)^d := by
    simp [Cube]
  rw [hv] at hvol
  push_cast at hrect
  rw [mul_assoc]
  exact hvol.trans (mul_le_mul_of_nonneg_left hrect (Nat.cast_nonneg _))

/-- The coarse cell containing a lattice point. Euclidean integer division
also assigns the correct cells to negative coordinates. -/
def ownerCell (s : ℕ) (z : Grid d) : Grid d := fun j => z j / (s : ℤ)

private theorem owner_placed_incident (hs : 0 < s) (b : Grid d) (i : Fin d)
    (x : Rect (mergedWidth s i)) : Incident (ownerCell s (placed s b x)) (b, i) := by
  have hs' : (s : ℤ) ≠ 0 := by exact_mod_cast hs.ne'
  have coord (j : Fin d) : ownerCell s (placed s b x) j = b j + ((x j).val : ℤ)/s :=
    Int.mul_add_ediv_left _ _ hs'
  have off (j : Fin d) (hj : j ≠ i) : ((x j).val : ℤ)/s = 0 := by
    apply Int.ediv_eq_zero_of_lt (by positivity)
    exact_mod_cast (show (x j).val < s by simpa [mergedWidth,hj] using (x j).isLt)
  by_cases lo : (x i).val < s
  · left
    funext j
    rw [coord]
    by_cases h : j = i
    · subst j
      rw [Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast lo), add_zero]
    · rw [off j h, add_zero]
  · right
    funext j
    rw [coord, bondTip_apply]
    by_cases h : j = i
    · subst j
      have hlt : (x i).val < 2*s := by simpa [mergedWidth] using (x i).isLt
      have hz : ((x i).val : ℤ) = 1 * (s : ℤ) + ((x i).val - s : ℕ) := by
        omega
      have hr : ((((x i).val - s : ℕ) : ℤ) / s) = 0 :=
        Int.ediv_eq_zero_of_lt (by positivity) (by omega)
      rw [hz, Int.mul_add_ediv_right _ _ hs', hr]
      simp
    · rw [off j h]
      simp [h]

/-- Canonical encoding of an edge in a rectangle by its global positive
starting vertex and axis. At a terminal face the encoded edge has zero local
weight; it is dropped before charging. -/
def bondChart {w : Fin d → ℕ} (s : ℕ) (b : Grid d) :
    (Fin d × Rect w) ↪ LatticeBond d where
  toFun z := (placed s b z.2, z.1)
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hij : i = j := congrArg Prod.snd h
    subst j
    congr 1
    funext k
    apply Fin.ext
    have he := congrArg (fun z : LatticeBond d => z.1 k) h
    change (s:ℤ)*b k + (x k).val = (s:ℤ)*b k + (y k).val at he
    omega

def changedInRect {w : Fin d → ℕ} (v : Rect w → S) (e : Fin d × Rect w) : Prop :=
  v e.2 ≠ v (Function.update e.2 e.1 (next (e.2 e.1)))

instance {w : Fin d → ℕ} (v : Rect w → S) (e : Fin d × Rect w) :
    Decidable (changedInRect v e) := by unfold changedInRect; infer_instance

def internalChanges (u : Grid d → S) (s : ℕ) (f : LatticeBond d) : Finset (LatticeBond d) :=
  (Finset.univ.filter (changedInRect (mergedColor u s f.1 f.2))).map (bondChart s f.1)

omit [Fintype S] [Nonempty S] in
theorem internalChanges_card (u : Grid d → S) (s : ℕ) (f : LatticeBond d) :
    ((internalChanges u s f).card : ℝ) =
      ∑ j, ∑ x, discordantEdge (mergedColor u s f.1 f.2) j x := by
  rw [internalChanges, Finset.card_map, Finset.natCast_card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  simp [discordantEdge, mismatch, changedInRect, ite_not]

omit [Fintype S] [Nonempty S] in
theorem internalChanges_spec (u : Grid d → S) (hs : 0 < s)
    (f e : LatticeBond d) (he : e ∈ internalChanges u s f) :
    Incident (ownerCell s e.1) f ∧ u e.1 ≠ u (bondTip e) := by
  obtain ⟨⟨j,x⟩, hm, rfl⟩ := Finset.mem_map.mp he
  have hc := (Finset.mem_filter.mp hm).2
  have hinside : (x j).val + 1 < mergedWidth s f.2 j := by
    by_contra hh
    apply hc
    simp only [next, dif_neg hh, Function.update_eq_self]
  have htip : bondTip (placed s f.1 x, j) =
      placed s f.1 (Function.update x j (next (x j))) := by
    funext k
    by_cases h : k = j
    · subst k
      simp [bondTip_apply, placed, next, hinside]
      ring
    · simp [bondTip_apply, placed, h]
  refine ⟨owner_placed_incident hs f.1 f.2 x, ?_⟩
  change u (placed s f.1 x) ≠ u (bondTip (placed s f.1 x,j))
  rw [htip]
  exact hc

/-- (F.4) for a finite collection of distinct coarse changes. The list
of fine bonds may be any finite superset of the fine disagreement set.
Its size need not depend on the ambient box. -/
theorem coarse_face_count (u : Grid d → S) (hs : 0 < s) (faces bonds : Finset (LatticeBond d))
    (hfaces : ∀ f ∈ faces, modalLabel (cubeColor u s f.1) ≠ modalLabel (cubeColor u s (bondTip f)))
    (hbonds : ∀ e : LatticeBond d, u e.1 ≠ u (bondTip e) → e ∈ bonds) :
    (faces.card : ℝ) * (s : ℝ)^(d-1) ≤
      4 * (Fintype.card S : ℝ) * d * bonds.card := by
  have hsub (f) (_ : f ∈ faces) : internalChanges u s f ⊆ bonds :=
    fun e he => hbonds e (internalChanges_spec u hs f e he).2
  have howner (f) (_ : f ∈ faces) (e) (he : e ∈ internalChanges u s f) :
      Incident (ownerCell s e.1) f := (internalChanges_spec u hs f e he).1
  have hOverlap := sum_face_charges_le faces bonds (internalChanges u s) (fun e => ownerCell s e.1)
    (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) hsub howner
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hOverlap
  by_cases hd : d = 0
  · subst d
    have hzero : faces = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun f _ => Fin.elim0 f.2)
    simp [hzero]
  have hlocal (f) (hf : f ∈ faces) : (s : ℝ)^d ≤
      ((Fintype.card S : ℝ) * (2*s)) * (internalChanges u s f).card := by
    rw [internalChanges_card]
    exact discordant_face_cost u hs f.1 f.2 (hfaces f hf)
  have hsum := Finset.sum_le_sum hlocal
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hpre := hsum.trans (mul_le_mul_of_nonneg_left hOverlap
    (show 0 ≤ (Fintype.card S : ℝ) * (2*s) by positivity))
  have hpow : (s : ℝ)^d = (s : ℝ)^(d-1)*s := by
    rw [← pow_succ, show d-1+1 = d by omega]
  rw [hpow] at hpre
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<s by exact_mod_cast hs)
  linarith only [hpre]

end RFHeisenberg.Block
