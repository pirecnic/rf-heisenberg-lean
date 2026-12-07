import RFHeisenberg.WrongAxisCluster
import RFHeisenberg.WallContourTail

/-! Recentring a contour at the observed rectangular block, and coding its hole rotations. -/
namespace RFHeisenberg.Collar
open Seed Chaining Block SimpleGraph
noncomputable section
variable {d : ℕ}

def centeredSupport (x : Cell d) (A : Finset (Cell d)) : Finset (Cell d) := A.image (fun v => v-x)

@[simp] theorem mem_centeredSupport (x y : Cell d) (A : Finset (Cell d)) :
    y∈centeredSupport x A ↔ y+x∈A := by
  constructor
  · rintro h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    simpa using hv
  · intro h
    exact Finset.mem_image.mpr ⟨y+x,h,add_sub_cancel_right ..⟩

@[simp] theorem card_centeredSupport (x : Cell d) (A : Finset (Cell d)) :
    (centeredSupport x A).card=A.card :=
  Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)

private theorem tip_translate (v x : Cell d) (i : Fin d) :
    bondTip (v+x,i)=bondTip (v,i)+x := by simp [bondTip]; abel

private theorem adj_translate {u v : Cell d} (h : (latticeGraph d).Adj u v) (x : Cell d) :
    (latticeGraph d).Adj (u+x) (v+x) := by
  obtain ⟨i,he|he⟩ := h
  · exact ⟨i,Or.inl ((congrArg (·+x) he).trans (tip_translate u x i).symm)⟩
  · exact ⟨i,Or.inr ((congrArg (·+x) he).trans (tip_translate v x i).symm)⟩

theorem centeredSupport_connected (x : Cell d) (A : Finset (Cell d))
    (h : ((latticeGraph d).induce (A:Set _)).Connected) :
    ((latticeGraph d).induce (centeredSupport x A:Set _)).Connected := by
  let m : (latticeGraph d).induce (A:Set (Cell d)) →g (latticeGraph d).induce (centeredSupport x A:Set _) :=
    { toFun := fun v => ⟨v.val-x,Finset.mem_image.mpr ⟨v.val,v.property,rfl⟩⟩,
      map_rel' := fun hh => by simpa only [sub_eq_add_neg] using adj_translate hh (-x) }
  have hsur : Function.Surjective m := by
    rintro ⟨y,hy⟩
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hy
    exact ⟨⟨v,hv⟩,Subtype.ext he⟩
  exact h.map m hsur

theorem centeredSupport_anchored (x : Cell d) (A : Finset (Cell d)) (h : enclosesSite A x) :
    AnchoredSupport (centeredSupport x A) := by
  classical
  let B := centeredSupport x A
  rcases h with h|⟨hx,hfin⟩
  · exact Or.inl ((mem_centeredSupport x 0 A).2 (by simpa using h))
  have h0 : (0:Cell d)∉B := fun h => hx (by simpa [B] using h)
  refine Or.inr ⟨h0,?_⟩
  let m : (latticeGraph d).induce (B:Set (Cell d))ᶜ →g (latticeGraph d).induce (A:Set (Cell d))ᶜ :=
    { toFun := fun v => ⟨v.val+x,fun h => v.property ((mem_centeredSupport x v.val A).2 h)⟩,
      map_rel' := fun h => adj_translate h x }
  have hinj : Function.Injective m := by
    intro u v hh
    apply Subtype.ext
    exact add_right_cancel (congrArg Subtype.val hh : u.val+x=v.val+x)
  apply (hfin.preimage hinj.injOn).subset
  intro y hy
  have hh := (ConnectedComponent.exact hy).map m
  have he : m ⟨0,h0⟩=⟨x,hx⟩ := Subtype.ext (zero_add x)
  exact ConnectedComponent.sound (he ▸ hh)

/-- The value assigned to a coarse cell is constant throughout each actual
hole. The color of the core and of the infinite exterior is the identity. -/
def componentColor (A : Finset (Cell d)) (color : (CoarseComplement A).ConnectedComponent → FieldColor)
    (v : Cell d) : FieldColor :=
  if h : v∈A then exteriorSymmetry else color ((CoarseComplement A).connectedComponentMk ⟨v,h⟩)

/-- Recentered componentwise field transformations belong to the contour family
used for the all-sizes energy probability bound, with support size exactly `|A|`. -/
theorem component_color_contour (hd : 2≤d) (x : Cell d) (A : Finset (Cell d))
    (hA : ((latticeGraph d).induce (A:Set _)).Connected) (hanchor : enclosesSite A x)
    (color : (CoarseComplement A).ConnectedComponent → FieldColor)
    (hcol : ∀ c : (CoarseComplement A).ConnectedComponent, c.supp.Infinite → color c=exteriorSymmetry) :
    ∃ u : FiniteColoring d exteriorSymmetry, IsContourColoring A.card u ∧
      ∀ v, u.val (v-x)=componentColor A color v := by
  classical
  obtain ⟨C,hC,_⟩ := existsUnique_infinite_lattice_component hd A
  have hfin := exterior_complement_finite hd A C hC
  let f (z : Cell d) := componentColor A color (z+x)
  have hf : {z | f z≠exteriorSymmetry}.Finite := by
    apply Set.Finite.subset (hfin.preimage (show Function.Injective (fun z : Cell d => z+x) from
      fun _ _ hh => add_right_cancel hh).injOn)
    rintro z hz ⟨hout,he⟩
    exact hz (by simp [f,componentColor,he,hcol _ hC])
  let u : FiniteColoring d exteriorSymmetry := ⟨f,hf⟩
  refine ⟨u,⟨centeredSupport x A,by simp,centeredSupport_anchored x A hanchor,
    centeredSupport_connected x A hA,?_⟩,?_⟩
  · intro e he
    by_contra! hh
    obtain ⟨hb,ht⟩ := hh
    have hb' : e.1+x∉A := mt (mem_centeredSupport x _ A).2 hb
    have ht' : bondTip e+x∉A := mt (mem_centeredSupport x _ A).2 ht
    have hadj : (latticeGraph d).Adj (e.1+x) (bondTip e+x) := adj_translate ⟨e.2,Or.inl rfl⟩ x
    have heq := ConnectedComponent.connectedComponentMk_eq_of_adj
      (show (CoarseComplement A).Adj ⟨_,hb'⟩ ⟨_,ht'⟩ from hadj)
    apply (mem_discordantBonds u e).1 he
    simp only [u,f,componentColor,dif_neg hb',dif_neg ht',heq]
  · intro v
    change componentColor A color (v-x+x)=_
    rw [sub_add_cancel]

end
end RFHeisenberg.Collar
