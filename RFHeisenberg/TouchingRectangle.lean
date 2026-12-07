import RFHeisenberg.PhysicalCollarBlockAxis
import RFHeisenberg.RectangularCollarGeometry

/-! A physical rectangle containing two touching blocks, with its actual owned energy. -/

namespace RFHeisenberg.Collar
open scoped BigOperators
noncomputable section
variable {d N w : ℕ}

namespace Touching
variable (j k : Wall.Cell d N w)

def start (i : Fin d) := min ((j i).val*w) ((k i).val*w)
def stop (i : Fin d) :=
  max ((j i).val*w+Wall.width N w (j i)) ((k i).val*w+Wall.width N w (k i))
def side (i : Fin d) := stop j k i - start j k i

theorem stop_le (i : Fin d) : stop j k i ≤ N :=
  max_le (Wall.start_add_width_le _) (Wall.start_add_width_le _)

theorem side_pos (hw : 0<w) (i : Fin d) : 0<side j k i := by
  have h := (Wall.width_bounds hw (j i)).1
  unfold side stop start
  omega

theorem side_le (hw : 0<w) (h : blockIndex k ∈ Seed.cube (blockIndex j) 1)
    (i : Fin d) : side j k i ≤ 3*w := by
  have hc := (Seed.mem_cube ..).1 h i
  change ((j i).val:ℤ)-1 ≤ (k i).val ∧ ((k i).val:ℤ) ≤ (j i).val+1 at hc
  have hx := Nat.mul_le_mul_right w (show (j i).val ≤ (k i).val+1 by omega)
  have hy := Nat.mul_le_mul_right w (show (k i).val ≤ (j i).val+1 by omega)
  rw [Nat.add_one_mul] at hx hy
  have h₁ := (Wall.width_bounds hw (j i)).2
  have h₂ := (Wall.width_bounds hw (k i)).2
  unfold side stop start
  omega

def embed (z : Block.Rect (side j k)) : Site d N := fun i =>
  ⟨start j k i+(z i).val, by
    have hz := (z i).isLt
    change (z i).val < stop j k i-start j k i at hz
    have := stop_le j k i
    omega⟩

theorem embed_inj : Function.Injective (embed j k) := by
  intro x y h
  funext i
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val (congrFun h i))

variable {j k}

private theorem in_range {t : Wall.Cell d N w} (ht : t=j ∨ t=k) (z : Wall.Shape t)
    (i : Fin d) : start j k i ≤ ((Wall.embed t z) i).val ∧
    ((Wall.embed t z) i).val < stop j k i := by
  have hz : (z i).val < Wall.width N w (t i) := (z i).isLt
  rcases ht with rfl | rfl
  · exact ⟨(min_le_left ..).trans (Nat.le_add_right ..),
      (Nat.add_lt_add_left hz _).trans_le (le_max_left ..)⟩
  · exact ⟨(min_le_right ..).trans (Nat.le_add_right ..),
      (Nat.add_lt_add_left hz _).trans_le (le_max_right ..)⟩

def inclusion {t : Wall.Cell d N w} (ht : t=j ∨ t=k) (z : Wall.Shape t) :
    Block.Rect (side j k) := fun i => ⟨((Wall.embed t z) i).val-start j k i, by
  have hm := in_range ht z i
  unfold side
  omega⟩

theorem embed_inclusion {t : Wall.Cell d N w} (ht : t=j ∨ t=k) (z : Wall.Shape t) :
    embed j k (inclusion ht z) = Wall.embed t z := by
  funext i
  apply Fin.ext
  exact Nat.add_sub_of_le (in_range ht z i).1

theorem inclusion_inj {t : Wall.Cell d N w} (ht : t=j ∨ t=k) :
    Function.Injective (inclusion ht) := by
  intro x y h
  have he := congrArg (embed j k) h
  rw [embed_inclusion,embed_inclusion] at he
  funext i
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val (congrFun he i))

variable (j k)

theorem owner_mem (hw : 0<w) (hN : w≤N) (h : blockIndex k ∈ Seed.cube (blockIndex j) 1)
    (z : Block.Rect (side j k)) :
    rectangularOwner hw hN (embed j k z) ∈ rectIndex d N w ∩ Seed.cube (blockIndex j) 3 := by
  let b : Wall.Shape j := fun i => ⟨0,hw.trans_le (Wall.width_bounds hw (j i)).1⟩
  refine Finset.mem_inter.mpr ⟨rectOwner_mem hw hN _,?_⟩
  rw [← rectangularOwner_embed hw hN j b]
  apply rectOwner_near
  intro i
  have h₁ := (inclusion (j:=j) (k:=k) (Or.inl rfl) b i).isLt
  have h₂ := (z i).isLt
  have h₃ := side_le j k hw h i
  rw [← embed_inclusion (j:=j) (k:=k) (Or.inl rfl) b]
  change |((start j k i+(z i).val : ℕ):ℤ) -
    ((start j k i+(inclusion (j:=j) (k:=k) (Or.inl rfl) b i).val:ℕ):ℤ)| ≤ (3:ℤ)*w
  push_cast
  rw [abs_le]
  omega

theorem internal_edge_le (a : Config d N) (i : Fin d) (z : Block.Rect (side j k)) :
    Block.edgeSq (fun x => a (embed j k x)) i z ≤ Wall.bondCost a i (embed j k z) := by
  classical
  have hlower : 0 ≤ (if ((embed j k z) i).val=0 then dist (a (embed j k z)) 0^2 else 0) :=
    ite_nonneg (sq_nonneg _) le_rfl
  by_cases h : (z i).val+1 < side j k i
  · let zp : Fin (side j k i) := ⟨_,h⟩
    have hx : ((embed j k z) i).val+1 < N := by
      change start j k i+(z i).val+1 < N
      have := stop_le j k i
      unfold side at h
      omega
    have he : embed j k (Function.update z i zp) =
        Function.update (embed j k z) i ⟨_,hx⟩ := by
      funext r
      by_cases hr : r=i
      · subst r
        apply Fin.ext
        simp [embed,zp,Nat.add_assoc]
      · simp [embed,Function.update_of_ne hr]
    have hz : Block.next (z i)=zp := dif_pos h
    simpa only [Block.edgeSq,hz,he,Wall.bondCost,nextSite,dif_pos hx,pinnedValue]
      using (le_add_of_nonneg_right (a:=dist (a (embed j k z))
        (a (Function.update (embed j k z) i ⟨_,hx⟩))^2) hlower)
  · have hz : Block.next (z i)=z i := dif_neg h
    simp only [Block.edgeSq,hz,Function.update_eq_self,dist_self,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,Wall.bondCost]
    exact add_nonneg (sq_nonneg _) hlower

end Touching
end
end RFHeisenberg.Collar
