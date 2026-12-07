import RFHeisenberg.BlockPoincare
import RFHeisenberg.Model

/-! Physical rectangles of side between `w` and `2*w` for an arbitrary box
of side `N ≥ w`. The last interval absorbs the remainder on each axis. -/

namespace RFHeisenberg.Wall
open Block

variable {N w d : ℕ}

def width (N w : ℕ) (j : Fin (N / w)) : ℕ :=
  if j.val + 1 = N / w then w + N % w else w

theorem width_bounds (hw : 0 < w) (j : Fin (N / w)) :
    w ≤ width N w j ∧ width N w j < 2*w := by
  have h := Nat.mod_lt N hw
  unfold width
  split <;> omega

theorem start_add_width_le (j : Fin (N / w)) : j.val*w + width N w j ≤ N := by
  have hsplit := Nat.mod_add_div N w
  rw [Nat.mul_comm w (N/w)] at hsplit
  have hb := Nat.mul_le_mul_right w (show j.val+1 ≤ N/w from j.isLt)
  rw [Nat.add_mul, one_mul] at hb
  unfold width
  split_ifs with h
  · rw [← h, Nat.add_mul, one_mul] at hsplit
    omega
  · omega

def vertex (j : Fin (N / w)) (k : Fin (width N w j)) : Fin N :=
  ⟨j.val*w + k.val, lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) (start_add_width_le j)⟩

def owner (hw : 0 < w) (hN : w ≤ N) (x : Fin N) : Fin (N / w) :=
  ⟨min (x.val / w) (N / w - 1), by
    have hq := Nat.div_pos hN hw
    exact lt_of_le_of_lt (min_le_right ..) (by omega)⟩

theorem owner_start_le (hw : 0 < w) (hN : w ≤ N) (x : Fin N) :
    (owner hw hN x).val*w ≤ x.val :=
  (Nat.mul_le_mul_right w (min_le_left ..)).trans (Nat.div_mul_le_self ..)

theorem lt_owner_end (hw : 0 < w) (hN : w ≤ N) (x : Fin N) :
    x.val < (owner hw hN x).val*w + width N w (owner hw hN x) := by
  have hq := Nat.div_pos hN hw
  have hx := x.isLt
  have hsplit := Nat.mod_add_div N w
  rw [Nat.mul_comm w (N/w)] at hsplit
  let j := owner hw hN x
  change x.val < j.val*w + width N w j
  unfold width
  split_ifs with h
  · rw [← h, Nat.add_mul, one_mul] at hsplit
    omega
  · have hj : j.val = x.val / w := by
      change min (x.val / w) (N / w - 1) = x.val / w
      apply min_eq_left
      change ¬min (x.val / w) (N / w - 1) + 1 = N/w at h
      omega
    rw [hj]
    have hp := Nat.mod_add_div x.val w
    rw [Nat.mul_comm w (x.val/w)] at hp
    have hr := Nat.mod_lt x.val hw
    omega

theorem owner_vertex (hw : 0 < w) (hN : w ≤ N) (j : Fin (N / w)) (k : Fin (width N w j)) :
    owner hw hN (vertex j k) = j := by
  apply Fin.ext
  change min ((j.val*w+k.val)/w) (N/w-1) = j.val
  have hj := j.isLt
  rw [Nat.mul_comm j.val w, Nat.mul_add_div hw]
  by_cases h : j.val+1=N/w
  · rw [show N/w-1=j.val by omega]
    exact min_eq_right (Nat.le_add_right ..)
  · have hk : k.val < w := by simpa [width, h] using k.isLt
    rw [Nat.div_eq_of_lt hk, Nat.add_zero, min_eq_left (by omega)]

abbrev Cell (d N w : ℕ) := Fin d → Fin (N / w)
abbrev Shape (j : Cell d N w) := Rect (fun i => width N w (j i))

def embed (j : Cell d N w) (k : Shape j) : Site d N := fun i => vertex (j i) (k i)

/-- Every physical site occurs exactly once, also in an enlarged last block. -/
def sitesEquiv (hw : 0 < w) (hN : w ≤ N) :
    (Σ j : Cell d N w, Shape j) ≃ Site d N where
  toFun p := embed p.1 p.2
  invFun x := ⟨fun i => owner hw hN (x i), fun i =>
    ⟨(x i).val - (owner hw hN (x i)).val*w, by
      change (x i).val - (owner hw hN (x i)).val*w < width N w (owner hw hN (x i))
      have := owner_start_le hw hN (x i)
      have := lt_owner_end hw hN (x i)
      omega⟩⟩
  right_inv x := by
    funext i
    apply Fin.ext
    exact Nat.add_sub_of_le (owner_start_le hw hN (x i))
  left_inv := by
    rintro ⟨j,k⟩
    apply Sigma.ext (funext (fun i => owner_vertex hw hN (j i) (k i)))
    apply Function.hfunext (by rfl)
    intro i i' hi
    obtain rfl := eq_of_heq hi
    apply (Fin.heq_ext_iff (congrArg (width N w) (owner_vertex hw hN (j i) (k i)))).2
    change ((j i).val*w+(k i).val) - (owner hw hN (vertex (j i) (k i))).val*w = (k i).val
    rw [owner_vertex]
    omega

theorem sum_blocks (hw : 0 < w) (hN : w ≤ N) (f : Site d N → ℝ) :
    ∑ j : Cell d N w, ∑ k : Shape j, f (embed j k) = ∑ x, f x := by
  have h := (sitesEquiv (d := d) hw hN).sum_comp f
  rw [Fintype.sum_sigma] at h
  exact h

/-- Physical positive-direction bond with the exterior pinned at both faces.
The lower-face bond is included only at its interior endpoint. -/
noncomputable def bondCost (a : Config d N) (i : Fin d) (x : Site d N) : ℝ :=
  dist (a x) (pinnedValue a (nextSite x i)) ^ 2 +
    if (x i).val = 0 then dist (a x) 0 ^ 2 else 0

theorem internal_edge_le (a : Config d N) (j : Cell d N w) (i : Fin d) (k : Shape j) :
    edgeSq (fun z => a (embed j z)) i k ≤ bondCost a i (embed j k) := by
  classical
  have hlower : 0 ≤ (if ((embed j k) i).val = 0 then dist (a (embed j k)) 0 ^ 2 else 0) :=
    ite_nonneg (sq_nonneg _) le_rfl
  by_cases h : (k i).val + 1 < width N w (j i)
  · let kp : Fin (width N w (j i)) := ⟨_,h⟩
    have hx : ((embed j k) i).val + 1 < N := by
      change (j i).val*w + (k i).val + 1 < N
      have hs := start_add_width_le (j i)
      omega
    have he : embed j (Function.update k i kp) =
        Function.update (embed j k) i ⟨_,hx⟩ := by
      funext r
      by_cases hr : r = i
      · subst r
        apply Fin.ext
        simp [embed, vertex, kp, Nat.add_assoc]
      · simp [embed, Function.update_of_ne hr]
    have hk : next (k i) = kp := dif_pos h
    simpa only [edgeSq, hk, he, bondCost, nextSite, dif_pos hx, pinnedValue]
      using (le_add_of_nonneg_right (a := dist (a (embed j k))
        (a (Function.update (embed j k) i ⟨_,hx⟩)) ^ 2) hlower)
  · have hk : next (k i) = k i := dif_neg h
    simp only [edgeSq, hk, Function.update_eq_self, dist_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, bondCost]
    exact add_nonneg (sq_nonneg _) hlower

theorem sum_internal_edges_le (hw : 0 < w) (hN : w ≤ N) (a : Config d N) :
    (∑ j : Cell d N w, ∑ i, ∑ k : Shape j, edgeSq (fun z => a (embed j z)) i k) ≤
      ∑ i, ∑ x, bondCost a i x := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [← sum_blocks hw hN (bondCost a i)]
  exact Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => internal_edge_le a j i k))

end RFHeisenberg.Wall
