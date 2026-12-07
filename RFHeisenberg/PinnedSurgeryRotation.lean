import RFHeisenberg.PhysicalEnergyLedger
import RFHeisenberg.PhysicalRotationColor

/-! Read balls of radius strictly below one coarse layer about a physical pin
see only cells incident to that same face. The surgery rotation fixes this
entire layer. In particular all exterior endpoint constants cancel exactly. -/
namespace RFHeisenberg.Collar
open Seed KilledWalk Chaining
noncomputable section
variable {d N w : ℕ}

private theorem read_owner_face (hw : 0<w) (hN : w≤N) {r : ℕ} (hr : r<w)
    {x y : Site d N} (hxy : responseRadius x y ≤ r) (i : Fin d)
    (hx : (x i).val=0 ∨ (x i).val+1=N) :
    (Wall.owner hw hN (y i)).val=0 ∨ (Wall.owner hw hN (y i)).val+1=N/w := by
  have h := (Finset.le_sup (s:=Finset.univ) (f:=fun j => ((gridSite y-gridSite x) j).natAbs)
    (Finset.mem_univ i)).trans hxy
  change (((y i).val:ℤ)-(x i).val).natAbs≤r at h
  rcases hx with hx|hx
  · left
    have hy : (y i).val<w := by omega
    simp [Wall.owner,Nat.div_eq_of_lt hy]
  · right
    let k := N/w
    have hk : 0<k := Nat.div_pos hN hw
    have hkw : k*w≤N := Nat.div_mul_le_self .. 
    have hcalc : (k-1)*w+w=k*w := by rw [←Nat.succ_mul];congr 1;omega
    have hl : (k-1)*w ≤ (y i).val := by omega
    have ho : k-1≤(y i).val/w := (Nat.le_div_iff_mul_le hw).2 hl
    change min ((y i).val/w) (k-1)+1=k
    rw [min_eq_right ho];omega

/-- All field sites read by a physical pin have identity surgery rotation.
This also holds when the contour tube intersects the outer boundary. -/
theorem componentRotation_pin_reads (hw : 0<w) (hN : w≤N) {r : ℕ} (hr : r<w)
    (A : Finset (Cell d)) (hA : A⊆rectIndex d N w)
    (p : Real.Angle) (axis : (CoarseComplement A).ConnectedComponent → Real.Angle)
    (hext : ∀ c, c.supp.Infinite → axis c=p) (x : Site d N) (i : Fin d)
    (hx : (x i).val=0 ∨ (x i).val+1=N) (y : Site d N) (hxy : responseRadius x y≤r) :
    componentRotation N w A p axis (gridSite y)=0 := by
  let b := rectOwner hw hN y
  have hB (z : Cell d) (hz : z∈A) : 0≤z i ∧ z i<(N/w:ℕ) := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp (hA hz)
    change 0≤((u i).val:ℤ) ∧ ((u i).val:ℤ)<(N/w:ℕ)
    exact ⟨Int.natCast_nonneg _,by exact_mod_cast (u i).isLt⟩
  simp only [componentRotation,globalOwner_gridSite hw hN]
  by_cases hb : b∈A
  · exact dif_pos hb
  · rw [dif_neg hb,hext,sub_self]
    apply boundary_block_in_infinite_component A b hb i
    obtain h|h := read_owner_face hw hN hr hxy i hx
    · right
      intro z hz
      change ((Wall.owner hw hN (y i)).val:ℤ)≤z i
      simpa [h] using (hB z hz).1
    · left
      intro z hz
      change z i≤((Wall.owner hw hN (y i)).val:ℤ)
      have hh := (hB z hz).2
      omega

/-- The absolute pinned-bond energy has exactly the same exterior primitive
in the two samplewise charts. The proof uses locality of the actual accepted
correction and the ray from any boundary cell to infinity. -/
theorem exteriorPrimitive_surgery_eq (hw : 0<w) (hN : w≤N) {r : ℕ} (hr : r<w)
    (A : Finset (Cell d)) (hA : A⊆rectIndex d N w)
    (p : Real.Angle) (axis : (CoarseComplement A).ConnectedComponent → Real.Angle)
    (hext : ∀ c, c.supp.Infinite → axis c=p) (μ t δ : ℝ) (g : Field d N) (e : PinnedEdgeSlot d N) :
    let h := rotatedField (componentRotation N w A p axis) g
    exteriorPrimitive (fun x => acceptedLocalCorrection μ t δ r x h) e =
      exteriorPrimitive (fun x => acceptedLocalCorrection μ t δ r x g) e := by
  intro h
  by_cases ha : ActivePinnedSlot e ∧ edgeNext e=none
  · have hx : (e.1 e.2.1).val=0 ∨ (e.1 e.2.1).val+1=N := by
      rcases e with ⟨x,i,b⟩
      cases b with
      | false => exact Or.inl (by simpa [ActivePinnedSlot] using ha.1)
      | true =>
        right
        have hh := ha.2
        simp only [edgeNext,if_true,nextSite] at hh
        split_ifs at hh with hz
        change (x i).val+1=N
        have := (x i).isLt; omega
    have hc := acceptedLocalCorrection_reads μ t δ r e.1 h g (fun y hy => by
      have hρ := componentRotation_pin_reads hw hN hr A hA p axis hext e.1 e.2.1 hx y hy
      change signedAxisMap (angleColor _).1 (angleColor _).2 (g y)=g y
      rw [hρ]
      simpa [quarterColor] using quarterColor_action (0:Fin 4) g y)
    unfold exteriorPrimitive
    rw [if_pos ha,if_pos ha]
    have hL : siteLift (fun x => acceptedLocalCorrection μ t δ r x h) e.1 =
        siteLift (fun x => acceptedLocalCorrection μ t δ r x g) e.1 := by
      funext s; simp only [siteLift,hc]
    have hR : otherLift (fun x => acceptedLocalCorrection μ t δ r x h) e =
        otherLift (fun x => acceptedLocalCorrection μ t δ r x g) e := by
      funext s; simp only [otherLift,ha.2,Option.elim_none]
    rw [hL,hR]
    simp only [hc]
  · simp [exteriorPrimitive,ha]

end
end RFHeisenberg.Collar
