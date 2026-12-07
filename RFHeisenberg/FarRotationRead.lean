import RFHeisenberg.PhysicalSiteRotation
import RFHeisenberg.PhysicalFaceAllocationRotation
import RFHeisenberg.PhysicalFarHamiltonian

/-! One common quarter turn controls the full microscopic stencil of each
far block owner. The two-step bond neighborhood includes every edge on a
face carrying a redistributed current at that owner. -/
namespace RFHeisenberg.Collar
open Real Seed KilledWalk Chaining
noncomputable section
variable {d N w : ℕ}

private theorem cube_of_radius {x y : Site d N} {a : ℕ} (h : responseRadius x y≤a) :
    gridSite y∈cube (gridSite x) a := by
  apply (mem_cube ..).2
  intro i
  have h' := (Finset.le_sup (s:=Finset.univ) (f:=fun j => ((gridSite y-gridSite x) j).natAbs)
    (Finset.mem_univ i)).trans h
  change (gridSite y i-gridSite x i).natAbs≤a at h'
  omega

private theorem step_near {x y : Site d N} {a : ℕ} (h : responseRadius x y≤a) (i : Fin d) (b : Bool) :
    step (gridSite y) (i,b)∈cube (gridSite x) (a+1) := by
  apply (mem_cube ..).2
  intro j
  have hj := (mem_cube ..).1 (cube_of_radius h) j
  by_cases he : j=i
  · subst j;cases b <;> simp [step] <;> omega
  · cases b <;> simp [step,he] <;> omega

private theorem pinnedTip_exterior (e : PinnedEdgeSlot d N) (he : ActivePinnedSlot e) (hy : edgeNext e=none) :
    step (gridSite e.1) e.2 ∉Set.range (gridSite (d:=d) (N:=N)) := by
  rcases e with ⟨x,i,b⟩
  apply exterior_of_pin i
  cases b with
  | false =>
    left
    have hx : (x i).val=0 := by simpa [ActivePinnedSlot] using he
    simp [step,gridSite,hx]
  | true =>
    right
    simp only [edgeNext,if_true,nextSite] at hy
    split_ifs at hy with hz
    have hp := (x i).isLt
    simp [step,gridSite]
    omega

/-- The chosen index is zero at an actual pin. Simultaneously, every signed
principal bond on the two-layer stencil is unchanged, including all virtual
backward slots and principal angles at the branch cut. -/
theorem far_normal_form_reads (hw : 2≤w) (hN : w≤N) (P : Finset (Cell d))
    (hP : P.Nonempty) (hp : P⊆rectIndex d N w) (j : ℕ) (x : Site d N)
    (hx : rectOwner (by omega) hN x∉tube (rectIndex d N w) P (j+20)) (r : ℕ) (hr : r<w)
    (g : Field d N) (a b : Config d N) :
    let A := tube (rectIndex d N w) P (j+8)
    let F := ownedSites (rectOwner (by omega : 0<w) hN) A
    ∀ (p : Angle) (axis : (CoarseComplement A).ConnectedComponent → Angle),
      p∈fourWells → (∀ c, axis c∈fourWells) →
      (∀ z, collarWeight F w z=1 → extendLabel b z=extendLabel a z+componentRotation N w A p axis z) →
      let h := rotatedField (componentRotation N w A p axis) g
      ∃ k : Fin 4,
        (∀ y, responseRadius x y≤r+1 → h y=(quarterSpinField^[k.val]) g y) ∧
        (∀ y, responseRadius x y≤1 → b y=a y+(((k.val:ℝ)*(π/2):ℝ):Angle)) ∧
        (∀ e : PinnedEdgeSlot d N, e.1=x → ActivePinnedSlot e → edgeNext e=none → k.val=0) ∧
        ∀ e : PinnedEdgeSlot d N, responseRadius x e.1≤2 → Seed.labelBond b e=Seed.labelBond a e := by
  intro A F p axis hp' haxis htrace h
  obtain ⟨q,hq,H⟩ := far_stencil_rotation (by omega) hN P hP hp j x hx p axis hp' haxis
  obtain ⟨k,hk,hid,hf⟩ : ∃ k : Fin 4, (((k.val:ℝ)*(π/2):ℝ):Angle)=q ∧ (q=0 → k.val=0) ∧
      ∀ y, signedAxisMap (angleColor q).1 (angleColor q).2 (g y)=(quarterSpinField^[k.val]) g y := by
    by_cases hz : q=0
    · subst q
      refine ⟨0,by simp,fun _ => rfl,?_⟩
      intro y; simpa [quarterColor] using quarterColor_action (0:Fin 4) g y
    · obtain ⟨k,hk,Hk⟩ := angleColor_action (d:=d) (N:=N) hq
      exact ⟨k,hk,(fun hh => False.elim (hz hh)),Hk g⟩
  have lab z (hz : z∈cube (gridSite x) (2*w)) : extendLabel b z=extendLabel a z+q := by
    obtain ⟨h₁,h₂⟩ := H z hz
    exact (htrace z h₁).trans (congrArg (extendLabel a z+·) h₂)
  have outer {z} (hz : z∈cube (gridSite x) (2*w)) (he : z∉Set.range (gridSite (d:=d) (N:=N))) : q=0 := by
    simpa [extendLabel_exterior a he,extendLabel_exterior b he] using (lab z hz).symm
  have near (e : PinnedEdgeSlot d N) (hr' : responseRadius x e.1≤2) :
      step (gridSite e.1) e.2∈cube (gridSite x) (2*w) := by
    rcases e with ⟨y,i,b⟩
    have H' := step_near hr' i b
    apply (mem_cube ..).2
    intro i
    have hi := (mem_cube ..).1 H' i
    push_cast at *;omega
  refine ⟨k,?_,?_,?_,?_⟩
  · intro y hy
    have hh := (H _ (cube_of_radius (hy.trans (by omega)))).2
    change signedAxisMap (angleColor _).1 (angleColor _).2 (g y)=_
    rw [hh,hf]
  · intro y hy
    rw [hk]
    simpa only [extendLabel_gridSite] using lab _ (cube_of_radius (hy.trans (by omega)))
  · intro e he ha hy
    exact hid (outer (near e (by rw [he,readRadius_self];decide)) (pinnedTip_exterior e ha hy))
  · intro e he
    have h₁ : b e.1=a e.1+q := by
      simpa only [extendLabel_gridSite] using lab _ (cube_of_radius (he.trans (by omega)))
    have h₂ := lab _ (near e he)
    rcases e with ⟨z,i,c⟩
    cases c with
    | true =>
      rw [forward_value,forward_value] at h₂
      simp only [Seed.labelBond,if_true,principalBond,h₁,h₂,add_sub_add_right_eq_sub]
    | false =>
      by_cases hzero : (z i).val=0
      · have hq₀ := outer (near (z,i,false) he) (pinnedTip_exterior (z,i,false) (Or.inr hzero) rfl)
        simpa [Seed.labelBond,hzero,hq₀] using congrArg (fun u => principalBond u 0) h₁
      · simp [Seed.labelBond,hzero]

end
end RFHeisenberg.Collar
