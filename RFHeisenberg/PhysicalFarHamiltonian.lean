import RFHeisenberg.PhysicalRotationColor
import RFHeisenberg.CollarFarStencil

/-! Exact far-site cancellation for the corrected microscopic Hamiltonian. -/
namespace RFHeisenberg.Collar
open Chaining Seed KilledWalk
noncomputable section
variable {d N w : ℕ}

/-- The physical Hamiltonian summand at its actual positive-bond owner, including both pins. -/
def siteHamiltonian (J : ℝ) (g : Field d N) (U : Config d N) (x : Site d N) : ℝ :=
  J/2*(∑ i : Fin d, (chordSquared (U x) (pinnedValue U (nextSite x i))+
    if (x i).val=0 then chordSquared (U x) 0 else 0))-
    (g x 0*(U x).cos+g x 1*(U x).sin)

theorem sum_siteHamiltonian (J : ℝ) (g : Field d N) (U : Config d N) :
    (∑ x, siteHamiltonian J g U x)=hamiltonian J g U := by
  simp only [siteHamiltonian,hamiltonian,cleanEnergy,fieldPairing,Finset.sum_sub_distrib,Finset.mul_sum]

private theorem step_in_cube (x : Cell d) (i : Fin d) (b : Bool) : step x (i,b)∈cube x 1 := by
  apply (mem_cube ..).2
  intro j
  by_cases hj : j=i
  · subst j; cases b <;> simp [step]
    omega
  · cases b <;> simp [step,hj]

private theorem same_chord (u v q : Real.Angle) :
    chordSquared (u+q) (v+q)=chordSquared u v := by
  simp only [chordSquared,Real.Angle.cos_add,Real.Angle.sin_add]
  have h : q.sin^2+q.cos^2=1 := by
    induction q using Real.Angle.induction_on with
    | _ s => exact Real.sin_sq_add_cos_sq s
  linear_combination ((u.cos-v.cos)^2+(u.sin-v.sin)^2)*h

set_option maxHeartbeats 1000000 in
/-- Every stored physical summand outside the comparison tube agrees
samplewise in the simultaneously rotated field and the corrected trial. -/
theorem far_siteHamiltonian_eq (hd : 0<d) (hw : 0<w) (hN : w≤N) (P : Finset (Cell d))
    (hP : P.Nonempty) (hp : P⊆rectIndex d N w) (j : ℕ) (x : Site d N)
    (hx : rectOwner hw hN x∉tube (rectIndex d N w) P (j+20)) (a b : Config d N)
    (J μ t δ : ℝ) (r : ℕ) (hr : r≤w) (g : Field d N) :
    let A := tube (rectIndex d N w) P (j+8)
    let F := ownedSites (rectOwner hw hN) A
    ∀ (p : Real.Angle) (axis : (CoarseComplement A).ConnectedComponent → Real.Angle),
      p∈fourWells → (∀ c, axis c∈fourWells) →
      (∀ z, collarWeight F w z=1 → extendLabel b z=extendLabel a z+componentRotation N w A p axis z) →
      let g' := rotatedField (componentRotation N w A p axis) g
      siteHamiltonian J g' (correctedConfig μ t δ r g' b) x =
        siteHamiltonian J g (correctedConfig μ t δ r g a) x := by
  classical
  intro A F p axis hp' haxes htrace g'
  let U := correctedConfig μ t δ r g a
  let V := correctedConfig μ t δ r g' b
  obtain ⟨q,hq,hgeo⟩ := far_stencil_rotation hw hN P hP hp j x hx p axis hp' haxes
  obtain ⟨k,hk,hfield⟩ := angleColor_action (d:=d) (N:=N) hq
  have hxc : gridSite x∈cube (gridSite x) 1 := (mem_cube ..).2 (fun _ => by omega)
  have hbig {z} (hz : z∈cube (gridSite x) 1) : z∈cube (gridSite x) (2*w) :=
    (mem_cube ..).2 fun i => by have := (mem_cube ..).1 hz i; push_cast; omega
  have hread (v : Site d N) (hv : gridSite v∈cube (gridSite x) 1)
      (z : Site d N) (hrz : responseRadius v z≤r) : g' z=(quarterSpinField^[k.val]) g z := by
    have hnear : gridSite z∈cube (gridSite x) (2*w) := by
      apply (mem_cube ..).2
      intro i
      have ha := (mem_cube ..).1 hv i
      have hb := (Finset.le_sup (s:=Finset.univ) (f:=fun i => ((gridSite z-gridSite v) i).natAbs)
        (Finset.mem_univ i)).trans hrz
      change (gridSite z i-gridSite v i).natAbs≤r at hb
      push_cast; omega
    obtain ⟨_,he⟩ := hgeo _ hnear
    change signedAxisMap (angleColor _).1 (angleColor _).2 (g z)=_
    rw [he]
    exact hfield g z
  have labels (z) (hz : z∈cube (gridSite x) 1) : extendLabel b z=extendLabel a z+q := by
    obtain ⟨hη,hρ⟩ := hgeo z (hbig hz)
    exact (htrace z hη).trans (congrArg (extendLabel a z+·) hρ)
  have hu : ∀ z∈cube (gridSite x) 1, extendLabel V z=extendLabel U z+q := by
    intro z hz
    by_cases hi : z∈Set.range (gridSite (d:=d) (N:=N))
    · obtain ⟨v,rfl⟩ := hi
      have hh : b v=a v+q := by simpa only [extendLabel_gridSite] using labels (gridSite v) hz
      simp only [extendLabel_gridSite,V,U,correctedConfig,hh,← hk]
      exact physical_site_quarter_covariance hd μ t δ r v g g' k.val (hread v hz) (a v)
    · have he : q=0 := by
        have h := labels z hz
        simpa only [extendLabel_exterior a hi,extendLabel_exterior b hi,zero_add] using h.symm
      simp [extendLabel_exterior V hi,extendLabel_exterior U hi,he]
  have hvx : V x=U x+q := by simpa using hu _ hxc
  have hf := (corrected_pair_energy_unchanged hd μ t δ r x x g g' a b k.val (hread x hxc) (hread x hxc)
    (by simpa [hk] using labels _ hxc) (by simpa [hk] using labels _ hxc)).1
  have hedge (i : Fin d) :
      chordSquared (V x) (pinnedValue V (nextSite x i))=chordSquared (U x) (pinnedValue U (nextSite x i)) := by
    have ht := hu _ (step_in_cube (gridSite x) i true)
    rw [forward_value,forward_value] at ht
    rw [hvx,ht,same_chord]
  have hpin (i : Fin d) (h : (x i).val=0) : chordSquared (V x) 0=chordSquared (U x) 0 := by
    let z := step (gridSite x) (i,false)
    have he : z∉Set.range (gridSite (d:=d) (N:=N)) :=
      exterior_of_pin i (Or.inl (by simp [z,step,gridSite,h]))
    have hh := labels z (step_in_cube (gridSite x) i false)
    have hq0 : q=0 := by simpa [extendLabel_exterior a he,extendLabel_exterior b he] using hh.symm
    simp [hvx,hq0]
  change siteHamiltonian J g' V x = siteHamiltonian J g U x
  unfold siteHamiltonian
  change _-(g' x 0*(V x).cos+g' x 1*(V x).sin)=_
  rw [show g' x 0*(V x).cos+g' x 1*(V x).sin=g x 0*(U x).cos+g x 1*(U x).sin from hf]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [hedge i]
  by_cases h : (x i).val=0
  · simp only [if_pos h,hpin i h]
  · simp only [if_neg h]

/-- The exact microscopic energy of an arbitrary block selection, with owners
identical to the ones used by the annular label cost. -/
def regionHamiltonian (J : ℝ) (g : Field d N) (U : Config d N) (hw : 0<w) (hN : w≤N)
    (B : Finset (Cell d)) := ∑ x : Site d N, if rectOwner hw hN x∈B then siteHamiltonian J g U x else 0

/-- The entire energy difference between the two corrected configurations
comes from the physical annulus and its interior. -/
theorem collar_hamiltonian_difference (hd : 0<d) (hw : 0<w) (hN : w≤N) (P : Finset (Cell d))
    (hP : P.Nonempty) (hp : P⊆rectIndex d N w) (j : ℕ) (a b : Config d N)
    (J μ t δ : ℝ) (r : ℕ) (hr : r≤w) (g : Field d N) :
    let A := tube (rectIndex d N w) P (j+8)
    let F := ownedSites (rectOwner hw hN) A
    let B := tube (rectIndex d N w) P (j+20)
    ∀ (p : Real.Angle) (axis : (CoarseComplement A).ConnectedComponent → Real.Angle),
      p∈fourWells → (∀ c, axis c∈fourWells) →
      (∀ z, collarWeight F w z=1 → extendLabel b z=extendLabel a z+componentRotation N w A p axis z) →
      let g' := rotatedField (componentRotation N w A p axis) g
      let U := correctedConfig μ t δ r g a
      let V := correctedConfig μ t δ r g' b
      hamiltonian J g U-hamiltonian J g' V =
        regionHamiltonian J g U hw hN B-regionHamiltonian J g' V hw hN B := by
  intro A F B p axis hp' haxes htrace g' U V
  rw [← sum_siteHamiltonian,← sum_siteHamiltonian]
  unfold regionHamiltonian
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : rectOwner hw hN x∈B
  · simp [hx]
  · have hh : siteHamiltonian J g' V x=siteHamiltonian J g U x :=
      far_siteHamiltonian_eq hd hw hN P hP hp j x hx a b J μ t δ r hr g p axis hp' haxes htrace
    simp [hx,hh]


end
end RFHeisenberg.Collar
