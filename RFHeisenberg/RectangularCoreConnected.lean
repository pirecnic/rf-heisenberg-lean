import RFHeisenberg.LatticeBoxReachable
import RFHeisenberg.RectangularCollarGeometry

/-! Nearest-neighbor connectivity of physical rectangular tubes around a connected core. -/

namespace RFHeisenberg.Collar
open Seed Chaining
variable {d N w : ℕ}

theorem mem_rectIndex_iff (v : Cell d) :
    v ∈ rectIndex d N w ↔ ∀ i, 0≤v i ∧ v i<((N/w:ℕ):ℤ) := by
  constructor
  · rintro hv i
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hv
    change 0≤((b i).val:ℤ) ∧ ((b i).val:ℤ)<((N/w:ℕ):ℤ)
    exact ⟨Int.natCast_nonneg _,by exact_mod_cast (b i).isLt⟩
  · intro hv
    let b : Wall.Cell d N w := fun i => ⟨(v i).toNat,by have := hv i; omega⟩
    exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,funext (fun i => Int.toNat_of_nonneg (hv i).1)⟩

theorem rectangular_tube_connected (P : Finset (Cell d)) (hp : P⊆rectIndex d N w)
    (hc : ((latticeGraph d).induce (P : Set _)).Connected) (r : ℕ) :
    ((latticeGraph d).induce (tube (rectIndex d N w) P r : Set _)).Connected := by
  classical
  let T := tube (rectIndex d N w) P r
  have hPT : (P : Set (Cell d)) ⊆ (T : Set (Cell d)) := by
    intro p hp'
    exact mem_tube.mpr ⟨hp hp',p,hp',(mem_cube ..).2 (fun i => by omega)⟩
  let incl := (latticeGraph d).induceHomOfLE hPT
  have anchor (x : (T : Set (Cell d))) : ∃ p : (P : Set (Cell d)),
      ((latticeGraph d).induce (T : Set (Cell d))).Reachable x (incl p) := by
    obtain ⟨hx,p,hp',hxp⟩ := mem_tube.mp x.property
    refine ⟨⟨p,hp'⟩,box_reachable _ _ _ ?_⟩
    intro v hv
    change (∀ i, min (x.val i) (p i)≤v i ∧ v i≤max (x.val i) (p i)) at hv
    apply mem_tube.mpr
    refine ⟨(mem_rectIndex_iff ..).2 ?_,p,hp',(mem_cube ..).2 ?_⟩
    · intro i
      have := (mem_rectIndex_iff ..).1 hx i
      have := (mem_rectIndex_iff ..).1 (hp hp') i
      have := hv i
      omega
    · intro i
      have := (mem_cube ..).1 hxp i
      have := hv i
      omega
  have hn := hc.nonempty
  obtain ⟨p⟩ := hn
  letI : Nonempty ↥(T : Set (Cell d)) := ⟨incl p⟩
  constructor
  intro x y
  obtain ⟨a,ha⟩ := anchor x
  obtain ⟨b,hb⟩ := anchor y
  exact ha.trans (((hc a b).map incl.toHom).trans hb.symm)

end RFHeisenberg.Collar
