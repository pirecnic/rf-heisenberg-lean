import RFHeisenberg.PhysicalCollarAnnulus
import RFHeisenberg.CollarPinPayment

/-! The annular energy inequality for component rotations matching the selected collar axes. -/

namespace RFHeisenberg.Collar
open Seed KilledWalk
open scoped BigOperators
noncomputable section

/-- The physical W.4 comparison given the collar-component matching. The rotation has
to agree on each nonconstant or retained bond, map the selected interior axes to the
common target, and respect the exterior pins. All annular energy bounds are conclusions. -/
theorem rectangular_collar_surgery (d : ℕ) :
    ∃ K : ℝ, 0<K ∧ ∀ {N w : ℕ} (hw : 2≤w) (hN : w≤N) (a : Config d N)
      (P : Finset (Cell d)) (hP : P.Nonempty) (hp : P ⊆ rectIndex d N w) (j : ℕ),
    let o := rectOwner (d:=d) (by omega : 0<w) hN
    let I := rectIndex d N w
    let U := tube I P (j+20)
    let A := ownedSites o (tube I P (j+8))
    let η := collarWeight A w
    let B := ownedBonds o U
    let V := ownedSites o U
    let E := collarTransitionEdges B η
    let T := V.filter fun z => 0<η z ∧ η z<1
    let S := (E.image Prod.fst ∪ E.image Block.bondTip) ∪ T
    let D := fun z : Config d N => labelCost z w o (fun e => o e.1)
    ∃ axes : Wall.Cell d N w → Real.Angle, (∀ b, axes b ∈ fourWells) ∧
      (∀ b, (w:ℝ)⁻¹^2*(∑ k : Wall.Shape b, dist (a (Wall.embed b k)) (axes b)^2) ≤
        (32*(d:ℝ)+2)*D a (blockIndex b)) ∧
      ∀ (p : Real.Angle), p ∈ fourWells → ∀ (r : Block.LatticePoint d → Real.Angle),
      (∀ z, r z ∈ fourWells) →
      (∀ z ∉ Set.range (gridSite (d:=d) (N:=N)), r z=0) →
      (∀ z ∉ Set.range (gridSite (d:=d) (N:=N)), η z=1 ∨ p=0) →
      (∀ e ∈ B, 0<max (η e.1) (η (Block.bondTip e)) → r e.1=r (Block.bondTip e)) →
      (∀ (b : Wall.Cell d N w) (k : Wall.Shape b), gridSite (Wall.embed b k) ∈ S →
        r (gridSite (Wall.embed b k))=p-axes b) →
      ∃ b : Config d N,
        (∀ z, η z=0 → extendLabel b z=p) ∧
        (∀ z, η z=1 → extendLabel b z=extendLabel a z+r z) ∧
        (∑ c ∈ U, D b c) ≤ K*(1+Real.log w)*
          ((∑ c ∈ tube I P (j+30), D a c)-∑ c ∈ tube I P j, D a c) := by
  classical
  obtain ⟨C,hC,h⟩ := owned_physical_collar_budget d
  let M := (1+4*(d:ℝ))*(32*(d:ℝ)+2)+3
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨1+C*M,by positivity,?_⟩
  intro N w hw hN a P hP hp j o I U A η B V E T S D
  have hw' : 0<w := by omega
  choose axes haxes hcost using exists_rectangular_block_axis a hw' hN
  refine ⟨axes,haxes,hcost,?_⟩
  intro p hpwell r hr hrout hpin hbond hmatch
  let u : Config d N := fun x => a x+r (gridSite x)
  have hu (z) : extendLabel u z=extendLabel a z+r z := by
    by_cases hz : z ∈ Set.range (gridSite (d:=d) (N:=N))
    · obtain ⟨x,rfl⟩ := hz
      simp [u]
    · simp [extendLabel_exterior _ hz,hrout z hz]
  obtain ⟨b,h₀,h₁,_,hbudget⟩ := h A w hw o U u p hpwell hpin
  refine ⟨b,h₀,fun z hz => (h₁ z hz).trans (hu z),?_⟩
  let R := B.filter fun e => η e.1=1 ∧ η (Block.bondTip e)=1
  let V₁ := V.filter fun z => η z=1
  let ex (q : Config d N) (e : Block.LatticeBond d) :=
    (principalBond (extendLabel q e.1) (extendLabel q (Block.bondTip e)))^2
  let well (q : Config d N) (z) := (Metric.infDist (extendLabel q z) fourWells)^2
  let W := (w:ℝ)⁻¹^2
  let L := 1+Real.log (w:ℝ)
  let Δ := (∑ c ∈ tube I P (j+30), D a c)-∑ c ∈ tube I P j, D a c
  let H := tube I P (j+13) \ tube I P (j+8)
  let Q := (Finset.univ : Finset (Site d N)).image gridSite
  have hEq (e) (he : e ∈ B) (he' : 0<max (η e.1) (η (Block.bondTip e))) :
      ex u e=ex a e := by
    simp only [ex,hu,hbond e he he',principalBond,add_sub_add_right_eq_sub]
  have eret : (∑ e ∈ R, ex u e)=∑ e ∈ R, ex a e := by
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨he,h₁,h₂⟩ := Finset.mem_filter.mp he
    apply hEq e he
    rw [h₁,h₂,max_self]
    norm_num
  have etrans : (∑ e ∈ E, ex u e)=∑ e ∈ E, ex a e :=
    Finset.sum_congr rfl (fun e he => hEq e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2.2)
  have ew : (∑ z ∈ V₁, well u z)=∑ z ∈ V₁, well a z :=
    Finset.sum_congr rfl (fun z _ => by simp only [well,hu,infDist_add_axis _ _ (hr z)])
  obtain ⟨hret,hE⟩ := annulus_original_costs a hw hN P hP hp j
  change (∑ e ∈ R, ex a e)+W*(∑ z ∈ V₁, well a z) ≤ Δ at hret
  change (∑ e ∈ E, ex a e) ≤ Δ at hE
  have hD (c) : 0≤D a c := labelCost_nonneg .. 
  have hshell : H ⊆ tube I P (j+30) \ tube I P j :=
    Finset.sdiff_subset_sdiff (tube_mono I P (by omega)) (tube_mono I P (by omega))
  have hH := subset_annulus_budget I P H (D a) hD j 30 hshell
  have hsites := charged_interior_payment a u hw' hN H S p axes
    (fun x hx => charged_site_owner_shell hw hN P hP hp j B V x hx)
    (fun j k hk => by dsimp [u]; rw [hmatch j k hk]; abel) hcost
  have hQ : S.filter (fun z => z ∈ Set.range (gridSite (d:=d) (N:=N)))=S∩Q := by
    ext z
    simp [Q,Set.mem_range]
  rw [hQ] at hsites
  have hsites' : W*(∑ z ∈ S∩Q, dist (extendLabel u z) p^2) ≤ (32*(d:ℝ)+2)*Δ :=
    hsites.trans (mul_le_mul_of_nonneg_left hH (by positivity))
  have hpay := physical_collar_pin_payment o U E T (Finset.filter_subset ..) (Finset.filter_subset ..)
    (extendLabel u) p
  change (∑ z ∈ S, chordSquared (extendLabel u z) p) ≤ (1+4*(d:ℝ))*
    (∑ z ∈ S∩Q, dist (extendLabel u z) p^2) + 2*(∑ e ∈ E, ex u e) at hpay
  rw [etrans] at hpay
  have hW : 0≤W := sq_nonneg _
  have hwR : (1:ℝ)≤w := by exact_mod_cast (show 1≤w by omega)
  have hi := inv_le_one_of_one_le₀ hwR
  have hW1 : W≤1 := by
    have hi2 := pow_le_pow_left₀ (inv_nonneg.mpr (by positivity : (0:ℝ)≤w)) hi 2
    simpa only [one_pow] using hi2
  have hΔ : 0≤Δ := (Finset.sum_nonneg (fun e (_ : e ∈ E) => sq_nonneg _)).trans hE
  have ht := mul_le_mul_of_nonneg_left hpay hW
  have hew := (mul_le_mul_of_nonneg_left hE hW).trans (by simpa using mul_le_mul_of_nonneg_right hW1 hΔ)
  have hpaid : (∑ e ∈ E, ex a e) + W*(∑ z ∈ S, chordSquared (extendLabel u z) p) ≤ M*Δ := by
    dsimp only [M]
    have hdev := mul_le_mul_of_nonneg_left hsites' (show 0≤1+4*(d:ℝ) by positivity)
    linarith only [hE,hew,ht,hdev]
  change (∑ c ∈ U, D b c) ≤ (∑ e ∈ R, ex u e)+ W*(∑ z ∈ V₁, well u z)+
    C*L*((∑ e ∈ E, ex u e)+W*(∑ z ∈ S, chordSquared (extendLabel u z) p)) at hbudget
  rw [eret,ew,etrans] at hbudget
  have hlog := Real.log_nonneg hwR
  have hL : 0≤L := by dsimp [L]; linarith
  have hfinal := add_le_add hret (mul_le_mul_of_nonneg_left hpaid (mul_nonneg hC.le hL))
  apply hbudget.trans (hfinal.trans ?_)
  change Δ+C*L*(M*Δ) ≤ (1+C*M)*L*Δ
  dsimp only [L]
  nlinarith only [mul_nonneg hlog hΔ]

end
end RFHeisenberg.Collar
