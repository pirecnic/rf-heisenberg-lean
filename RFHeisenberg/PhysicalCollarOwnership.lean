import RFHeisenberg.CircleCollarProfile
import RFHeisenberg.ActualSeedGeometry
import RFHeisenberg.RelativeAxisAction

/-! The finite-box block energy expressed on geometric bonds, including both pinning faces. -/

namespace RFHeisenberg.Collar
open KilledWalk
open scoped BigOperators
noncomputable section
variable {d N : ℕ}

private theorem gridSite_inj : Function.Injective (gridSite (d := d) (N := N)) := by
  intro x y h
  funext i
  apply Fin.ext
  simpa [gridSite] using congrFun h i

/-- Extend a physical configuration by its prescribed exterior angle zero. -/
def extendLabel (a : Config d N) (z : Block.LatticePoint d) : Real.Angle := by
  classical
  exact if h : ∃ x : Site d N, gridSite x=z then a h.choose else 0

@[simp] theorem extendLabel_gridSite (a : Config d N) (x : Site d N) :
    extendLabel a (gridSite x)=a x := by
  classical
  have h : ∃ y : Site d N, gridSite y=gridSite x := ⟨x,rfl⟩
  simp [extendLabel,h,gridSite_inj h.choose_spec]

theorem extendLabel_exterior (a : Config d N) {z : Block.LatticePoint d}
    (hz : z ∉ Set.range (gridSite (d := d) (N := N))) : extendLabel a z=0 := by
  classical
  exact dif_neg hz

theorem exterior_of_pin {z : Block.LatticePoint d} (i : Fin d)
    (hz : z i = -1 ∨ z i=N) : z ∉ Set.range (gridSite (d := d) (N := N)) := by
  rintro ⟨x,rfl⟩
  have := gridSite_interior x i
  omega

/-- The lower pin is represented by the positive geometric bond ending at its owner site. -/
def physicalBond (e : PinnedEdgeSlot d N) : Block.LatticeBond d := (bondPosition e,e.2.1)

private theorem forward_tip (x : Site d N) (i : Fin d) :
    Block.bondTip (physicalBond (x,i,true)) = step (gridSite x) (i,true) := by
  funext j
  by_cases h : j=i
  · subst j
    simp [Block.bondTip_apply,physicalBond,bondPosition,step]
  · simp [Block.bondTip_apply,physicalBond,bondPosition,step,h]

private theorem lower_tip (x : Site d N) (i : Fin d) :
    Block.bondTip (physicalBond (x,i,false)) = gridSite x := by
  funext j
  by_cases h : j=i <;> simp [Block.bondTip_apply,physicalBond,bondPosition,step,h]

theorem physicalBond_incident (e : PinnedEdgeSlot d N) :
    Block.Incident (gridSite e.1) (physicalBond e) := by
  rcases e with ⟨x,i,b⟩
  cases b
  · exact Or.inr (lower_tip x i).symm
  · exact Or.inl rfl

theorem physicalBond_injective {e f : PinnedEdgeSlot d N}
    (he : ActivePinnedSlot e) (hf : ActivePinnedSlot f) (h : physicalBond e=physicalBond f) :
    e=f := by
  rcases e with ⟨x,i,a⟩
  rcases f with ⟨y,j,b⟩
  have hij : i=j := congrArg Prod.snd h
  subst j
  have hpos : bondPosition (x,i,a)=bondPosition (y,i,b) := congrArg Prod.fst h
  have hi := congrFun hpos i
  cases a <;> cases b
  · have htip := congrArg Block.bondTip h
    rw [lower_tip,lower_tip] at htip
    rw [gridSite_inj htip]
  · simp [ActivePinnedSlot] at he
    simp [bondPosition,step,gridSite,he] at hi
  · simp [ActivePinnedSlot] at hf
    simp [bondPosition,step,gridSite,hf] at hi
  · rw [gridSite_inj (show gridSite x=gridSite y from hpos)]

theorem forward_value (a : Config d N) (x : Site d N) (i : Fin d) :
    extendLabel a (step (gridSite x) (i,true))=pinnedValue a (nextSite x i) := by
  cases hn : nextSite x i with
  | some y => rw [← next_grid_position hn,extendLabel_gridSite]; rfl
  | none =>
    apply extendLabel_exterior
    apply exterior_of_pin i (Or.inr ?_)
    have hx := (x i).isLt
    unfold nextSite at hn
    split at hn
    · contradiction
    · simp [gridSite,step]; omega

theorem labelBond_sq_physical (a : Config d N) {e : PinnedEdgeSlot d N}
    (he : ActivePinnedSlot e) :
    (Seed.labelBond a e)^2 =
      (principalBond (extendLabel a (physicalBond e).1)
        (extendLabel a (Block.bondTip (physicalBond e))))^2 := by
  rcases e with ⟨x,i,b⟩
  cases b
  · have hl : (x i).val=0 := by simpa [ActivePinnedSlot] using he
    have hp : extendLabel a (physicalBond (x,i,false)).1=0 :=
      extendLabel_exterior a (exterior_of_pin i (Or.inl (by
        simp [physicalBond,bondPosition,step,gridSite,hl])))
    rw [hp,lower_tip,extendLabel_gridSite]
    simp only [Seed.labelBond,Bool.false_eq_true,if_false,hl,if_true,principalBond_sq_dist]
    rw [dist_comm]
  · rw [forward_tip,forward_value]
    change (principalBond (a x) _)^2=(principalBond (extendLabel a (gridSite x)) _)^2
    rw [extendLabel_gridSite]

/-- Sites and active physical bonds owned by a prescribed collection of coarse blocks. -/
def ownedSites (owner : Site d N → Seed.Cell d) (C : Finset (Seed.Cell d)) :
    Finset (Block.LatticePoint d) :=
  (Finset.univ.filter fun x => owner x ∈ C).image gridSite

def ownedBonds (owner : Site d N → Seed.Cell d) (C : Finset (Seed.Cell d)) :
    Finset (Block.LatticeBond d) :=
  (Finset.univ.filter fun e : PinnedEdgeSlot d N =>
    ActivePinnedSlot e ∧ owner e.1 ∈ C).image physicalBond

private theorem sum_by_owner {α β : Type*} [Fintype α] [DecidableEq β]
    (C : Finset β) (owner : α → β) (v : α → ℝ) :
    (∑ b ∈ C, ∑ x : α, if owner x=b then v x else 0) =
      ∑ x ∈ Finset.univ.filter (fun x => owner x ∈ C), v x := by
  classical
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  simp

/-- Exact physical block accounting. Every crossing pin bond is assigned to the block
containing its interior endpoint. No multiplicity constant is needed. -/
theorem labelCost_eq_owned (a : Config d N) (w : ℕ)
    (owner : Site d N → Seed.Cell d) (C : Finset (Seed.Cell d)) :
    (∑ b ∈ C, Seed.labelCost a w owner (fun e => owner e.1) b) =
      (∑ e ∈ ownedBonds owner C, (principalBond (extendLabel a e.1)
        (extendLabel a (Block.bondTip e)))^2) +
      (w:ℝ)⁻¹^2 * ∑ x ∈ ownedSites owner C, (Metric.infDist (extendLabel a x) fourWells)^2 := by
  classical
  simp only [Seed.labelCost,Finset.sum_add_distrib,← Finset.mul_sum,sum_by_owner]
  congr 1
  · unfold ownedBonds
    rw [Finset.sum_image]
    · rw [Finset.sum_filter,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : ActivePinnedSlot e
      · simp [h,labelBond_sq_physical a h]
      · obtain ⟨x,i,b⟩ := e
        cases b <;> simp_all [ActivePinnedSlot,Seed.labelBond]
    · intro e he f hf h
      exact physicalBond_injective (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp hf).2.1 h
  · unfold ownedSites
    rw [Finset.sum_image (fun _ _ _ _ h => gridSite_inj h)]
    simp

/-- The collar trial as an admissible finite-box configuration, with the sum of the
actual block costs on the left and only the original retained and transition terms
on the right. The exterior condition includes the case of a zero collar axis. -/
theorem owned_physical_collar_budget (d : ℕ) :
    ∃ K : ℝ, 0<K ∧ ∀ {N : ℕ} (A : Finset (Block.LatticePoint d)) (w : ℕ), 2≤w →
      ∀ (owner : Site d N → Seed.Cell d) (C : Finset (Seed.Cell d))
        (u : Config d N) (p : Real.Angle), p ∈ fourWells →
      let η := collarWeight A w
      let B := ownedBonds owner C
      let V := ownedSites owner C
      let E := collarTransitionEdges B η
      let T := V.filter fun x => 0<η x ∧ η x<1
      let S := (E.image Prod.fst ∪ E.image Block.bondTip) ∪ T
      let R := B.filter fun e => η e.1=1 ∧ η (Block.bondTip e)=1
      let V₁ := V.filter fun x => η x=1
      (∀ z ∉ Set.range (gridSite (d:=d) (N:=N)), η z=1 ∨ p=0) →
      ∃ b : Config d N,
        (∀ z, η z=0 → extendLabel b z=p) ∧
        (∀ z, η z=1 → extendLabel b z=extendLabel u z) ∧
        (∀ z, extendLabel u z=p → extendLabel b z=p) ∧
        (∑ c ∈ C, Seed.labelCost b w owner (fun e => owner e.1) c) ≤
          (∑ e ∈ R, (principalBond (extendLabel u e.1) (extendLabel u (Block.bondTip e)))^2) +
          (w:ℝ)⁻¹^2*(∑ z ∈ V₁, (Metric.infDist (extendLabel u z) fourWells)^2) +
          K*(1+Real.log w)*((∑ e ∈ E,
            (principalBond (extendLabel u e.1) (extendLabel u (Block.bondTip e)))^2) +
            (w:ℝ)⁻¹^2*∑ z ∈ S, chordSquared (extendLabel u z) p) := by
  classical
  obtain ⟨K,hK,h⟩ := physical_full_collar_budget d
  refine ⟨K,hK,?_⟩
  intro N A w hw owner C u p hp η B V E T S R V₁ hpin
  obtain ⟨y,h₀,h₁,hfix,hQ,hbudget⟩ :=
    h A w (by exact_mod_cast hw) B V (extendLabel u) p hp
  let b : Config d N := fun x => y (gridSite x)
  have hext : extendLabel b=y := by
    funext z
    by_cases hz : z ∈ Set.range (gridSite (d:=d) (N:=N))
    · obtain ⟨x,rfl⟩ := hz
      exact extendLabel_gridSite b x
    · rw [extendLabel_exterior b hz]
      exact (hQ (Set.range (gridSite (d:=d) (N:=N)))ᶜ
        (fun x hx => extendLabel_exterior u hx) (fun x hx => hpin x hx) z hz).symm
  refine ⟨b,?_,?_,?_,?_⟩
  · simpa only [hext] using h₀
  · simpa only [hext] using h₁
  · simpa only [hext] using hfix
  · rw [labelCost_eq_owned,hext]
    exact hbudget

end
end RFHeisenberg.Collar
