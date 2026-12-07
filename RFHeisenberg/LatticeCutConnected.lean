import RFHeisenberg.LatticeSquarePotential
import RFHeisenberg.ConnectedTour

/-! Connectivity of a lattice cut by chains of unit coordinate squares. -/

namespace RFHeisenberg.Chaining
open Block SimpleGraph
noncomputable section
variable {d : ℕ}

/-- The four (positively oriented) bonds around a unit coordinate square. -/
def squareBonds (x : LatticePoint d) (i j : Fin d) : Finset (LatticeBond d) :=
  {(x,i), (bondTip (x,i),j), (x,j), (bondTip (x,j),i)}

private theorem square_opposite (x : LatticePoint d) (i j : Fin d) :
    bondTip (bondTip (x,i),j)=bondTip (bondTip (x,j),i) := by
  funext k
  simp only [bondTip_apply]
  omega

private theorem walk_function_constant {V L : Type*} {G : SimpleGraph V} (f : V → L)
    (h : ∀ a b, G.Adj a b → f a=f b) {a b : V} (w : G.Walk a b) : f a=f b := by
  induction w with
  | nil => rfl
  | cons hab _ ih => exact (h _ _ hab).trans ih

private theorem bool_cut_sides (a b c d : Bool) (hab : a≠b) (hcd : c≠d) :
    (a=c ∧ b=d) ∨ (b=c ∧ d=a) := by
  revert hab hcd
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- If the two sides of a nearest-neighbor cut are connected, every label of
its crossing bonds that agrees on each unit square is constant over the cut. -/
theorem cut_label_constant {L : Type*} (s : LatticePoint d → Bool)
    (hside : ∀ b : Bool, ((latticeGraph d).induce {x | s x=b}).Preconnected)
    (label : LatticeBond d → L)
    (hlocal : ∀ x i j, i≠j → ∀ e ∈ squareBonds x i j, ∀ f ∈ squareBonds x i j,
      s e.1 ≠ s (bondTip e) → s f.1 ≠ s (bondTip f) → label e=label f)
    (e f : LatticeBond d) (he : s e.1 ≠ s (bondTip e)) (hf : s f.1 ≠ s (bondTip f)) :
    label e=label f := by
  classical
  let χ := fun x : LatticePoint d => if s x then (1:ℤ) else 0
  let g := fun q : LatticeBond d => χ (bondTip q)-χ q.1
  let F := fun q : LatticeBond d => if label q=label e then g q else 0
  have hzero (q : LatticeBond d) (hq : s q.1=s (bondTip q)) : g q=0 := by simp [g,χ,hq]
  have hsq (x : LatticePoint d) (i j : Fin d) :
      F (x,i)+F (bondTip (x,i),j)=F (x,j)+F (bondTip (x,j),i) := by
    by_cases hij : i=j
    · subst j; rfl
    let B := squareBonds x i j
    by_cases hex : ∃ q ∈ B, s q.1≠s (bondTip q) ∧ label q=label e
    · obtain ⟨q,hq,hqc,hql⟩ := hex
      have hg (r) (hr : r ∈ B) : F r=g r := by
        by_cases hrc : s r.1=s (bondTip r)
        · simp [F,hzero r hrc]
        · have hm := (hlocal x i j hij r hr q hq hrc hqc).trans hql
          simp [F,hm]
      rw [hg _ (by simp [B,squareBonds]),hg _ (by simp [B,squareBonds]),
        hg _ (by simp [B,squareBonds]),hg _ (by simp [B,squareBonds])]
      simp only [g,square_opposite x i j]
      abel
    · have hz (r) (hr : r ∈ B) : F r=0 := by
        by_cases hrc : s r.1=s (bondTip r)
        · simp [F,hzero r hrc]
        · have hm : label r≠label e := fun hh => hex ⟨r,hr,hrc,hh⟩
          simp [F,hm]
      simp only [hz _ (by simp [B,squareBonds] : (x,i)∈B),
        hz _ (by simp [B,squareBonds] : (bondTip (x,i),j)∈B),
        hz _ (by simp [B,squareBonds] : (x,j)∈B),
        hz _ (by simp [B,squareBonds] : (bondTip (x,j),i)∈B)]
  obtain ⟨u,hu⟩ := exists_lattice_potential F hsq
  have hconst (x y : LatticePoint d) (hxy : s x=s y) : u x=u y := by
    let S : Set (LatticePoint d) := {z | s z=s x}
    let a : S := ⟨x,rfl⟩
    let b : S := ⟨y,hxy.symm⟩
    obtain ⟨w⟩ := hside (s x) a b
    apply walk_function_constant (fun z : S => u z.val) _ w
    intro v v' hv
    have hss := v.property.trans v'.property.symm
    obtain ⟨i,hh|hh⟩ := (show (latticeGraph d).Adj v.val v'.val from hv)
    · have h := hu (v.val,i)
      have hz := hzero (v.val,i) (hh ▸ hss)
      rw [← hh] at h
      exact (sub_eq_zero.mp (by simpa only [F,hz,ite_self] using h)).symm
    · have h := hu (v'.val,i)
      have hz := hzero (v'.val,i) (hh ▸ hss.symm)
      rw [← hh] at h
      exact sub_eq_zero.mp (by simpa only [F,hz,ite_self] using h)
  have hune : u (bondTip e)≠u e.1 := by
    have h := hu e
    have hh : χ (bondTip e)≠χ e.1 := by
      cases hb : s e.1 <;> cases ht : s (bondTip e)
      · exact (he (hb.trans ht.symm)).elim
      · simp [χ,hb,ht]
      · simp [χ,hb,ht]
      · exact (he (hb.trans ht.symm)).elim
    intro heq
    apply hh
    apply sub_eq_zero.mp
    simpa [F,g,heq] using h.symm
  by_contra hn
  have h := hu f
  have heq : u (bondTip f)=u f.1 := sub_eq_zero.mp (by simpa [F,Ne.symm hn] using h)
  rcases bool_cut_sides _ _ _ _ he hf with ⟨hbase,htip⟩|htip
  ·
    exact hune ((hconst _ _ htip).trans (heq.trans (hconst _ _ hbase.symm)))
  ·
    exact hune ((hconst _ _ htip.1).trans (heq.symm.trans (hconst _ _ htip.2)))

end
end RFHeisenberg.Chaining
