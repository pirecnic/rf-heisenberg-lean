import RFHeisenberg.LatticeCutConnected
import RFHeisenberg.LatticeBoxPaths
import RFHeisenberg.ComplementSideConnected
import RFHeisenberg.AnimalTour

/-! Star connectivity of each thick side of a lattice contour, including holes. -/
namespace RFHeisenberg.Chaining
open Block SimpleGraph Seed
noncomputable section
variable {d : ℕ}

/-- Sites in this complementary component within the given sup-distance of the core. -/
def thickSide (T : Set (LatticePoint d))
    (C : ((latticeGraph d).induce Tᶜ).ConnectedComponent) (r : ℕ) : Set (LatticePoint d) :=
  {x | x ∈ componentSide (latticeGraph d) T C ∧ ∃ a ∈ T, x ∈ cube a r}

private theorem nn_in_cube {a b : LatticePoint d} (h : (latticeGraph d).Adj a b)
    {r : ℕ} (hr : 1≤r) : b ∈ cube a r := by
  apply (mem_cube ..).2
  intro k
  obtain ⟨i,h|h⟩ := h
  · rw [h]; by_cases hk : k=i <;> simp [bondTip_apply,hk]
    omega
  · have hh := congrFun h k
    simp only [bondTip_apply] at hh
    split at hh <;> omega

theorem square_coord (x : LatticePoint d) (i j : Fin d) (hij : i≠j)
    (e : LatticeBond d) (he : e ∈ squareBonds x i j)
    (v : LatticePoint d) (hv : v=e.1 ∨ v=bondTip e) (k : Fin d) :
    x k≤v k ∧ v k≤x k+1 := by
  simp [squareBonds] at he
  rcases he with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl <;>
    by_cases hi : k=i <;> by_cases hj : k=j <;> simp_all [bondTip_apply]

def sidePoint (D : Set (LatticePoint d)) (e : LatticeBond d) : LatticePoint d :=
  open Classical in if e.1∈D then e.1 else bondTip e

theorem sidePoint_end (D : Set (LatticePoint d)) (e : LatticeBond d) :
    sidePoint D e=e.1 ∨ sidePoint D e=bondTip e := by
  unfold sidePoint
  split <;> simp_all

private theorem edge_in_thick {T : Set (LatticePoint d)}
    {C : ((latticeGraph d).induce Tᶜ).ConnectedComponent} {r : ℕ} (hr : 1≤r)
    (e : LatticeBond d)
    (hc : ¬(e.1 ∈ componentSide _ T C ↔ bondTip e ∈ componentSide _ T C)) :
    sidePoint (componentSide _ T C) e ∈ thickSide T C r := by
  classical
  let D := componentSide (latticeGraph d) T C
  have hadj : (latticeGraph d).Adj e.1 (bondTip e) := ⟨e.2,Or.inl rfl⟩
  by_cases hb : e.1 ∈ D
  · have ht : bondTip e ∈ T := by
      by_contra hn
      exact hc (iff_of_true hb (side_adjacent hb hn hadj))
    simpa [sidePoint,D,hb] using
      (show e.1 ∈ thickSide T C r from ⟨hb,bondTip e,ht,nn_in_cube hadj.symm hr⟩)
  · have ht : bondTip e ∈ D := by
      by_contra htt
      exact hc (iff_of_false hb htt)
    have hx : e.1 ∈ T := by
      by_contra hn
      exact hb (side_adjacent ht hn hadj.symm)
    simpa [sidePoint,D,hb] using
      (show bondTip e ∈ thickSide T C r from ⟨ht,e.1,hx,nn_in_cube hadj hr⟩)

theorem walk_to_crossing {T : Set (LatticePoint d)}
    {C : ((latticeGraph d).induce Tᶜ).ConnectedComponent} {r : ℕ} {x a : LatticePoint d}
    (w : (latticeGraph d).Walk x a) (ha : a ∈ T)
    (hw : ∀ v ∈ w.support, v ∈ cube a r) (hx : x ∈ componentSide _ T C) :
    ∃ e : LatticeBond d, ∃ _hc : ¬(e.1 ∈ componentSide _ T C ↔ bondTip e ∈ componentSide _ T C),
      ∃ hv : sidePoint (componentSide _ T C) e ∈ thickSide T C r,
      ((starGraph d).induce (thickSide T C r)).Reachable ⟨x,hx,a,ha,hw x w.start_mem_support⟩ ⟨_,hv⟩ := by
  classical
  let D := componentSide (latticeGraph d) T C
  induction w with
  | nil => exact (side_outside hx ha).elim
  | @cons x y a h w ih =>
    have hw' (v) (hv : v ∈ w.support) : v ∈ cube a r := hw v (List.mem_cons_of_mem _ hv)
    have hxt : x ∈ thickSide T C r := ⟨hx,a,ha,hw x (by simp)⟩
    by_cases hy : y ∈ D
    · obtain ⟨e,hc,hv,hpath⟩ := ih ha hw' hy
      have hyt : y ∈ thickSide T C r := ⟨hy,a,ha,hw' y w.start_mem_support⟩
      have hs : ((starGraph d).induce (thickSide T C r)).Adj ⟨x,hxt⟩ ⟨y,hyt⟩ := (nearestToStar d).map_adj h
      exact ⟨e,hc,hv,hs.reachable.trans hpath⟩
    · obtain ⟨i,hxy|hxy⟩ := h
      · subst y
        let e : LatticeBond d := (x,i)
        have hh : sidePoint D e=x := if_pos hx
        refine ⟨e,fun h => hy (h.mp hx),hh ▸ hxt,?_⟩
        exact (show (⟨x,hxt⟩ : thickSide T C r)=⟨sidePoint D e,hh ▸ hxt⟩ from Subtype.ext hh.symm) ▸ .rfl
      · subst x
        let e : LatticeBond d := (y,i)
        have hh : sidePoint D e=bondTip e := if_neg hy
        refine ⟨e,fun h => hy (h.mpr hx),hh ▸ hxt,?_⟩
        exact (show (⟨bondTip e,hxt⟩ : thickSide T C r)=⟨sidePoint D e,hh ▸ hxt⟩ from Subtype.ext hh.symm) ▸ .rfl

/-- Each side of the radius-`r` shell is star-preconnected, including any
unbounded side and each individual bounded hole. -/
theorem thick_side_preconnected (T : Set (LatticePoint d)) (hT : ((latticeGraph d).induce T).Connected)
    (C : ((latticeGraph d).induce Tᶜ).ConnectedComponent) (r : ℕ) (hr : 1≤r) :
    ((starGraph d).induce (thickSide T C r)).Preconnected := by
  classical
  let D := componentSide (latticeGraph d) T C
  let s (x : LatticePoint d) : Bool := decide (x∈D)
  have hside (b : Bool) : ((latticeGraph d).induce {x | s x=b}).Preconnected := by
    cases b
    · have hh : {x | s x=false}=Dᶜ := by ext; simp [s]
      rw [hh]
      exact compl_side_preconnected (lattice_preconnected d) hT C
    · have hh : {x | s x=true}=D := by ext; simp [s]
      rw [hh]
      exact side_preconnected C
  let H := (starGraph d).induce (thickSide T C r)
  let lab (e : LatticeBond d) : Option H.ConnectedComponent :=
    if h : sidePoint D e ∈ thickSide T C r then some (H.connectedComponentMk ⟨_,h⟩) else none
  have hcut (e : LatticeBond d) : s e.1≠s (bondTip e) ↔ ¬(e.1 ∈ D ↔ bondTip e ∈ D) := by simp [s]
  have hsquare (x : LatticePoint d) (i j : Fin d) (hij : i≠j)
      (e : LatticeBond d) (he : e∈squareBonds x i j) (f : LatticeBond d) (hf : f∈squareBonds x i j)
      (hce : s e.1≠s (bondTip e)) (hcf : s f.1≠s (bondTip f)) : lab e=lab f := by
    have hev : sidePoint D e ∈ thickSide T C r := edge_in_thick hr e ((hcut e).1 hce)
    have hfv : sidePoint D f ∈ thickSide T C r := edge_in_thick hr f ((hcut f).1 hcf)
    simp only [lab,dif_pos hev,dif_pos hfv,Option.some.injEq]
    by_cases hsame : sidePoint D e=sidePoint D f
    · exact congrArg H.connectedComponentMk (Subtype.ext hsame)
    · apply ConnectedComponent.connectedComponentMk_eq_of_adj
      change (starGraph d).Adj (sidePoint D e) (sidePoint D f)
      refine ⟨hsame,fun k => ?_⟩
      have h1 := square_coord x i j hij e he _ (sidePoint_end D e) k
      have h2 := square_coord x i j hij f hf _ (sidePoint_end D f) k
      omega
  intro x y
  have step (v : thickSide T C r) : ∃ e : LatticeBond d, s e.1≠s (bondTip e) ∧
      lab e=some (H.connectedComponentMk v) := by
    obtain ⟨hx,a,ha,hnear⟩ := v.property
    obtain ⟨w,hw⟩ := exists_walk_in_cube a v.val r hnear
    obtain ⟨e,hc,hv,hreach⟩ := walk_to_crossing w ha hw hx
    refine ⟨e,(hcut e).2 hc,?_⟩
    change sidePoint D e ∈ thickSide T C r at hv
    simp only [lab,dif_pos hv,Option.some.injEq]
    exact ConnectedComponent.sound hreach.symm
  obtain ⟨e,he,hle⟩ := step x
  obtain ⟨f,hf,hlf⟩ := step y
  apply ConnectedComponent.exact
  exact Option.some.inj (hle.symm.trans ((cut_label_constant s hside lab hsquare e f he hf).trans hlf))

end
end RFHeisenberg.Chaining
