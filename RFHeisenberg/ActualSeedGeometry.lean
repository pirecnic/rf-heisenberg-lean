import RFHeisenberg.CheapRing
import RFHeisenberg.FourWells
import RFHeisenberg.FaceWinding
import RFHeisenberg.GroundComparison
import RFHeisenberg.BlockPoincare
import RFHeisenberg.OptimizedEnergy
import RFHeisenberg.EnclosingTour
import Mathlib.Data.Int.Interval

/-! Radius-three seed costs, clipped lattice tubes, and the local energy comparison in (W.2)–(W.5). -/

namespace RFHeisenberg.Seed
noncomputable section
open scoped BigOperators
variable {d : ℕ}

abbrev Cell (d : ℕ) := Fin d → ℤ

/-- The closed coarse cube in the maximum-coordinate metric. -/
def cube (x : Cell d) (r : ℕ) : Finset (Cell d) :=
  Fintype.piFinset fun i => Finset.Icc (x i-r) (x i+r)

@[simp] theorem mem_cube (x y : Cell d) (r : ℕ) :
    y ∈ cube x r ↔ ∀ i, x i-r ≤ y i ∧ y i ≤ x i+r := by
  simp [cube]

theorem cube_symm (x y : Cell d) (r : ℕ) : y ∈ cube x r ↔ x ∈ cube y r := by
  simp only [mem_cube]
  constructor <;> intro h i <;> have := h i <;> omega

theorem card_cube (x : Cell d) (r : ℕ) : (cube x r).card = (2*r+1)^d := by
  unfold cube
  rw [Fintype.card_piFinset]
  have h (i : Fin d) : (Finset.Icc (x i-r) (x i+r)).card = 2*r+1 := by
    rw [Int.card_Icc]; omega
  simp [h]

/-- The manuscript's tube, clipped even when the path touches a physical face. -/
def tube (I P : Finset (Cell d)) (r : ℕ) : Finset (Cell d) :=
  I ∩ P.biUnion (fun x => cube x r)

theorem mem_tube {I P : Finset (Cell d)} {y : Cell d} {r : ℕ} :
    y ∈ tube I P r ↔ y ∈ I ∧ ∃ x ∈ P, y ∈ cube x r := by simp [tube]

theorem tube_mono (I P : Finset (Cell d)) {r t : ℕ} (hr : r ≤ t) :
    tube I P r ⊆ tube I P t := by
  intro y hy
  obtain ⟨hI,x,hP,h⟩ := mem_tube.mp hy
  refine mem_tube.mpr ⟨hI,x,hP,(mem_cube ..).mpr ?_⟩
  intro i
  have := (mem_cube ..).mp h i; omega

theorem tube_near {I P : Finset (Cell d)} {x y : Cell d} {r t : ℕ}
    (hx : x ∈ tube I P r) (hy : y ∈ I) (hxy : y ∈ cube x t) : y ∈ tube I P (r+t) := by
  obtain ⟨_,p,hp,h⟩ := mem_tube.mp hx
  refine mem_tube.mpr ⟨hy,p,hp,(mem_cube ..).mpr ?_⟩
  intro i
  have := (mem_cube ..).mp h i
  have := (mem_cube ..).mp hxy i
  push_cast; omega

theorem card_tube_le (I P : Finset (Cell d)) (r : ℕ) :
    (tube I P r).card ≤ P.card*(2*r+1)^d := by
  apply (Finset.card_le_card (Finset.inter_subset_right : tube I P r ⊆ _)).trans
  exact (Finset.card_biUnion_le).trans (by simp [card_cube])

/-- The cost outside the physical rectangle is zero, equivalently one intersects with `I`. -/
def seedCost (I : Finset (Cell d)) (D : Cell d → ℝ) (x : Cell d) : ℝ :=
  ∑ y ∈ I ∩ cube x 3, D y

def seedSet (I : Finset (Cell d)) (D : Cell d → ℝ) (t : ℝ) : Finset (Cell d) :=
  I.filter fun x => t ≤ seedCost I D x

theorem cost_self_le (I : Finset (Cell d)) (D : Cell d → ℝ)
    (hD : ∀ x ∈ I, 0 ≤ D x) {x : Cell d} (hx : x ∈ I) : D x ≤ seedCost I D x := by
  apply Finset.single_le_sum (f := D)
  · intro i hi; exact hD _ (Finset.mem_inter.mp hi).1
  · exact Finset.mem_inter.mpr ⟨hx,(mem_cube ..).mpr (fun _ => by omega)⟩

/-- The first inequality of (W.2), including the explicit radius-three overlap `7^d`. -/
theorem seed_lower_budget (I P S : Finset (Cell d)) (D : Cell d → ℝ) (t : ℝ)
    (hD : ∀ x ∈ I, 0 ≤ D x) (hS : S ⊆ seedSet I D t) (hP : S ⊆ P) :
    (7:ℝ)⁻¹^d * (t*S.card) ≤ ∑ y ∈ tube I P 3, D y := by
  classical
  let T := tube I P 3
  have hcost (x : Cell d) (hx : x ∈ S) :
      seedCost I D x = ∑ y ∈ T, if y ∈ cube x 3 then D y else 0 := by
    have hf : I ∩ cube x 3 = T.filter (fun y => y ∈ cube x 3) := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_inter,T,mem_tube]
      constructor
      · intro h; exact ⟨⟨h.1,x,hP hx,h.2⟩,h.2⟩
      · intro h; exact ⟨h.1.1,h.2⟩
    rw [seedCost,hf,Finset.sum_filter]
  have hcount (y : Cell d) : (S.filter (fun x => y ∈ cube x 3)).card ≤ 7^d := by
    calc
      _ ≤ (cube y 3).card := Finset.card_le_card fun x hx =>
        (cube_symm x y 3).mp (Finset.mem_filter.mp hx).2
      _ = _ := by rw [card_cube]
  have hb : t*S.card ≤ 7^d * ∑ y ∈ T, D y := by
    calc
      _ = ∑ _x ∈ S, t := by simp [mul_comm]
      _ ≤ ∑ x ∈ S, seedCost I D x := Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp (hS hx)).2)
      _ = ∑ x ∈ S, ∑ y ∈ T, if y ∈ cube x 3 then D y else 0 :=
        Finset.sum_congr rfl hcost
      _ = ∑ y ∈ T, ∑ x ∈ S, if y ∈ cube x 3 then D y else 0 := Finset.sum_comm
      _ ≤ ∑ y ∈ T, 7^d * D y := by
        apply Finset.sum_le_sum
        intro y hy
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount y) (hD y (mem_tube.mp hy).1)
      _ = _ := (Finset.mul_sum ..).symm
  rw [inv_pow,← div_eq_inv_mul]
  exact (div_le_iff₀ (by positivity)).mpr (by simpa [T,mul_comm] using hb)

/-- Every radius-three cost used by an interpolation collar adjoining `T_(j+8)`
belongs to the paid annulus. The collar may meet the physical boundary. -/
theorem collar_cost_support (I P S : Finset (Cell d)) (j : ℕ)
    (hcollar : ∀ x ∈ S, x ∈ tube I P (j+13) ∧ x ∉ tube I P (j+8)) :
    ∀ x ∈ S, I ∩ cube x 3 ⊆ tube I P (j+16) \ tube I P j := by
  intro x hx y hy
  obtain ⟨hyI,hyx⟩ := Finset.mem_inter.mp hy
  obtain ⟨h13,h8⟩ := hcollar x hx
  apply Finset.mem_sdiff.mpr
  refine ⟨tube_near (r:=j+13) (t:=3) h13 hyI hyx,?_⟩
  intro hj
  apply h8
  have hxj : x ∈ tube I P (j+3) := tube_near (r:=j) (t:=3) hj
    (mem_tube.mp h13).1 ((cube_symm x y 3).mp hyx)
  exact tube_mono I P (show j+3 ≤ j+8 by omega) hxj

/-- Summing the single-axis errors of interior collar cells consumes only (W.3)'s
outer budget. Each block cost is used at most `7^d` times. -/
theorem collar_cost_payment (I P S : Finset (Cell d)) (D : Cell d → ℝ)
    (hD : ∀ x ∈ I, 0 ≤ D x) (j : ℕ)
    (hcollar : ∀ x ∈ S, x ∈ tube I P (j+13) ∧ x ∉ tube I P (j+8)) :
    (∑ x ∈ S, seedCost I D x) ≤ 7^d *((∑ y ∈ tube I P (j+30), D y) - ∑ y ∈ tube I P j, D y) := by
  classical
  let T := tube I P (j+30) \ tube I P j
  have href (x) (hx : x ∈ S) : I ∩ cube x 3 = T.filter (fun y => y ∈ cube x 3) := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy16,hj⟩ := Finset.mem_sdiff.mp (collar_cost_support I P S j hcollar x hx hy)
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨tube_mono I P (by omega) hy16,hj⟩,
        (Finset.mem_inter.mp hy).2⟩
    · intro hy
      obtain ⟨hyT,hc⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_inter.mpr ⟨(mem_tube.mp (Finset.mem_sdiff.mp hyT).1).1,hc⟩
  have hp := Finset.sum_sdiff (f:=D) (tube_mono I P (show j ≤ j+30 by omega))
  have hbudget : (∑ y ∈ T, D y) = (∑ y ∈ tube I P (j+30), D y) - ∑ y ∈ tube I P j, D y := by
    apply eq_sub_of_add_eq; exact hp
  rw [← hbudget,Finset.mul_sum]
  calc
    _ = ∑ x ∈ S, ∑ y ∈ T, if y ∈ cube x 3 then D y else 0 := by
      apply Finset.sum_congr rfl
      intro x hx; rw [seedCost,href x hx,Finset.sum_filter]
    _ = ∑ y ∈ T, ∑ x ∈ S, if y ∈ cube x 3 then D y else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro y hy
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hD _ (mem_tube.mp (Finset.mem_sdiff.mp hy).1).1)
      have hc : (S.filter (fun x => y ∈ cube x 3)).card ≤ (cube y 3).card :=
        Finset.card_le_card fun x hx => (cube_symm x y 3).mp (Finset.mem_filter.mp hx).2
      rw [card_cube] at hc
      exact_mod_cast hc

/-- The second budget uses only the absence of additional seeds outside the first three layers. -/
theorem seed_upper_budget (I P : Finset (Cell d)) {k : ℕ} (hk : 3 ≤ k)
    (D : Cell d → ℝ) {t : ℝ} (ht : 0 ≤ t) (hD : ∀ x ∈ I, 0 ≤ D x)
    (hseed : ∀ x ∈ tube I P k, x ∈ seedSet I D t → x ∈ tube I P 3) :
    (∑ y ∈ tube I P k, D y) ≤ (∑ y ∈ tube I P 3, D y) + (P.card*(2*k+1)^d:ℕ)*t := by
  classical
  let T := tube I P k
  let U := tube I P 3
  have hU : U ⊆ T := tube_mono I P hk
  have hbudget : (∑ y ∈ T \ U, D y) ≤ (P.card*(2*k+1)^d:ℕ)*t := by
    calc
      _ ≤ ∑ _y ∈ T \ U, t := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨hT,hn⟩ := Finset.mem_sdiff.mp hy
        have hI := (mem_tube.mp hT).1
        apply (cost_self_le I D hD hI).trans
        by_contra! h
        exact hn (hseed y hT (Finset.mem_filter.mpr ⟨hI,h.le⟩))
      _ = ((T \ U).card:ℝ)*t := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        exact_mod_cast ((Finset.card_le_card Finset.sdiff_subset).trans (card_tube_le I P k))) ht
  have hsum := Finset.sum_sdiff hU (f:=D)
  change (∑ y ∈ T, D y) ≤ (∑ y ∈ U, D y) + _
  linarith

/-- Grid-path points are within `50k+52` of the selected seed cluster.
Any seed seen by the `k`-tube is therefore in the same `100k+100` cluster. -/
theorem tube_seed_isolation (I P S : Finset (Cell d)) (D : Cell d → ℝ) (t : ℝ) (k : ℕ)
    (hP : ∀ p ∈ P, ∃ s ∈ S, p ∈ cube s (50*k+52))
    (hclose : ∀ s ∈ S, ∀ z ∈ seedSet I D t, z ∈ cube s (100*k+100) → z ∈ S)
    {z : Cell d} (hz : z ∈ tube I P k) (hseed : z ∈ seedSet I D t) : z ∈ S := by
  obtain ⟨_,p,hp,hz'⟩ := mem_tube.mp hz
  obtain ⟨s,hs,hp'⟩ := hP p hp
  apply hclose s hs z hseed
  apply (mem_cube ..).mpr
  intro i
  have := (mem_cube ..).mp hz' i
  have := (mem_cube ..).mp hp' i
  push_cast at *
  omega

/-- The actual principal-angle differences over all physical bonds, with both sorts of pins. -/
def labelBond {N : ℕ} (a : Config d N) (e : PinnedEdgeSlot d N) : ℝ :=
  if e.2.2 then principalBond (a e.1) (pinnedValue a (nextSite e.1 e.2.1))
  else if (e.1 e.2.1).val = 0 then principalBond (a e.1) 0 else 0

/-- `D_B(a)` from (NF.8), using the specified owners of sites and bonds. -/
def labelCost {N : ℕ} (a : Config d N) (w : ℕ) (siteOwner : Site d N → Cell d)
    (edgeOwner : PinnedEdgeSlot d N → Cell d) (B : Cell d) : ℝ :=
  (∑ e : PinnedEdgeSlot d N, if edgeOwner e = B then (labelBond a e)^2 else 0) +
    (w:ℝ)⁻¹^2 * ∑ x : Site d N, if siteOwner x = B then (Metric.infDist (a x) fourWells)^2 else 0

theorem labelCost_nonneg {N : ℕ} (a : Config d N) (w : ℕ) (so eo) (B : Cell d) :
    0 ≤ labelCost a w so eo B := by
  unfold labelCost
  apply add_nonneg
  · exact Finset.sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl
  · exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ =>
      ite_nonneg (sq_nonneg _) le_rfl)

/-- (W.2) for physical labels, for the thickening of a path through an isolated seed cluster. -/
theorem label_tube_budgets {N : ℕ} (a : Config d N) (w : ℕ) (so eo)
    (I P S : Finset (Cell d)) (t : ℝ) (ht : 0 ≤ t) (k : ℕ) (hk : 3 ≤ k)
    (hS : S ⊆ seedSet I (labelCost a w so eo) t) (hSP : S ⊆ P)
    (hP : ∀ p ∈ P, ∃ s ∈ S, p ∈ cube s (50*k+52))
    (hclose : ∀ s ∈ S, ∀ z ∈ seedSet I (labelCost a w so eo) t,
      z ∈ cube s (100*k+100) → z ∈ S) :
    let E := fun j => ∑ y ∈ tube I P j, labelCost a w so eo y
    (7:ℝ)⁻¹^d*(t*S.card) ≤ E 3 ∧ E k ≤ E 3 + (P.card*(2*k+1)^d:ℕ)*t := by
  have hD := fun x (_ : x ∈ I) => labelCost_nonneg a w so eo x
  refine ⟨seed_lower_budget I P S _ t hD hS hSP,seed_upper_budget I P hk _ ht hD ?_⟩
  intro x hx hs
  have hxs := tube_seed_isolation I P S _ t k hP hclose hx hs
  refine mem_tube.mpr ⟨(mem_tube.mp hx).1,x,hSP hxs,(mem_cube ..).mpr ?_⟩
  intro i; omega

/-- The pigeonhole shell (W.3) for actual circle labels and an isolated seed cluster.
The size hypothesis is the spanning-path length, before taking any thickening. -/
theorem eventual_label_cheap_ring (d L : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ w : ℕ in Filter.atTop, ∀ {N : ℕ} (a : Config d N) (so eo)
      (I P S : Finset (Cell d)) (t : ℝ), 0 < t → S.Nonempty →
      let k := Chaining.shellLayers w
      3 ≤ k → P.card ≤ L*(k+1)*S.card →
      S ⊆ seedSet I (labelCost a w so eo) t → S ⊆ P →
      (∀ p ∈ P, ∃ s ∈ S, p ∈ cube s (50*k+52)) →
      (∀ s ∈ S, ∀ z ∈ seedSet I (labelCost a w so eo) t, z ∈ cube s (100*k+100) → z ∈ S) →
      let E := fun j => ∑ y ∈ tube I P j, labelCost a w so eo y
      ∃ i : ℕ, 3+30*i+30 ≤ k ∧ E (3+30*i+30)-E (3+30*i) ≤ σ/(1+Real.log w)*E (3+30*i) := by
  have hc := (Chaining.eventual_cheap_ring d (C:=(L:ℝ)*2^d) hσ (by positivity))
  filter_upwards [Filter.Tendsto.eventually (tendsto_natCast_atTop_atTop (R:=ℝ)) hc] with w hw
  intro N a so eo I P S t ht hne k hk hcard hS hSP hP hcl E
  have h := label_tube_budgets a w so eo I P S t ht.le k hk hS hSP hP hcl
  have hmono : Monotone E := by
    intro i j hij
    exact Finset.sum_le_sum_of_subset_of_nonneg (tube_mono I P hij)
      (fun z _ _ => labelCost_nonneg a w so eo z)
  apply hw E (t*S.card) (mul_pos ht (Nat.cast_pos.mpr hne.card_pos)) hmono h.1
  apply h.2.trans
  apply add_le_add_left
  have hn : P.card*(2*k+1)^d ≤ (L*2^d)*(k+1)^(d+1)*S.card := by
    calc
      _ ≤ (L*(k+1)*S.card)*(2*(k+1))^d :=
        Nat.mul_le_mul hcard (Nat.pow_le_pow_left (by omega) d)
      _ = _ := by rw [mul_pow,pow_succ (k+1)]; ring
  have hr := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr hn) ht.le
  push_cast at hr
  convert hr using 1 <;> push_cast <;> ring

/-- A single geometrically chosen quarter-turn axis pays for the entire rectangular block.
The bound holds for arbitrary circle labels, including large deviations and winding. -/
theorem exists_block_axis {width : Fin d → ℕ} [Nonempty (Block.Rect width)]
    (a : Block.Rect width → Real.Angle) (L : ℕ) (hL : ∀ i, width i ≤ L) :
    ∃ p ∈ fourWells, (∑ x, dist (a x) p ^ 2) ≤
      8*(d:ℝ)*(L:ℝ)^2*(∑ j, ∑ x, Block.edgeSq a j x) +
        2*∑ x, Metric.infDist (a x) fourWells ^ 2 := by
  classical
  let energy (q : Real.Angle) := ∑ x, dist (a x) q ^ 2
  obtain ⟨y,_,hy⟩ := Finset.exists_min_image Finset.univ (fun x => energy (a x)) Finset.univ_nonempty
  let q := a y
  have hq := Block.representative_poincare a q (fun z => hy z (Finset.mem_univ z)) L hL
  have hc : IsCompact fourWells := (Set.finite_range _).isCompact
  have hn : fourWells.Nonempty := ⟨_,⟨(0 : Fin 4),rfl⟩⟩
  obtain ⟨p,hp,he⟩ := hc.exists_infDist_eq_dist hn q
  refine ⟨p,hp,?_⟩
  have hsite (x) : dist (a x) p ^ 2 ≤ 8*dist (a x) q ^ 2+2*Metric.infDist (a x) fourWells ^ 2 := by
    have hz : Metric.infDist q fourWells ≤ Metric.infDist (a x) fourWells + dist q (a x) :=
      Metric.infDist_le_infDist_add_dist
    rw [he,dist_comm q (a x)] at hz
    have hb : dist (a x) p ≤ 2*dist (a x) q + Metric.infDist (a x) fourWells := by
      linarith only [hz,dist_triangle (a x) q p]
    have hsq := pow_le_pow_left₀ dist_nonneg hb 2
    nlinarith only [hsq,sq_nonneg (2*dist (a x) q-Metric.infDist (a x) fourWells)]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => hsite x)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  linarith only [h,hq]

/-- Distinct allowed quarter turns have a fixed positive separation, independent of box size. -/
theorem fourWells_separated : ∃ δ : ℝ, 0 < δ ∧
    ∀ p ∈ fourWells, ∀ q ∈ fourWells, p ≠ q → δ ≤ dist p q := by
  classical
  let f (i : Fin 4) : Real.Angle := ((i.val:ℝ)*(Real.pi/2) : ℝ)
  let D (z : Fin 4 × Fin 4) := if f z.1 = f z.2 then (1:ℝ) else dist (f z.1) (f z.2)
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ D Finset.univ_nonempty
  refine ⟨D z,?_,?_⟩
  · dsimp [D]; split
    · norm_num
    · exact dist_pos.mpr ‹_›
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    have hh : f i ≠ f j := h
    change D z ≤ dist (f i) (f j)
    simpa only [D,if_neg hh] using hz (i,j) (Finset.mem_univ _)

/-- Two classifications that are each accurate on the same nonempty subblock agree.
One can restrict the classification of the enclosing rectangle to either of two
touching blocks, including when their contact is only along a corner. -/
theorem axis_agreement_on_subblock {ι : Type*} (X : Finset ι) (a : ι → Real.Angle)
    {δ : ℝ} (hδ : 0 < δ) (sep : ∀ p ∈ fourWells, ∀ q ∈ fourWells, p ≠ q → δ ≤ dist p q)
    {p q : Real.Angle} (hp : p ∈ fourWells) (hq : q ∈ fourWells)
    (henergy : 2*((∑ x ∈ X, dist (a x) p ^ 2)+(∑ x ∈ X, dist (a x) q ^ 2)) <
      X.card*δ^2) : p = q := by
  by_contra hn
  have hsep := pow_le_pow_left₀ hδ.le (sep p hp q hq hn) 2
  have hsite (x : ι) : δ^2 ≤ 2*(dist (a x) p)^2+2*(dist (a x) q)^2 := by
    have h := dist_triangle p (a x) q
    rw [dist_comm p (a x)] at h
    have h₂ := pow_le_pow_left₀ dist_nonneg h 2
    nlinarith only [hsep,h₂,sq_nonneg (dist (a x) p-dist (a x) q)]
  have h := Finset.sum_le_sum (s:=X) (fun x _ => hsite x)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  linarith

/-- A physical boundary block outside the surgery support is in an infinite complementary
component. The witness is the coordinate ray through its actual lower or upper face. -/
theorem boundary_block_in_infinite_component (A : Finset (Cell d)) (b : Cell d) (hb : b ∉ A)
    (i : Fin d) (hf : (∀ z ∈ A, z i ≤ b i) ∨ (∀ z ∈ A, b i ≤ z i)) :
    ((((Chaining.latticeGraph d).induce (A : Set (Cell d))ᶜ).connectedComponentMk
      ⟨b,hb⟩).supp).Infinite := by
  classical
  obtain ⟨sgn,hs⟩ : ∃ sgn : Bool, ∀ z ∈ A,
      if sgn then z i ≤ b i else b i ≤ z i := by
    rcases hf with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  let point (n : ℕ) : Cell d := b+Chaining.axisRay i sgn n
  have h0 : point 0 = b := by funext j; simp [point,Chaining.axisRay]
  have hmiss (n : ℕ) : point n ∉ A := by
    cases n with
    | zero => simpa only [h0] using hb
    | succ n =>
      intro h
      have he := hs (point (n+1)) h
      cases sgn <;> simp [point,Chaining.axisRay] at he <;> omega
  let v (n : ℕ) : ↥((A : Set (Cell d))ᶜ) := ⟨point n,hmiss n⟩
  let outside := (Chaining.latticeGraph d).induce (A : Set (Cell d))ᶜ
  let base : ↥((A : Set (Cell d))ᶜ) := ⟨b,hb⟩
  have hinj : Function.Injective v := by
    intro n m h
    have he := congrArg (fun z : ↥((A : Set (Cell d))ᶜ) => z.val i) h
    cases sgn <;> simpa [v,point,Chaining.axisRay] using he
  have hreach (n : ℕ) : outside.Reachable base (v n) := by
    induction n with
    | zero =>
      have e : v 0 = base := Subtype.ext h0
      rw [e]
    | succ n ih =>
      apply ih.trans (SimpleGraph.Adj.reachable ?_)
      change (Chaining.latticeGraph d).Adj (point n) (point (n+1))
      obtain ⟨j,h|h⟩ := Chaining.ray_adj i sgn n
      · refine ⟨j,Or.inl ?_⟩
        dsimp [point]; rw [h]; simp only [Block.bondTip,add_assoc]
      · refine ⟨j,Or.inr ?_⟩
        dsimp [point]; rw [h]; simp only [Block.bondTip,add_assoc]
  intro hfin
  apply Set.infinite_range_of_injective hinj
  apply hfin.subset
  rintro _ ⟨n,rfl⟩
  exact SimpleGraph.ConnectedComponent.sound (hreach n).symm

/-- Local comparison after a componentwise rotation. Each exterior term cancels separately;
the four errors are the two constants and the two local energies in (NF.8). -/
theorem surgery_ledger (I A : Finset (Cell d)) (hA : A ⊆ I)
    (Corig Ctrial Cmean Horig Htrial Dorig Dtrial Z : Cell d → ℝ) (c C W : ℝ)
    (hfar : ∀ x ∈ I \ A, Corig x + Horig x = Ctrial x + Htrial x)
    (ho : ∀ x ∈ A, |Corig x-Cmean x| ≤ W*Z x)
    (ht : ∀ x ∈ A, |Ctrial x-Cmean x| ≤ W*Z x)
    (hlo : ∀ x ∈ A, c*Dorig x-W*Z x ≤ Horig x)
    (hhi : ∀ x ∈ A, Htrial x ≤ C*Dtrial x+W*Z x) :
    c*(∑ x ∈ A, Dorig x) - C*(∑ x ∈ A, Dtrial x) - 4*W*(∑ x ∈ A, Z x) ≤
      (∑ x ∈ I, (Corig x+Horig x)) - ∑ x ∈ I, (Ctrial x+Htrial x) := by
  have hnear (x) (hx : x ∈ A) : c*Dorig x-C*Dtrial x-4*W*Z x ≤
      Corig x+Horig x-(Ctrial x+Htrial x) := by
    have h1 := (abs_le.mp (ho x hx)).1
    have h2 := (abs_le.mp (ht x hx)).2
    linarith only [h1,h2,hlo x hx,hhi x hx]
  have hz : ∑ x ∈ I \ A, (Corig x+Horig x-(Ctrial x+Htrial x)) = 0 :=
    Finset.sum_eq_zero fun x hx => sub_eq_zero.mpr (hfar x hx)
  have h := Finset.sum_sdiff (f:=fun x => Corig x+Horig x-(Ctrial x+Htrial x)) hA
  rw [hz,zero_add] at h
  rw [← Finset.sum_sub_distrib,← h,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum hnear

private theorem ground_energy_eq_min {N : ℕ} {J : ℝ} {g : Field d N} {U : Config d N}
    (hg : IsGroundState J g U) : minimumEnergy Set.univ J g = hamiltonian J g U := by
  have h : IsLeast (hamiltonian J g '' Set.univ) (hamiltonian J g U) :=
    ⟨⟨U,Set.mem_univ _,rfl⟩,by rintro _ ⟨z,_,rfl⟩; exact hg z⟩
  exact h.csInf_eq

/-- Convert the two deterministic local profiles into (W.5) for the physical ground energies.
The original ground state and the competitor are evaluated in their own fields. -/
theorem surgery_ground_gain {N : ℕ} {J : ℝ} (hJ : 0 < J) (g g' : Field d N)
    (U Y : Config d N) (hg : IsGroundState J g U)
    {E D M Z c C W : ℝ} (hc : 0 ≤ c)
    (hold : M ≤ E) (htrial : C*D ≤ (c/2)*E)
    (hledger : c*E-C*D-4*W*Z ≤ (hamiltonian J g U-hamiltonian J g' Y)/J) :
    J*((c/2)*M-4*W*Z) ≤ minimumEnergy Set.univ J g-minimumEnergy Set.univ J g' := by
  obtain ⟨U',hg'⟩ := exists_groundState J g'
  rw [ground_energy_eq_min hg,ground_energy_eq_min hg']
  have hY := hg' Y
  have h := (le_div_iff₀ hJ).mp hledger
  have hhalf := mul_le_mul_of_nonneg_left hold (by linarith : 0 ≤ c/2)
  calc
    _ ≤ J*(c*E-C*D-4*W*Z) :=
      mul_le_mul_of_nonneg_left (by linarith only [htrial,hhalf]) hJ.le
    _ ≤ _ := by linarith only [h,hY]

/-- The logarithmic loss of the circle interpolation in (W.4) is exactly absorbed
by the cheap shell of (W.3) before comparing the two actual minima. -/
theorem surgery_gain_of_cheap_ring {N : ℕ} {J : ℝ} (hJ : 0 < J) (g g' : Field d N)
    (U Y : Config d N) (hg : IsGroundState J g U)
    {E shell D M Z c C K W σ L : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hL : 0 < L) (hE : 0 ≤ E) (hseed : M ≤ E) (hσ : C*K*σ ≤ c/2)
    (hcheap : shell ≤ σ/L*E) (hprofile : D ≤ K*L*shell)
    (hledger : c*E-C*D-4*W*Z ≤ (hamiltonian J g U-hamiltonian J g' Y)/J) :
    J*((c/2)*M-4*W*Z) ≤ minimumEnergy Set.univ J g-minimumEnergy Set.univ J g' := by
  apply surgery_ground_gain hJ g g' U Y hg hc hseed _ hledger
  calc
    C*D ≤ C*(K*L*shell) := mul_le_mul_of_nonneg_left hprofile hC
    _ ≤ C*(K*L*(σ/L*E)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hcheap (mul_nonneg hK hL.le)) hC
    _ = (C*K*σ)*E := by field_simp
    _ ≤ (c/2)*E := mul_le_mul_of_nonneg_right hσ hE

end
end RFHeisenberg.Seed
