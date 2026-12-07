import RFHeisenberg.PinnedGreen
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-! # Unit current in the positive three-dimensional octant

On layer `l` the flow is uniform over the triples summing to `l`. From a
triple `a` its current splits in the ratios `a i + 1`, one for each of the
three axes. The squared energy of the entire flow is at most two.
-/

namespace RFHeisenberg.OctantFlow

open Finset
noncomputable section

abbrev Triple := Fin 3 → ℕ
abbrev layer (l : ℕ) := Finset.Nat.antidiagonalTuple 3 l

def up (a : Triple) (i : Fin 3) : Triple := a + Pi.single i 1

def mass (l : ℕ) : ℝ := 2 / (((l : ℝ)+1) * (l+2))

def rate (l : ℕ) : ℝ := mass l / ((l : ℝ)+3)

def flux (l : ℕ) (a : Triple) (i : Fin 3) : ℝ := rate l * ((a i : ℝ)+1)

theorem flux_nonneg (l : ℕ) (a : Triple) (i : Fin 3) : 0 ≤ flux l a i := by
  unfold flux rate mass
  positivity

theorem up_mem {l : ℕ} {a : Triple} (ha : a ∈ layer l) (i : Fin 3) : up a i ∈ layer (l+1) := by
  rw [Finset.Nat.mem_antidiagonalTuple] at ha ⊢
  simp [up, Finset.sum_add_distrib, ha]

theorem flux_out {l : ℕ} {a : Triple} (ha : a ∈ layer l) : ∑ i, flux l a i = mass l := by
  have hs : ∑ i, (a i : ℝ) = l := by exact_mod_cast Finset.Nat.mem_antidiagonalTuple.mp ha
  simp only [flux, ← Finset.mul_sum, Finset.sum_add_distrib, hs, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one, rate]
  field_simp

private theorem up_image (l : ℕ) (i : Fin 3) :
    (layer l).image (fun a => up a i) = (layer (l+1)).filter (fun b => 0 < b i) := by
  classical
  ext b
  constructor
  · rintro hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact mem_filter.mpr ⟨up_mem ha i, by simp [up]⟩
  · intro hb
    obtain ⟨hb,hpos⟩ := mem_filter.mp hb
    let a := Function.update b i (b i - 1)
    have hup : up a i = b := by
      funext j
      by_cases hj : j = i
      · subst j; simp [up,a]; omega
      · simp [up,a,Pi.single_eq_of_ne hj, Function.update_of_ne hj]
    refine mem_image.mpr ⟨a, ?_, hup⟩
    have hsum := Finset.Nat.mem_antidiagonalTuple.mp hb
    rw [← hup] at hsum
    simp [up,Finset.sum_add_distrib] at hsum
    exact Finset.Nat.mem_antidiagonalTuple.mpr hsum

private theorem flux_in_axis (l : ℕ) (i : Fin 3) (u : Triple → ℝ) :
    ∑ a ∈ layer l, flux l a i * u (up a i) = ∑ b ∈ layer (l+1), rate l * b i * u b := by
  classical
  let g (b : Triple) := rate l * (b i : ℝ) * u b
  calc
    _ = ∑ b ∈ (layer l).image (fun a => up a i), g b := by
      have hinj : Function.Injective (fun a : Triple => up a i) := fun _ _ h => add_right_cancel h
      rw [Finset.sum_image hinj.injOn]
      simp [g,up,flux]
    _ = _ := by
      rw [up_image]
      apply Finset.sum_subset (Finset.filter_subset ..)
      intro b hb hnot
      have hzero : b i = 0 := by simpa [hb] using hnot
      simp [g,hzero]

/-- Conservation between adjacent layers, tested on arbitrary values of the
destination triple. -/
theorem flux_in (l : ℕ) (u : Triple → ℝ) :
    ∑ a ∈ layer l, ∑ i, flux l a i * u (up a i) = ∑ b ∈ layer (l+1), mass (l+1) * u b := by
  rw [Finset.sum_comm]
  simp_rw [flux_in_axis]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  have hs : ∑ i, (b i : ℝ) = (l:ℝ)+1 := by exact_mod_cast Finset.Nat.mem_antidiagonalTuple.mp hb
  rw [← Finset.sum_mul, ← Finset.mul_sum, hs]
  unfold rate mass
  push_cast
  field_simp
  ring

/-- The shell carries unit current. In particular its cardinality is
`(l+1)*(l+2)/2`. -/
theorem layer_mass (l : ℕ) : ∑ _a ∈ layer l, mass l = 1 := by
  induction l with
  | zero => simp [Finset.Nat.antidiagonalTuple_zero_right,mass]
  | succ l ih =>
    have h := flux_in l (fun _ => 1)
    simp only [mul_one] at h
    rw [← h, ← ih]
    exact Finset.sum_congr rfl (fun _ ha => flux_out ha)

/-- Twice the number of nonnegative triples on shell `l` is `(l+1)(l+2)`. -/
theorem twice_layer_card (l : ℕ) : 2 * (layer l).card = (l+1)*(l+2) := by
  have h := layer_mass l
  simp only [sum_const, nsmul_eq_mul, mass] at h
  have hden : ((l : ℝ)+1)*((l:ℝ)+2) ≠ 0 := by positivity
  field_simp [hden] at h
  exact_mod_cast (show 2*((layer l).card : ℝ) = ((l:ℝ)+1)*(l+2) by linarith)

theorem layer_energy (l : ℕ) : ∑ a ∈ layer l, ∑ i, (flux l a i)^2 ≤ mass l := by
  calc
    _ ≤ ∑ a ∈ layer l, ∑ i, flux l a i * mass l := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro i _
      rw [pow_two]
      apply mul_le_mul_of_nonneg_left _ (flux_nonneg ..)
      rw [← flux_out ha]
      exact Finset.single_le_sum (fun j _ => flux_nonneg l a j) (Finset.mem_univ i)
    _ = _ := by
      simp_rw [← Finset.sum_mul]
      rw [show (∑ a ∈ layer l, ∑ i, flux l a i) = ∑ _a ∈ layer l, mass l from
        Finset.sum_congr rfl (fun _ ha => flux_out ha), layer_mass, one_mul]

theorem finite_energy (L : ℕ) :
    ∑ l ∈ range L, ∑ a ∈ layer l, ∑ i, (flux l a i)^2 ≤ 2 := by
  have h (n : ℕ) : ∑ l ∈ range n, mass l = 2 - 2/((n:ℝ)+1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, ih, mass]
      push_cast
      field_simp
      ring
  exact (Finset.sum_le_sum (fun l _ => layer_energy l)).trans (by rw [h]; apply sub_le_self; positivity)

/-- Summing edge differences telescopes to the source minus the average
potential on the last layer. -/
theorem finite_divergence (L : ℕ) (u : Triple → ℝ) :
    ∑ l ∈ range L, ∑ a ∈ layer l, ∑ i, flux l a i * (u a - u (up a i)) =
      u 0 - ∑ a ∈ layer L, mass L * u a := by
  induction L with
  | zero => simp [Finset.Nat.antidiagonalTuple_zero_right, mass]
  | succ L ih =>
    rw [sum_range_succ,ih]
    simp only [mul_sub, Finset.sum_sub_distrib, flux_in, ← Finset.sum_mul]
    have hout : (∑ a ∈ layer L, (∑ i, flux L a i) * u a) = ∑ a ∈ layer L, mass L * u a :=
      Finset.sum_congr rfl fun a ha => by rw [flux_out ha]
    rw [hout]
    ring

/-! ## Extension by zero beyond the physical box -/

variable {d N : ℕ}

private def axis (hd : 3 ≤ d) (i : Fin 3) : Fin d := i.castLE hd

private def coord (src : Site d N) (a : Triple) (j : Fin d) : ℕ :=
  (src j).val + if h : j.val < 3 then a ⟨j.val,h⟩ else 0

private def fits (src : Site d N) (a : Triple) := ∀ j, coord src a j < N

private instance (src : Site d N) (a : Triple) : Decidable (fits src a) := by
  unfold fits
  infer_instance

private def point (src : Site d N) (a : Triple) (h : fits src a) : Site d N :=
  fun j => ⟨coord src a j,h j⟩

private def physicalPoint (src : Site d N) (a : Triple) : Option (Site d N) := by
  classical
  exact if h : fits src a then some (point src a h) else none

private theorem coord_axis (hd : 3 ≤ d) (src : Site d N) (a : Triple) (i : Fin 3) :
    coord src a (axis hd i) = (src (axis hd i)).val + a i := by
  simp [coord,axis,i.isLt]

private theorem coord_up (hd : 3 ≤ d) (src : Site d N) (a : Triple) (i : Fin 3) (j : Fin d) :
    coord src (up a i) j = coord src a j + if j = axis hd i then 1 else 0 := by
  by_cases h : j = axis hd i
  · subst j
    simp [coord_axis, up, add_assoc]
  · by_cases hj : j.val < 3
    · have hne : (⟨j.val,hj⟩ : Fin 3) ≠ i := fun hji => h (Fin.ext (congrArg (fun z : Fin 3 => z.val) hji))
      simp [coord, up, hj, h, Pi.single_eq_of_ne hne]
    · simp [coord, hj, h]

private theorem point_injective (hd : 3 ≤ d) (src : Site d N) {a b : Triple}
    {ha : fits src a} {hb : fits src b} (h : point src a ha = point src b hb) : a = b := by
  funext i
  have eq := congrArg (fun z : Site d N => (z (axis hd i)).val) h
  simpa [point, coord_axis] using eq

private theorem physicalPoint_zero (src : Site d N) : physicalPoint src 0 = some src := by
  classical
  have h : fits src 0 := by intro j; simp [coord]
  simp only [physicalPoint, dif_pos h, Option.some.injEq]
  funext j
  apply Fin.ext
  simp [point,coord]

private theorem physicalPoint_next (hd : 3 ≤ d) (src : Site d N) (a : Triple) (i : Fin 3) :
    physicalPoint src (up a i) = (physicalPoint src a).bind (fun x => nextSite x (axis hd i)) := by
  classical
  have hstep := coord_up hd src a i
  by_cases ha : fits src a
  · by_cases hb : fits src (up a i)
    · have hi : (point src a ha (axis hd i)).val + 1 < N := by
        simpa [point, hstep] using hb (axis hd i)
      simp only [physicalPoint, dif_pos ha, dif_pos hb, Option.bind_some, nextSite, dif_pos hi,
        Option.some.injEq]
      funext j
      apply Fin.ext
      by_cases hj : j = axis hd i
      · subst j; simp [point, hstep]
      · simp [point, hstep, hj]
    · have hi : ¬ (point src a ha (axis hd i)).val + 1 < N := by
        intro hi
        apply hb
        intro j
        rw [hstep]
        by_cases hj : j = axis hd i
        · subst j; simpa [point] using hi
        · simpa [hj] using ha j
      simp [physicalPoint, ha, hb, nextSite, hi]
  · have hb : ¬fits src (up a i) := by
      intro hb
      apply ha
      intro j
      have h := hb j
      rw [hstep] at h
      omega
    simp [physicalPoint,ha,hb]

private theorem terminal_outside (hd : 3 ≤ d) (src : Site d N) {a : Triple}
    (ha : a ∈ layer (3*N)) : physicalPoint src a = none := by
  classical
  have hf : ¬fits src a := by
    intro h
    have hlt (i : Fin 3) : a i < N := by
      have hi := h (axis hd i)
      rw [coord_axis] at hi
      omega
    have he := Finset.Nat.mem_antidiagonalTuple.mp ha
    rw [Fin.sum_univ_three] at he
    have := hlt 0
    have := hlt 1
    have := hlt 2
    omega
  simp [physicalPoint,hf]

private def traceValue (src : Site d N) (f : Site d N → ℝ) (a : Triple) : ℝ :=
  (physicalPoint src a).elim 0 f

private theorem trace_difference (hd : 3 ≤ d) (src : Site d N) (f : Site d N → ℝ)
    (a : Triple) (i : Fin 3) : traceValue src f a - traceValue src f (up a i) =
      (physicalPoint src a).elim 0 (fun x => pinnedGradient f (x,axis hd i,true)) := by
  rw [traceValue, traceValue, physicalPoint_next hd]
  cases physicalPoint src a <;> simp [pinnedGradient]

private abbrev Arc := (_ : ℕ) × (Triple × Fin 3)

private def arcs (L : ℕ) : Finset Arc := (range L).sigma (fun l => (layer l) ×ˢ univ)

private theorem sum_arcs (L : ℕ) (g : Arc → ℝ) :
    ∑ z ∈ arcs L, g z = ∑ l ∈ range L, ∑ a ∈ layer l, ∑ i, g ⟨l,a,i⟩ := by
  simp [arcs, sum_sigma, sum_product]

private def edgeIndex (hd : 3 ≤ d) (src : Site d N) (z : Arc) : PinnedEdgeSlot d N := by
  classical
  exact if h : fits src z.2.1 then (point src z.2.1 h, axis hd z.2.2, true) else (src,axis hd z.2.2,true)

private theorem edgeIndex_injOn (hd : 3 ≤ d) (src : Site d N) (L : ℕ) :
    Set.InjOn (edgeIndex hd src) (↑((arcs L).filter (fun z : Arc => fits src z.2.1)) : Set Arc) := by
  classical
  rintro ⟨l,a,i⟩ hl ⟨m,b,j⟩ hm he
  have hla := (Finset.mem_filter.mp hl).2
  have hmb := (Finset.mem_filter.mp hm).2
  have ha : a ∈ layer l := (Finset.mem_product.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hl).1).2).1
  have hb : b ∈ layer m := (Finset.mem_product.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hm).1).2).1
  change fits src a at hla
  change fits src b at hmb
  simp only [edgeIndex, dif_pos hla, dif_pos hmb, Prod.mk.injEq, and_true] at he
  have hab := point_injective hd src he.1
  have hij : i = j := Fin.ext (congrArg (fun z : Fin d => z.val) he.2)
  have hlm := (Finset.Nat.mem_antidiagonalTuple.mp ha).symm.trans
    ((congrArg (fun a : Triple => ∑ i, a i) hab).trans (Finset.Nat.mem_antidiagonalTuple.mp hb))
  subst_vars
  rfl

private def diff (src : Site d N) (f : Site d N → ℝ) (z : Arc) :=
  traceValue src f z.2.1 - traceValue src f (up z.2.1 z.2.2)

private theorem cutoff_energy (hd : 3 ≤ d) (src : Site d N) (f : Site d N → ℝ) (L : ℕ) :
    ∑ z ∈ arcs L, (diff src f z)^2 ≤ ∑ e, (pinnedGradient f e)^2 := by
  classical
  let live := (arcs L).filter (fun z => fits src z.2.1)
  let W := fun e : PinnedEdgeSlot d N => (pinnedGradient f e)^2
  calc
    _ = ∑ z ∈ live, W (edgeIndex hd src z) := by
      dsimp only [live]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : fits src z.2.1 <;>
        simp [diff,trace_difference hd,physicalPoint,edgeIndex,h,W]
    _ = ∑ e ∈ live.image (edgeIndex hd src), W e := (Finset.sum_image (edgeIndex_injOn hd src L)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => sq_nonneg _)

/-- A point evaluation is bounded by the physical Dirichlet energy, uniformly
over all box sizes and source positions in dimension at least three. -/
theorem point_evaluation_bound (hd : 3 ≤ d) (src : Site d N) (f : Site d N → ℝ) :
    (f src)^2 ≤ 2 * ∑ e, (pinnedGradient f e)^2 := by
  let L := 3*N
  let F := fun z : Arc => flux z.1 z.2.1 z.2.2
  let D := diff src f
  have hdiv : ∑ z ∈ arcs L, F z * D z = f src := by
    rw [sum_arcs]
    change (∑ l ∈ range L, ∑ a ∈ layer l, ∑ i, flux l a i *
      (traceValue src f a - traceValue src f (up a i))) = _
    rw [finite_divergence]
    have hend : ∑ a ∈ layer L, mass L * traceValue src f a = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      simp [traceValue,terminal_outside hd src ha]
    rw [hend,sub_zero]
    simp [traceValue,physicalPoint_zero]
  have hflux : ∑ z ∈ arcs L, (F z)^2 ≤ 2 := by rw [sum_arcs]; exact finite_energy L
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (arcs L) F D
  rw [hdiv] at hc
  exact hc.trans (mul_le_mul hflux (cutoff_energy hd src f L)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num))

/-- The massless Green diagonal of the actual pinned box is at most two,
including sources arbitrarily close to its boundary. -/
theorem pinnedGreen_diag_le_two (hd : 3 ≤ d) (src : Site d N) : pinnedGreen d N src src ≤ 2 := by
  have h := point_evaluation_bound hd src (pinnedGreen d N src)
  rw [pinnedGreen_column_energy (by omega)] at h
  nlinarith [sq_nonneg (pinnedGreen d N src src - 2)]

/-- The same random majorant bounds every ground state. Its expected total
exchange energy is at most `8 t² Nᵈ/(3 J)`, uniformly in the box. -/
theorem ground_exchange_majorant (hd : 3 ≤ d) {J t : ℝ} (hJ : 0 < J) (ht : 0 < t) :
    let M := fun g : Field d N => (2/J) *
      pinnedFlowEnergy (inducedFlow (fun x => pinnedGradient (pinnedGreen d N x)) g)
    (∀ (g : Field d N) (U : Config d N), IsGroundState J g U → cleanEnergy J U ≤ M g) ∧
      (∫ g, M g ∂squareFieldLaw (Site d N) t) ≤ (8*t^2/(3*J)) * (N : ℝ)^d := by
  simpa only [show (4:ℝ)*2 = 8 by norm_num] using
    ground_exchange_majorant_of_green hJ ht (pinnedGreen d N) (pinnedGreen_weak (by omega))
      (pinnedGreen_diag_le_two hd)

end
end RFHeisenberg.OctantFlow
