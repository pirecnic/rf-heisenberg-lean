import RFHeisenberg.BlockTaylorMean
import RFHeisenberg.FreezeFieldPolynomial

/-! Polynomial degree of the actual localized fourth-order Taylor coefficient
on the independent Cartesian square field at fixed angle. -/
namespace RFHeisenberg
noncomputable section
open MvPolynomial MeasureTheory Real Matrix
variable {d N : ℕ}

private abbrev R (d N : ℕ) := MvPolynomial (Site d N × Fin 2) ℝ

private def HasDegree (n : ℕ) (f : Field d N → ℝ) :=
  ∃ p : R d N, p.totalDegree≤n ∧ ∀ g,evalField p g=f g

private theorem HasDegree.add {f h : Field d N → ℝ} {n : ℕ}
    (hf : HasDegree n f) (hh : HasDegree n h) : HasDegree n (fun g => f g+h g) := by
  obtain ⟨p,hp,H⟩ := hf;obtain ⟨q,hq,K⟩ := hh
  exact ⟨p+q,(totalDegree_add ..).trans (max_le hp hq),fun g => by simp [evalField] at H K ⊢;rw [H,K]⟩

private theorem HasDegree.mul {f h : Field d N → ℝ} {n m : ℕ}
    (hf : HasDegree n f) (hh : HasDegree m h) : HasDegree (n+m) (fun g => f g*h g) := by
  obtain ⟨p,hp,H⟩ := hf;obtain ⟨q,hq,K⟩ := hh
  exact ⟨p*q,(totalDegree_mul ..).trans (Nat.add_le_add hp hq),fun g => by simp [evalField] at H K ⊢;rw [H,K]⟩

private theorem HasDegree.scale {f : Field d N → ℝ} {n : ℕ} (c : ℝ)
    (hf : HasDegree n f) : HasDegree n (fun g => c*f g) := by
  obtain ⟨p,hp,H⟩ := hf
  refine ⟨C c*p,(totalDegree_mul ..).trans (by simpa using hp),?_⟩
  intro g
  change eval _ (C c*p)=_
  rw [map_mul,eval_C]
  exact congrArg (c*·) (H g)

private theorem HasDegree.pow {f : Field d N → ℝ} {n : ℕ} (k : ℕ)
    (hf : HasDegree n f) : HasDegree (n*k) (fun g => (f g)^k) := by
  obtain ⟨p,hp,H⟩ := hf
  refine ⟨p^k,(totalDegree_pow ..).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right k hp),?_⟩
  intro g
  simp [evalField] at H ⊢
  rw [H]

private theorem HasDegree.sum {ι : Type*} (I : Finset ι) (f : ι → Field d N → ℝ) {n : ℕ}
    (hf : ∀ i,HasDegree n (f i)) : HasDegree n (fun g => ∑ i∈I,f i g) := by
  choose p hp H using hf
  refine ⟨∑ i∈I,p i,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro i _;exact hp i
  · intro g
    simp only [evalField,map_sum] at H ⊢
    exact Finset.sum_congr rfl (fun i _ => H i g)

private theorem cartesian_mode_degree (a b : ℝ) (x : Site d N) :
    HasDegree 1 (fun g => a*g x 0+b*g x 1) := by
  have h (k : Fin 2) : HasDegree 1 (fun g : Field d N => g x k) :=
    ⟨X (x,k),(isHomogeneous_X ℝ (x,k)).totalDegree_le,fun _ => by simp [evalField]⟩
  exact ((h 0).scale a).add ((h 1).scale b)

private theorem transverse_degree (s : ℝ) (x : Site d N) :
    HasDegree 1 (fun g => transverse g s x) := by
  convert cartesian_mode_degree (-sin s) (cos s) x using 2
  unfold transverse;ring

private theorem longitudinal_degree (s : ℝ) (x : Site d N) :
    HasDegree 1 (fun g => longitudinal g s x) := by
  convert cartesian_mode_degree (cos s) (sin s) x using 2
  unfold longitudinal;ring

theorem blockReadJet_polynomial {j : ℕ} (hj : 1≤j ∧ j≤4) (μ s : ℝ) (r : ℕ) (x : Site d N) :
    ∃ p : R d N,p.totalDegree≤j ∧ ∀ g,evalField p g=blockReadJet j μ r g s x := by
  have H : HasDegree j (fun g : Field d N => physicalResponseOfOrder g μ s j x) := by
    rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with h|h|h|h
    · subst j
      exact HasDegree.sum Finset.univ _ (fun y => (transverse_degree s y).scale ((angularOperator d N μ)⁻¹ x y))
    · subst j;obtain ⟨p,hp,H⟩ := exists_homogeneous_angular_second μ s x;exact ⟨p,hp.totalDegree_le,H⟩
    · subst j;obtain ⟨p,hp,H⟩ := exists_homogeneous_angular_third μ s x;exact ⟨p,hp.totalDegree_le,H⟩
    · subst j;exact centered_fourth_polynomial μ s x
  obtain ⟨p,hp,H⟩ := H
  let S := Finset.univ.filter (fun y => responseRadius x y≤r)
  refine ⟨frozenFieldPolynomial S p,(frozenFieldPolynomial_degree ..).trans hp,?_⟩
  intro g
  have h y : partialField S g y=readBallField x r g y := by funext z;simp [S,partialField,readBallField]
  simp only [frozenFieldPolynomial_eval,H,h,blockReadJet]

/-- This representation is on the physical field coordinates, including
all assigned boundary edges and the conditional responses at both endpoints. -/
theorem readEnergyFourthAt_polynomial (μ s : ℝ) (r : ℕ) (P : Finset (Site d N))
    (E : Finset (PinnedEdgeSlot d N)) :
    ∃ p : R d N,p.totalDegree≤4 ∧ ∀ g,evalField p g=readEnergyFourthAt μ r P E g s := by
  let u j x (g : Field d N) := blockReadJet j μ r g s x
  let b j e (g : Field d N) := pinnedGradient (blockReadJet j μ r g s) e
  have hu j (hj : 1≤j ∧ j≤4) x : HasDegree j (u j x) := blockReadJet_polynomial hj μ s r x
  have hb j (hj : 1≤j ∧ j≤4) e : HasDegree j (b j e) := by
    have h := HasDegree.sum Finset.univ _ (fun y => (hu j hj y).scale (pinnedIncidence d N e y))
    convert h using 2
    exact (congrFun (pinnedIncidence_mulVec _) e).symm
  have hedge e : HasDegree 4 (fun g => (b 2 e g)^2/2+b 1 e g*b 3 e g-(b 1 e g)^4/24) := by
    have H := (((hb 2 (by decide) e).pow 2).scale (1/2)).add ((hb 1 (by decide) e).mul (hb 3 (by decide) e))
    convert H.add (((hb 1 (by decide) e).pow 4).scale (-1/24)) using 2
    ring
  have hsite x : HasDegree 4 (fun g => longitudinal g s x*u 1 x g*u 2 x g+
      transverse g s x*(u 1 x g)^3/6-transverse g s x*u 3 x g) := by
    have H := (((longitudinal_degree s x).mul (hu 1 (by decide) x)).mul (hu 2 (by decide) x)).add
      (((transverse_degree s x).mul ((hu 1 (by decide) x).pow 3)).scale (1/6))
    convert H.add (((transverse_degree s x).mul (hu 3 (by decide) x)).scale (-1)) using 2
    ring
  exact (HasDegree.sum E _ hedge).add (HasDegree.sum P _ hsite)

end
end RFHeisenberg
