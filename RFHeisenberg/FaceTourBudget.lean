import RFHeisenberg.DecoratedEncoding
import Mathlib.Tactic

/-! # Coarse face tours from an ordered fine walk, as in (F.5)

All distances and budgets count integer steps. A point visited more than
once contributes zero displacement between occurrences at the same time.
-/

namespace RFHeisenberg.Chaining
open RFHeisenberg.Block
variable {d q : ℕ} {C : Type*}

def latticeL1 (a b : LatticePoint d) : ℕ := ∑ i, (a i - b i).natAbs

theorem latticeL1_triangle (a b c : LatticePoint d) :
    latticeL1 a c ≤ latticeL1 a b + latticeL1 b c := by
  unfold latticeL1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simpa only [show a i - b i + (b i - c i) = a i - c i by ring] using
    Int.natAbs_add_le (a i - b i) (b i - c i)

theorem latticeL1_comm (a b : LatticePoint d) : latticeL1 a b = latticeL1 b a := by
  apply Finset.sum_congr rfl
  intro i _
  rw [show a i - b i = -(b i - a i) by ring, Int.natAbs_neg]

def scaleLatticePoint (s : ℕ) (a : LatticePoint d) : LatticePoint d := fun i => (s:ℤ)*a i

theorem latticeL1_scale (s : ℕ) (a b : LatticePoint d) :
    latticeL1 (scaleLatticePoint s a) (scaleLatticePoint s b) = s*latticeL1 a b := by
  simp only [latticeL1, scaleLatticePoint, ← mul_sub, Int.natAbs_mul, Int.natAbs_natCast,
    Finset.mul_sum]

def pointTourLength (p : Fin q → LatticePoint d) : ℕ :=
  ∑ j, ∑ i, (tourIncrement p j i).natAbs

theorem pointTourLength_eq (p : Fin q → LatticePoint d) :
    pointTourLength p = ∑ j : Fin q, latticeL1
      (Fin.cons (α := fun _ => LatticePoint d) 0 p j.succ)
      (Fin.cons (α := fun _ => LatticePoint d) 0 p j.castSucc) := rfl

private theorem walk_segment_le {T a b : ℕ} (w : ℕ → LatticePoint d)
    (hstep : ∀ k < T, latticeL1 (w (k+1)) (w k) ≤ 1) (hab : a ≤ b) (hb : b ≤ T) :
    latticeL1 (w b) (w a) ≤ b-a := by
  induction b, hab using Nat.le_induction with
  | base => simp [latticeL1]
  | succ k hak ih =>
    have h₁ := latticeL1_triangle (w (k+1)) (w k) (w a)
    have h₂ := hstep k (by omega)
    have h₃ := ih (by omega)
    omega

theorem ordered_time_sum (τ : Fin (q+1) → ℕ) (hτ : Monotone τ) :
    ∑ j : Fin q, (τ j.succ - τ j.castSucc) = τ (Fin.last q) - τ 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.sum_univ_castSucc]
    let u : Fin (q+1) → ℕ := fun k => τ k.castSucc
    have h₁ : Monotone u := fun _ _ h => hτ h
    change (∑ j : Fin q, (u j.succ - u j.castSucc)) +
      (τ (Fin.last (q+1)) - u (Fin.last q)) = _
    rw [ih u h₁]
    have h₂ : u 0 ≤ u (Fin.last q) := h₁ (Fin.zero_le _)
    have h₃ : u (Fin.last q) ≤ τ (Fin.last (q+1)) := hτ (Fin.le_last _)
    have hh : u 0 = τ 0 := rfl
    omega

/-- Take any nondecreasing sequence of visiting times, with origin at time
zero. All times are bounded by T. A nearest-neighbor walk satisfies the
step hypothesis with equality; stationary steps are allowed as well. -/
theorem ordered_walk_subsequence_le (T : ℕ) (w : ℕ → LatticePoint d) (hw : w 0 = 0)
    (hstep : ∀ k < T, latticeL1 (w (k+1)) (w k) ≤ 1)
    (τ : Fin (q+1) → ℕ) (hτ : Monotone τ) (h₀ : τ 0 = 0) (hT : τ (Fin.last q) ≤ T) :
    pointTourLength (fun j : Fin q => w (τ j.succ)) ≤ T := by
  rw [pointTourLength_eq]
  have hpt (k : Fin (q+1)) :
      Fin.cons (α := fun _ => LatticePoint d) 0 (fun j : Fin q => w (τ j.succ)) k = w (τ k) := by
    refine Fin.cases ?_ (fun _ => rfl) k
    simp [h₀, hw]
  simp_rw [hpt]
  calc
    _ ≤ ∑ j : Fin q, (τ j.succ - τ j.castSucc) := by
      apply Finset.sum_le_sum
      intro j _
      exact walk_segment_le w hstep (hτ (Fin.castSucc_le_succ j))
        ((hτ (Fin.le_last _)).trans hT)
    _ ≤ _ := by rw [ordered_time_sum τ hτ, h₀, Nat.sub_zero]; exact hT

/-- Each approximation costs at most `R` steps at either end of a
displacement. The origin is common to both tours. -/
theorem faceTourLength_of_anchors (v : FaceEnumeration d q C)
    (x : Fin q → LatticePoint d) (s R : ℕ)
    (hclose : ∀ j, latticeL1 (scaleLatticePoint s (v j).1.1) (x j) ≤ R) :
    s * faceTourLength v ≤ 2*R*q + pointTourLength x := by
  let p := fun j : Fin q => (v j).1.1
  let u := Fin.cons (α := fun _ => LatticePoint d) 0 p
  let z := Fin.cons (α := fun _ => LatticePoint d) 0 x
  have h (j : Fin (q+1)) : latticeL1 (scaleLatticePoint s (u j)) (z j) ≤ R := by
    refine Fin.cases ?_ (fun k => hclose k) j
    simp [u,z,latticeL1,scaleLatticePoint]
  have hedge (j : Fin q) : s*latticeL1 (u j.succ) (u j.castSucc) ≤
      2*R + latticeL1 (z j.succ) (z j.castSucc) := by
    rw [← latticeL1_scale]
    let a := scaleLatticePoint s (u j.succ)
    let b := scaleLatticePoint s (u j.castSucc)
    have h₁ := latticeL1_triangle a (z j.succ) b
    have h₂ := latticeL1_triangle (z j.succ) (z j.castSucc) b
    have h₃ : latticeL1 a (z j.succ) ≤ R := h _
    have h₄ : latticeL1 (z j.castSucc) b ≤ R := (latticeL1_comm _ _).le.trans (h _)
    change latticeL1 a b ≤ _
    omega
  change s * (∑ j : Fin q, latticeL1 (u j.succ) (u j.castSucc)) ≤ _
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun j _ => hedge j)).trans_eq ?_
  rw [Finset.sum_add_distrib]
  simp [pointTourLength_eq, z, Nat.mul_comm q]

/-- Numerical budget in (F.5) when anchors are visited in order on a walk
of length at most (3n), and each coarse face is within (c d s) fine steps. -/
theorem faceTourLength_of_ordered_walk (v : FaceEnumeration d q C)
    (s c n T : ℕ) (hT : T ≤ 3*n) (w : ℕ → LatticePoint d) (hw : w 0 = 0)
    (hstep : ∀ k < T, latticeL1 (w (k+1)) (w k) ≤ 1)
    (τ : Fin (q+1) → ℕ) (hτ : Monotone τ) (h₀ : τ 0 = 0) (hEnd : τ (Fin.last q) ≤ T)
    (hclose : ∀ j : Fin q, latticeL1 (scaleLatticePoint s (v j).1.1) (w (τ j.succ)) ≤ c*d*s) :
    s*faceTourLength v ≤ 2*c*d*s*q + 3*n := by
  have h₁ := faceTourLength_of_anchors v _ s (c*d*s) hclose
  have h₂ := (ordered_walk_subsequence_le T w hw hstep τ hτ h₀ hEnd).trans hT
  calc
    _ ≤ _ := h₁
    _ ≤ 2*(c*d*s)*q + 3*n := Nat.add_le_add_left h₂ _
    _ = _ := by ring

/-- Integer step budget to insert in the signed-vector counting theorem.
The floor appears only on the fine-walk term. -/
theorem faceTourLength_to_integer_budget (v : FaceEnumeration d q C) {s c n : ℕ}
    (hs : 0 < s) (h : s*faceTourLength v ≤ 2*c*d*s*q + 3*n) :
    faceTourLength v ≤ 2*c*d*q + (3*n)/s := by
  have hprod : faceTourLength v*s ≤ 3*n + s*(2*c*d*q) := by
    calc
      _ = s*faceTourLength v := Nat.mul_comm _ _
      _ ≤ _ := h
      _ = _ := by ring
  have hb := (Nat.le_div_iff_mul_le hs).mpr hprod
  rwa [Nat.add_mul_div_left _ _ hs, Nat.add_comm] at hb

end RFHeisenberg.Chaining
