import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Exact short return counts for simple nearest-neighbour walk on the five-dimensional lattice. -/

namespace RFHeisenberg.WalkReturns

structure Site where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  deriving DecidableEq

def origin : Site := ⟨0, 0, 0, 0, 0⟩

inductive Step
  | ap | am | bp | bm | cp | cm | dp | dm | ep | em
  deriving DecidableEq

def move (x : Site) : Step → Site
  | .ap => { x with a := x.a + 1 }
  | .am => { x with a := x.a - 1 }
  | .bp => { x with b := x.b + 1 }
  | .bm => { x with b := x.b - 1 }
  | .cp => { x with c := x.c + 1 }
  | .cm => { x with c := x.c - 1 }
  | .dp => { x with d := x.d + 1 }
  | .dm => { x with d := x.d - 1 }
  | .ep => { x with e := x.e + 1 }
  | .em => { x with e := x.e - 1 }

/-- A walk to the origin consists of its first signed coordinate step and the
remaining walk from the resulting site. A zero-step walk is possible exactly
when its initial site is the origin. -/
def PathToOrigin : Nat → Site → Type
  | 0, x => PLift (x = origin)
  | n+1, x => (s : Step) × PathToOrigin n (move x s)

instance : Fintype Step where
  elems := {.ap, .am, .bp, .bm, .cp, .cm, .dp, .dm, .ep, .em}
  complete s := by cases s <;> decide

instance pathFintype (n : Nat) (x : Site) : Fintype (PathToOrigin n x) :=
  match n with
  | 0 => inferInstanceAs (Fintype (PLift (x = origin)))
  | n+1 =>
    letI := fun s : Step => pathFintype n (move x s)
    inferInstanceAs (Fintype ((s : Step) × PathToOrigin n (move x s)))

def count : Nat → Site → Nat
  | 0, x => if x = origin then 1 else 0
  | n+1, x => count n (move x .ap) + count n (move x .am) +
    count n (move x .bp) + count n (move x .bm) +
    count n (move x .cp) + count n (move x .cm) +
    count n (move x .dp) + count n (move x .dm) +
    count n (move x .ep) + count n (move x .em)

theorem card_paths (n : Nat) (x : Site) :
    Fintype.card (PathToOrigin n x) = count n x := by
  induction n generalizing x with
  | zero =>
    change Fintype.card (PLift (x = origin)) = _
    by_cases h : x = origin <;> simp [count, h]
  | succ n ih =>
    change Fintype.card ((s : Step) × PathToOrigin n (move x s)) = _
    rw [Fintype.card_sigma]
    simp only [ih]
    change Finset.sum ({Step.ap, .am, .bp, .bm, .cp, .cm, .dp, .dm, .ep, .em} :
      Finset Step) _ = _
    simp [count, Finset.sum_insert, Nat.add_assoc]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem return_two : Fintype.card (PathToOrigin 2 origin) = 10 := by
  rw [card_paths]
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem return_four : Fintype.card (PathToOrigin 4 origin) = 270 := by
  rw [card_paths]
  decide

/-- A signed permutation whose powers act transitively on the ten steps. -/
private def rotate (x : Site) : Site := ⟨-x.e, x.a, x.b, x.c, x.d⟩

private def rotateStep : Step → Step
  | .ap => .bp | .bp => .cp | .cp => .dp | .dp => .ep | .ep => .am
  | .am => .bm | .bm => .cm | .cm => .dm | .dm => .em | .em => .ap

private theorem rotate_move (x : Site) (s : Step) :
    move (rotate x) (rotateStep s) = rotate (move x s) := by
  cases s <;> simp [rotate, rotateStep, move] <;> omega

private theorem rotate_count (n : Nat) (x : Site) : count n (rotate x) = count n x := by
  induction n generalizing x with
  | zero =>
    cases x
    simp [count, rotate, origin, and_comm, and_assoc]
  | succ n ih =>
    have h (s : Step) : count n (move (rotate x) (rotateStep s)) = count n (move x s) := by
      rw [rotate_move, ih]
    have h1 := h .ap; have h2 := h .am; have h3 := h .bp; have h4 := h .bm
    have h5 := h .cp; have h6 := h .cm; have h7 := h .dp; have h8 := h .dm
    have h9 := h .ep; have h10 := h .em
    simp only [rotateStep] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    simp only [count]
    omega

private theorem count_succ_origin (n : Nat) : count (n+1) origin = 10 * count n (move origin .ap) := by
  have h (s : Step) : count n (move origin (rotateStep s)) = count n (move origin s) := by
    calc
      _ = count n (move (rotate origin) (rotateStep s)) := rfl
      _ = _ := by rw [rotate_move, rotate_count]
  have h1 := h .ap; have h2 := h .am; have h3 := h .bp; have h4 := h .bm
  have h5 := h .cp; have h6 := h .cm; have h7 := h .dp; have h8 := h .dm
  have h9 := h .ep
  simp only [rotateStep] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp only [count]
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem return_six : Fintype.card (PathToOrigin 6 origin) = 10900 := by
  rw [card_paths]
  change count (5+1) origin = 10900
  rw [count_succ_origin]
  have h : count 5 (move origin .ap) = 1090 := by decide
  rw [h]

end RFHeisenberg.WalkReturns
