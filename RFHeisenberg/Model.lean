import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Continuous hard-circle model with fixed exterior angle zero

The physical coordinate of an index `i : Fin N` is `i.val + 1`.
A positive-coordinate bond begins at each site in each direction. At the last
site the other endpoint is pinned. A first-coordinate site also has a bond to
its lower pinned neighbour. Thus internal and crossing bonds occur once,
including the two distinct crossing bonds when the side length is one.
-/

noncomputable section
open scoped BigOperators

namespace RFHeisenberg

abbrev Site (d N : ℕ) := Fin d → Fin N
abbrev Config (d N : ℕ) := Site d N → Real.Angle
abbrev Field (d N : ℕ) := Site d N → Fin 2 → ℝ

/-- Internal endpoint in the positive coordinate direction, or the exterior. -/
def nextSite {d N : ℕ} (x : Site d N) (i : Fin d) : Option (Site d N) :=
  if h : (x i).val + 1 < N then
    some (Function.update x i ⟨(x i).val + 1, h⟩)
  else none

/-- Evaluation at an endpoint, extending the angles outside the box by zero. -/
def pinnedValue {d N : ℕ} (U : Config d N) : Option (Site d N) → Real.Angle
  | none => 0
  | some x => U x

/-- The Euclidean squared chord of the two physical unit spins. -/
def chordSquared (a b : Real.Angle) : ℝ :=
  (a.cos - b.cos) ^ 2 + (a.sin - b.sin) ^ 2

/-- The clean exchange energy; the first and last boundary bonds are distinct. -/
def cleanEnergy {d N : ℕ} (J : ℝ) (U : Config d N) : ℝ :=
  J / 2 * ∑ x : Site d N, ∑ i : Fin d,
    (chordSquared (U x) (pinnedValue U (nextSite x i)) +
      if (x i).val = 0 then chordSquared (U x) 0 else 0)

/-- Coupling to a quenched, two-coordinate vector field. -/
def fieldPairing {d N : ℕ} (g : Field d N) (U : Config d N) : ℝ :=
  ∑ x : Site d N, (g x 0 * (U x).cos + g x 1 * (U x).sin)

def hamiltonian {d N : ℕ} (J : ℝ) (g : Field d N) (U : Config d N) : ℝ :=
  cleanEnergy J U - fieldPairing g U

/-- A global minimizer among all physical configurations with the fixed pins. -/
def IsGroundState {d N : ℕ} (J : ℝ) (g : Field d N) (U : Config d N) : Prop :=
  ∀ W : Config d N, hamiltonian J g U ≤ hamiltonian J g W

/-- Squared geodesic angle to the pinned spin, averaged over all sites.
`Real.Angle` is the metric additive quotient by the multiples of `2 * Real.pi`. -/
def meanSquaredAngle {d N : ℕ} (U : Config d N) : ℝ :=
  (∑ x : Site d N, dist (U x) 0 ^ 2) / (N : ℝ) ^ d

/-- Worst angle deviation among all ground states of this particular field.
The maximum is attained (see `ModelLemmas.lean`). -/
def groundMax {d N : ℕ} (J : ℝ) (g : Field d N) : ℝ :=
  sSup (meanSquaredAngle '' {U : Config d N | IsGroundState J g U})

end RFHeisenberg

