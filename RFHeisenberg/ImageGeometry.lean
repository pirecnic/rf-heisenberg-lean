import RFHeisenberg.KilledWalkDomination

namespace RFHeisenberg.KilledWalk

variable {d : ℕ}

/-- Displacement from a translated, reflected image of `y` in the box with pins at `-1,N`. -/
def imageOffset (N : ℕ) (x y : Grid d) (σ : Fin d → Bool) (k : Grid d) : Grid d :=
  fun i => x i - ((if σ i then -(y i + 1) else y i + 1) - 1 + 2*((N:ℤ)+1)*k i)

end RFHeisenberg.KilledWalk
