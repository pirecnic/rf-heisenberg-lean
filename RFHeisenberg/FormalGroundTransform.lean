import RFHeisenberg.AngularHessian

/-! # Physical Dirichlet ground-state transform over a coefficient algebra

The exterior value of the multiplier is one on every physical pin. The
algebra can be a truncated polynomial algebra, including nilpotents.
-/

namespace RFHeisenberg
open Matrix
open scoped Matrix
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℝ R] {d N : ℕ}

def algebraIncidence (R : Type*) [CommRing R] [Algebra ℝ R] (d N : ℕ) :=
  (pinnedIncidence d N).map (algebraMap ℝ R)

def algebraGradient (u : Site d N → R) (e : PinnedEdgeSlot d N) : R :=
  if e.2.2 then u e.1 - (nextSite e.1 e.2.1).elim 0 u
  else if (e.1 e.2.1).val = 0 then u e.1 else 0

private theorem algebraIncidence_explicit (e : PinnedEdgeSlot d N) (x : Site d N) :
    algebraIncidence R d N e x = algebraGradient (fun z => if z=x then 1 else 0 : Site d N → R) e := by
  change algebraMap ℝ R (pinnedGradient (fun z => if z=x then 1 else 0) e) = _
  obtain ⟨z,i,b⟩ := e
  cases b <;> cases hn : nextSite z i <;>
    simp only [pinnedGradient,algebraGradient,Bool.false_eq_true,if_false,if_true,
      hn,Option.elim_some,Option.elim_none,map_sub] <;>
    split_ifs <;> simp_all

theorem algebraIncidence_mulVec (u : Site d N → R) :
    algebraIncidence R d N *ᵥ u = algebraGradient u := by
  classical
  funext e
  obtain ⟨z,i,b⟩ := e
  cases b <;> cases hn : nextSite z i <;> by_cases hl : (z i).val=0 <;>
    simp [Matrix.mulVec,dotProduct,algebraIncidence_explicit,algebraGradient,hn,hl,
      sub_mul,Finset.sum_sub_distrib,ite_mul]

def algebraHessian (a : PinnedEdgeSlot d N → R) (c : Site d N → R) :=
  (algebraIncidence R d N)ᵀ * diagonal a * algebraIncidence R d N + diagonal c

def algebraConductance (a : PinnedEdgeSlot d N → R) (u : Site d N → R) (e : PinnedEdgeSlot d N) :=
  a e * u e.1 * (if e.2.2 then (nextSite e.1 e.2.1).elim 1 u else 1)

def algebraPinEdge (a : PinnedEdgeSlot d N → R) (x : Site d N) (e : PinnedEdgeSlot d N) : R :=
  if e.1 = x ∧ (if e.2.2 then nextSite e.1 e.2.1 = none else (e.1 e.2.1).val = 0) then a e else 0

def algebraPinWeight (a : PinnedEdgeSlot d N → R) (x : Site d N) := ∑ e, algebraPinEdge a x e

theorem algebraHessian_apply (a : PinnedEdgeSlot d N → R) (c f : Site d N → R)
    (x : Site d N) : (algebraHessian a c *ᵥ f) x =
      (∑ e, algebraIncidence R d N e x * (a e * algebraGradient f e)) + c x*f x := by
  simp only [algebraHessian,Matrix.add_mulVec,← Matrix.mulVec_mulVec,
    algebraIncidence_mulVec,Pi.add_apply,Matrix.mulVec_diagonal]
  change (∑ e, _ * (diagonal a *ᵥ algebraGradient f) e) + _ = _
  simp only [Matrix.mulVec_diagonal, Matrix.transpose_apply]

private theorem algebra_ground_edge (a : PinnedEdgeSlot d N → R) (u f : Site d N → R)
    (x : Site d N) (e : PinnedEdgeSlot d N) :
    u x * (algebraIncidence R d N e x * (a e * algebraGradient (u*f) e)) =
      algebraIncidence R d N e x * (algebraConductance a u e * algebraGradient f e) +
        (u x*f x) * (algebraIncidence R d N e x * (a e * algebraGradient u e) -
          algebraPinEdge a x e) := by
  simp only [algebraIncidence_explicit]
  obtain ⟨z,i,b⟩ := e
  cases b <;> cases hn : nextSite z i with
  | none =>
    by_cases hx : z = x <;> by_cases h₀ : (z i).val = 0 <;>
      simp_all [algebraGradient,algebraConductance,algebraPinEdge] <;> ring
  | some y =>
    by_cases hx : z = x <;> by_cases hy : y = x <;> by_cases h₀ : (z i).val = 0 <;>
      simp_all [algebraGradient,algebraConductance,algebraPinEdge] <;> ring

theorem algebraHessian_ground_transform (a : PinnedEdgeSlot d N → R) (c u : Site d N → R) :
    diagonal u * algebraHessian a c * diagonal u =
      algebraHessian (algebraConductance a u) (fun x =>
        u x * ((algebraHessian a c *ᵥ u) x - algebraPinWeight a x)) := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro y
  let f : Site d N → R := Pi.single y 1
  change (_ *ᵥ f) = (_ *ᵥ f)
  funext x
  have hmul : diagonal u *ᵥ f = u*f := funext (Matrix.mulVec_diagonal u f)
  simp only [← Matrix.mulVec_mulVec,hmul,Matrix.mulVec_diagonal,algebraHessian_apply,Pi.mul_apply]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ => algebra_ground_edge a u f x e)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_sub_distrib] at he
  unfold algebraPinWeight
  linear_combination he

theorem algebraHessian_one (a : PinnedEdgeSlot d N → R) (c : Site d N → R)
    (x : Site d N) : (algebraHessian a c *ᵥ 1) x = algebraPinWeight a x + c x := by
  rw [algebraHessian_apply]
  simp only [Pi.one_apply,mul_one,algebraPinWeight]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [algebraIncidence_explicit]
  obtain ⟨y,i,b⟩ := e
  cases b with
  | false =>
    by_cases h₀ : (y i).val = 0 <;> simp [algebraGradient,algebraPinEdge,h₀,ite_mul]
  | true =>
    cases hn : nextSite y i <;> simp [algebraGradient,algebraPinEdge,hn,ite_mul]

end
end RFHeisenberg
