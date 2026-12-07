import RFHeisenberg.BlockReadJetBudget

/-! The fourth-order energy coefficient at one point or bond is bounded by
the same physical moment majorant as the fifth-order Taylor remainder. -/
namespace RFHeisenberg
noncomputable section
open Polynomial MeasureTheory
variable {d N : ℕ}

private theorem coefficient_four {P Q : ℝ[X]} (h : ∀ t : ℝ, diagonalTaylor4 P t=Q.eval t) :
    P.coeff 4=Q.coeff 4 := by
  let p := ∑ i ∈ Finset.range 5,monomial i (P.coeff i)
  have he (t : ℝ) : p.eval t=Q.eval t := by
    rw [←h t]
    simp [p,diagonalTaylor4,eval_finset_sum,eval_monomial,mul_comm]
  have hP : p=Q := Polynomial.funext he
  rw [←hP]
  simp [p,coeff_monomial,Finset.sum_range_succ]

private theorem coeff_le_mass (P : ℝ[X]) (k : ℕ) : |P.coeff k|≤polynomialAbsMass P := by
  by_cases hk : k∈P.support
  · exact Finset.single_le_sum (fun i (_ : i∈P.support) => abs_nonneg (P.coeff i)) hk
  · rw [Polynomial.notMem_support_iff.mp hk,abs_zero];exact polynomialAbsMass_nonneg P

theorem readBondFourth_le (p : ℕ → ℝ) :
    |(p 2)^2/2+p 1*p 3-(p 1)^4/24|≤readBondTaylorBudget p := by
  let h := (p 2)^2/2+p 1*p 3-(p 1)^4/24
  let Q : ℝ[X] := monomial 2 ((p 1)^2/2)+monomial 3 (p 1*p 2)+monomial 4 h
  let P := diagonalExchangePolynomial (diagonalJet (p 1) (p 2) (p 3) (p 4))
  have he : ∀ t : ℝ, diagonalTaylor4 P t=Q.eval t := by
    intro t
    simp only [P,diagonalTaylor4_exchange_explicit,Q,eval_add,eval_monomial,h];ring
  have hq : Q.coeff 4=h := by simp [Q,coeff_monomial]
  have hc := coeff_le_mass P 4
  rw [coefficient_four he,hq] at hc
  exact hc.trans (le_add_of_nonneg_left (by positivity))

theorem readSiteFourth_le (f a : ℝ) (p : ℕ → ℝ) :
    |f*p 1*p 2+a*(p 1)^3/6-a*p 3|≤readSiteTaylorBudget f a p := by
  let h := f*p 1*p 2+a*(p 1)^3/6-a*p 3
  let Q : ℝ[X] := monomial 1 (-f)+monomial 2 (-a*p 1)+
    monomial 3 (f*(p 1)^2/2-a*p 2)+monomial 4 h
  let P := diagonalFieldPolynomial f a (diagonalJet (p 1) (p 2) (p 3) (p 4))
  have he : ∀ t : ℝ, diagonalTaylor4 P t=Q.eval t := by
    intro t
    simp only [P,diagonalTaylor4_field_explicit,Q,eval_add,eval_monomial,h];ring
  have hq : Q.coeff 4=h := by simp [Q,coeff_monomial]
  have hc := coeff_le_mass P 4
  rw [coefficient_four he,hq] at hc
  have hb : 0≤localJetSize (p 1) (p 2) (p 3) (p 4) := by dsimp [localJetSize];positivity
  exact hc.trans (le_add_of_nonneg_left (by positivity))

def localFourthSite (μ : ℝ) (r : ℕ) (x : Site d N) (g : Field d N) (s : ℝ) :=
  let u := fun j => blockReadJet j μ r g s x
  longitudinal g s x*u 1*u 2+transverse g s x*(u 1)^3/6-transverse g s x*u 3

def localFourthBond (μ : ℝ) (r : ℕ) (e : PinnedEdgeSlot d N) (g : Field d N) (s : ℝ) :=
  let u := fun j => pinnedGradient (blockReadJet j μ r g s) e
  (u 2)^2/2+u 1*u 3-(u 1)^4/24

/-- Centering and the sum over at most 2d assigned bonds can now use the
same square-law envelope for every evaluation angle, site, and active slot. -/
theorem localFourth_moment (d : ℕ) (hd : 5≤d) (v : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N → ∀ r : ℕ,
      (∀ x : Site d N, ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g, 0≤Y g) ∧
        (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C ∧
        ∀ᵐ g ∂squareFieldLaw (Site d N) 1, ∀ s, |localFourthSite μ r x g s|≤Y g) ∧
      (∀ e : PinnedEdgeSlot d N, ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g, 0≤Y g) ∧
        (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C ∧
        ∀ g s, |localFourthBond μ r e g s|≤Y g) := by
  obtain ⟨C,hC,H⟩ := readDiagonalTaylor_uniform_moments d hd v
  refine ⟨C,hC,?_⟩
  intro N μ hm hμ hN r
  obtain ⟨hS,hE⟩ := H hm hμ hN r
  constructor
  · intro x
    obtain ⟨Y,hc,h₀,hM,hs⟩ := hS x
    refine ⟨Y,hc,h₀,hM,?_⟩
    filter_upwards [hs] with g hg
    exact fun s => (readSiteFourth_le ..).trans (hg s)
  · intro e
    obtain ⟨Y,hc,h₀,hM,hE⟩ := hE e
    exact ⟨Y,hc,h₀,hM,fun g s => (readBondFourth_le ..).trans (hE g s)⟩

end
end RFHeisenberg
