import RFHeisenberg.BlockDiagonalTaylor

/-! Fourth-order expansion of the diagonal microscopic energy on its actual
assigned sites and live pinned bonds, before imposing the angular cutoff. -/
namespace RFHeisenberg
noncomputable section
open Real KilledWalk
variable {d N : ℕ}

def readSiteTaylor (t f a : ℝ) (p : ℕ → ℝ) :=
  -t*f - t^2*(a*p 1) + t^3*(f*(p 1)^2/2-a*p 2)
    + t^4*(f*p 1*p 2+a*(p 1)^3/6-a*p 3)

def readBondTaylor (t : ℝ) (p : ℕ → ℝ) :=
  t^2*((p 1)^2/2) + t^3*(p 1*p 2)
    + t^4*((p 2)^2/2+p 1*p 3-(p 1)^4/24)

def readSiteTaylorBudget (f a : ℝ) (p : ℕ → ℝ) :=
  let K := localJetSize (p 1) (p 2) (p 3) (p 4)
  3*|f| *K^4+3*|a| *K^5+polynomialAbsMass (diagonalFieldPolynomial f a
    (diagonalJet (p 1) (p 2) (p 3) (p 4)))

def readBondTaylorBudget (p : ℕ → ℝ) :=
  let K := localJetSize (p 1) (p 2) (p 3) (p 4)
  3*K^6+polynomialAbsMass (diagonalExchangePolynomial
    (diagonalJet (p 1) (p 2) (p 3) (p 4)))

theorem readSiteTaylor_error (hd : 5 ≤ d) (μ s : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (r : ℕ) (g : Field d N) (x : Site d N) :
    let v := fun y => localAngleCorrection μ t r y g
    let f := longitudinal g s x
    let a := transverse g s x
    let p := fun j => blockReadJet j μ r g s x
    |-t*longitudinal g (siteLift v x s) x-readSiteTaylor t f a p| ≤ t^5*readSiteTaylorBudget f a p := by
  intro v f a p
  let q := quarticAngleValue t (p 1) (p 2) (p 3) (p 4)
  have hq : v x s=q := localAngleCorrection_eq_readJet hd .. 
  have expand : longitudinal g (siteLift v x s) x=f*cos q+a*sin q := by
    simp only [siteLift,hq,f,a,longitudinal,transverse,cos_add,sin_add];ring
  rw [expand]
  simpa only [diagonalTaylor4_field_explicit,readSiteTaylor,readSiteTaylorBudget,q] using
    diagonalField_error f a (p 1) (p 2) (p 3) (p 4) ht ht₁

theorem readBondTaylor_error (hd : 5 ≤ d) (μ s : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (r : ℕ) (g : Field d N) (e : PinnedEdgeSlot d N) (he : ActivePinnedSlot e) :
    let v := fun y => localAngleCorrection μ t r y g
    let p := fun j => pinnedGradient (blockReadJet j μ r g s) e
    |transformedBond (siteLift v e.1) (otherLift v e) s s-readBondTaylor t p| ≤ t^5*readBondTaylorBudget p := by
  intro v p
  let h : AngularJet d N := ⟨blockReadJet 1 μ r g s,blockReadJet 2 μ r g s,blockReadJet 3 μ r g s⟩
  let z := blockReadJet 4 μ r g s
  have hc : (fun y => v y s) = quarticAngleAt t h z := funext (fun _ => localAngleCorrection_eq_readJet hd ..)
  have hdiff : siteLift v e.1 s-otherLift v e s=pinnedGradient (fun y => v y s) e := by
    rcases e with ⟨x,i,b⟩
    cases b <;> simp_all [siteLift,otherLift,pinnedGradient,edgeNext,ActivePinnedSlot]
  simp only [transformedBond,hdiff,hc,quartic_pinnedGradient]
  simpa only [diagonalTaylor4_exchange_explicit,readBondTaylor,readBondTaylorBudget,p,h,z] using
    diagonalExchange_error (p 1) (p 2) (p 3) (p 4) ht ht₁

/-- The actual microscopic field and exchange-energy sums use every read jet
on the same realization. The deterministic error estimate holds for each
angle, each block, and each allocation of active pinned-edge slots. -/
theorem readDiagonalBlockTaylor_error (hd : 5 ≤ d) (μ s : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (r : ℕ) (g : Field d N) (P : Finset (Site d N)) (edges : Finset (PinnedEdgeSlot d N))
    (he : ∀ e ∈ edges, ActivePinnedSlot e) :
    let v := fun y => localAngleCorrection μ t r y g
    let f := longitudinal g s
    let a := transverse g s
    let p := fun (x : Site d N) j => blockReadJet j μ r g s x
    let b := fun (e : PinnedEdgeSlot d N) j => pinnedGradient (blockReadJet j μ r g s) e
    |((∑ e ∈ edges, transformedBond (siteLift v e.1) (otherLift v e) s s)
      + ∑ x ∈ P,-t*longitudinal g (siteLift v x s) x)
      - ((∑ e ∈ edges, readBondTaylor t (b e))+∑ x ∈ P, readSiteTaylor t (f x) (a x) (p x))|
      ≤ t^5*((∑ e ∈ edges, readBondTaylorBudget (b e))+∑ x ∈ P,readSiteTaylorBudget (f x) (a x) (p x)) := by
  intro v f a p b
  rw [add_sub_add_comm,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,mul_add,Finset.mul_sum,Finset.mul_sum]
  apply (abs_add_le ..).trans
  exact add_le_add ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun e hE =>
    readBondTaylor_error hd μ s ht ht₁ r g e (he e hE)))
    ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun x _ =>
    readSiteTaylor_error hd μ s ht ht₁ r g x))

end
end RFHeisenberg
