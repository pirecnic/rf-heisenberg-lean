import RFHeisenberg.ThirdSlopeMoments

/-! Third coefficients of the actual finite-box conductances and the point
source. The endpoint coefficients are evaluated on the same field sample. -/
namespace RFHeisenberg
open Polynomial Matrix
noncomputable section
variable {d N : ℕ}

private theorem triple_third (A U V : FourthJetRing)
    {u v b c m n : ℝ}
    (hU : jetCoefficient 0 U=1 ∧ jetCoefficient 1 U=u ∧ jetCoefficient 2 U=b ∧ jetCoefficient 3 U=m)
    (hV : jetCoefficient 0 V=1 ∧ jetCoefficient 1 V=v ∧ jetCoefficient 2 V=c ∧ jetCoefficient 3 V=n) :
    jetCoefficient 3 (A*U*V) =
      jetCoefficient 3 A + jetCoefficient 2 A*(u+v) +
      jetCoefficient 1 A*(b+c+u*v) + jetCoefficient 0 A*(m+n+b*v+u*c) := by
  obtain ⟨u0,u1,u2,u3⟩ := hU
  obtain ⟨v0,v1,v2,v3⟩ := hV
  have H (k : ℕ) (hk : k<5) (a b : FourthJetRing) := (jetCoefficient_mul hk a b).trans
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => jetCoefficient i a * jetCoefficient j b) k)
  simp only [H 3 (by decide),Finset.sum_range_succ,Finset.sum_range_zero,
    Nat.reduceSub,H 2 (by decide),H 1 (by decide),H 0 (by decide),u0,u1,u2,u3,v0,v1,v2,v3]
  ring

private theorem trig_coefficients (p : ℝ[X]) (h0 : p.coeff 0=0) :
    (torqueCos p).coeff 0=1 ∧ (torqueCos p).coeff 1=0 ∧
    (torqueCos p).coeff 2= -(p.coeff 1)^2/2 ∧ (torqueCos p).coeff 3= -(p.coeff 1*p.coeff 2) ∧
    (torqueSin p).coeff 0=0 ∧ (torqueSin p).coeff 1=p.coeff 1 ∧
    (torqueSin p).coeff 2=p.coeff 2 ∧ (torqueSin p).coeff 3=p.coeff 3-(p.coeff 1)^3/6 := by
  have H (k : ℕ) (a b : ℝ[X]) := (coeff_mul a b k).trans
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.coeff i*b.coeff j) k)
  simp [torqueCos,torqueSin,pow_succ,coeff_one,H,Finset.sum_range_succ,h0]
  all_goals ring_nf <;> simp

private theorem multiplier_third (g : Field d N) (μ s : ℝ) (x : Site d N) :
    let U := physicalAngleMultiplier g μ s x
    jetCoefficient 0 U=1 ∧ jetCoefficient 1 U=firstAngleSlope g μ s x ∧
    jetCoefficient 2 U=secondAngleSlope g μ s x ∧ jetCoefficient 3 U=thirdAngleSlope g μ s x := by
  dsimp only
  have H : physicalAngleMultiplier g μ s x = jet4 (1+physicalAngularDifferential (fun _ => g) id μ s x) := by
    simp [physicalAngleMultiplier]
  simp only [H,jetCoefficient_mk _ (by decide : 0<5),jetCoefficient_mk _ (by decide : 1<5),
    jetCoefficient_mk _ (by decide : 2<5),jetCoefficient_mk _ (by decide : 3<5)]
  simp [physicalAngularDifferential,jetPolynomial,coeff_one,coeff_monomial,firstAngleSlope,secondAngleSlope,thirdAngleSlope]

private theorem exterior_third (g : Field d N) (μ s : ℝ) (e : PinnedEdgeSlot d N) :
    let U := if e.2.2 then (nextSite e.1 e.2.1).elim 1 (physicalAngleMultiplier g μ s) else 1
    jetCoefficient 0 U=1 ∧ jetCoefficient 1 U=exteriorSlope (firstAngleSlope g μ s) e ∧
    jetCoefficient 2 U=exteriorSlope (secondAngleSlope g μ s) e ∧
    jetCoefficient 3 U=exteriorSlope (thirdAngleSlope g μ s) e := by
  have hj (k : ℕ) (hk : k<5) : jetCoefficient k 1 = (1:ℝ[X]).coeff k := by
    rw [←map_one jet4,jetCoefficient_mk _ hk]
  cases he : e.2.2 <;> cases hn : nextSite e.1 e.2.1 <;>
    simp [he,hn,exteriorSlope,hj _ (by decide : 0<5),hj _ (by decide : 1<5),
      hj _ (by decide : 2<5),hj _ (by decide : 3<5),coeff_one,multiplier_third]

private theorem value_coefficients (g : Field d N) (μ s : ℝ) (x : Site d N) :
    let p := physicalUncenteredPolynomial g μ s x
    let h := pinnedAngularJet g μ s
    p.coeff 0=0 ∧ p.coeff 1=h.first x ∧ p.coeff 2=h.second x ∧ p.coeff 3=h.third x := by
  simp [physicalUncenteredPolynomial,quarticAnglePolynomial,jetPolynomial,coeff_monomial]

theorem physical_edge_insertion_three (g : Field d N) (μ s : ℝ) (e : PinnedEdgeSlot d N) :
    let h := pinnedAngularJet g μ s
    let u := firstAngleSlope g μ s
    let v := secondAngleSlope g μ s
    let w := thirdAngleSlope g μ s
    physicalInsertionCoefficient g μ s 3 (.inl e) =
      -(pinnedGradient h.first e*pinnedGradient h.second e) -
      ((pinnedGradient h.first e)^2/2)*(u e.1+exteriorSlope u e) +
      (w e.1+exteriorSlope w e+v e.1*exteriorSlope u e+u e.1*exteriorSlope v e) := by
  let p := physicalUncenteredPolynomial g μ s
  let b := polynomialLinear (pinnedIncidence d N) p e
  have hb : b.coeff 0=0 := by
    simp [b,polynomialLinear,finset_sum_coeff,p,fun x => (value_coefficients g μ s x).1]
  have h1 : b.coeff 1=pinnedGradient (pinnedAngularJet g μ s).first e := by
    simp only [b,polynomialLinear,finset_sum_coeff,coeff_C_mul,p,fun x => (value_coefficients g μ s x).2.1]
    rw [← pinnedIncidence_mulVec];rfl
  have h2 : b.coeff 2=pinnedGradient (pinnedAngularJet g μ s).second e := by
    simp only [b,polynomialLinear,finset_sum_coeff,coeff_C_mul,p,fun x => (value_coefficients g μ s x).2.2.1]
    rw [← pinnedIncidence_mulVec];rfl
  obtain ⟨c0,c1,c2,c3,_⟩ := trig_coefficients b hb
  dsimp only
  change jetCoefficient 3 (jet4 (torqueCos b)*_*_) = _
  rw [triple_third _ _ _ (multiplier_third ..) (exterior_third ..)]
  simp only [jetCoefficient_mk _ (by decide : 0<5),jetCoefficient_mk _ (by decide : 1<5),
    jetCoefficient_mk _ (by decide : 2<5),jetCoefficient_mk _ (by decide : 3<5),c0,c1,c2,c3,h1,h2]
  ring

theorem physical_mass_insertion_three (g : Field d N) (μ s : ℝ) (x : Site d N) :
    let h := pinnedAngularJet g μ s
    physicalInsertionCoefficient g μ s 3 (.inr x) = thirdAngleSlope g μ s x -
      h.first x*h.second x - ((h.first x)^2/2)*firstAngleSlope g μ s x := by
  let p := physicalUncenteredPolynomial g μ s x
  obtain ⟨q0,q1,q2,_⟩ := value_coefficients g μ s x
  obtain ⟨c0,c1,c2,c3,_⟩ := trig_coefficients p q0
  have h0 (k : ℕ) (hk : k<5) : jetCoefficient k 1=(1:ℝ[X]).coeff k := by
    rw [←map_one jet4,jetCoefficient_mk _ hk]
  have hunit : jetCoefficient 0 1=1 ∧ jetCoefficient 1 1=0 ∧ jetCoefficient 2 1=0 ∧ jetCoefficient 3 1=0 := by
    simp [h0 _ (by decide : 0<5),h0 _ (by decide : 1<5),h0 _ (by decide : 2<5),h0 _ (by decide : 3<5),coeff_one]
  have h := triple_third (jet4 (torqueCos p)) _ 1 (multiplier_third g μ s x) hunit
  rw [mul_one,mul_comm] at h
  dsimp only
  change jetCoefficient 3 (_ * jet4 (torqueCos p)) = _
  rw [h]
  change p.coeff 1=_ at q1
  change p.coeff 2=_ at q2
  simp only [jetCoefficient_mk _ (by decide : 0<5),jetCoefficient_mk _ (by decide : 1<5),
    jetCoefficient_mk _ (by decide : 2<5),jetCoefficient_mk _ (by decide : 3<5),c0,c1,c2,c3,q1,q2]
  ring

theorem physical_end_three (g : Field d N) (μ s : ℝ) (z x : Site d N) (k : Fin 2) :
    let h := pinnedAngularJet g μ s
    let u := firstAngleSlope g μ s
    let v := secondAngleSlope g μ s
    let w := thirdAngleSlope g μ s
    let a := if k=0 then -Real.sin s else Real.cos s
    let f := if k=0 then Real.cos s else Real.sin s
    jetCoefficient 3 (jetResponseEnds g μ s z x k) =
      (-(a*(h.first z*h.second z))-f*(h.third z-(h.first z)^3/6)) +
      (-(a*((h.first z)^2/2))-f*h.second z)*(u x+u z) -
      (f*h.first z)*(v x+v z+u x*u z) + a*(w x+w z+v x*u z+u x*v z) := by
  let p := physicalUncenteredPolynomial g μ s z
  let a := if k=0 then -Real.sin s else Real.cos s
  let f := if k=0 then Real.cos s else Real.sin s
  obtain ⟨q0,q1,q2,q3⟩ := value_coefficients g μ s z
  obtain ⟨c0,c1,c2,c3,s0,s1,s2,s3⟩ := trig_coefficients p q0
  let src := C a*torqueCos p-C f*torqueSin p
  have he (i : ℕ) (hi : i<5) : jetCoefficient i (jet4 src)=
      a*(torqueCos p).coeff i-f*(torqueSin p).coeff i := by
    rw [jetCoefficient_mk _ hi]
    simp only [src,coeff_sub,coeff_C_mul]
  dsimp only
  change jetCoefficient 3 (jet4 src*_*_)=_
  rw [triple_third _ _ _ (multiplier_third ..) (multiplier_third ..)]
  change p.coeff 1=_ at q1
  change p.coeff 2=_ at q2
  change p.coeff 3=_ at q3
  simp only [he _ (by decide : 0<5),he _ (by decide : 1<5),he _ (by decide : 2<5),
    he _ (by decide : 3<5),c0,c1,c2,c3,s0,s1,s2,s3,q1,q2,q3]
  dsimp only [a,f]
  ring

end
end RFHeisenberg
