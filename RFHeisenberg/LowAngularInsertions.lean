import RFHeisenberg.PhysicalResponseDerivative

/-! # Local coefficients of the third response sensitivity

Every insertion entering the third-response derivative is described in
terms of the first two physical angle responses at the ends of one bond.
-/
namespace RFHeisenberg
open Polynomial Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

private theorem jc_mul_one (a b : FourthJetRing) : jetCoefficient 1 (a*b) =
    jetCoefficient 0 a*jetCoefficient 1 b + jetCoefficient 1 a*jetCoefficient 0 b := by
  rw [jetCoefficient_mul (by decide : 1<5),Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => jetCoefficient i a*jetCoefficient j b)]
  simp [Finset.sum_range_succ]

private theorem jc_mul_two (a b : FourthJetRing) : jetCoefficient 2 (a*b) =
    jetCoefficient 0 a*jetCoefficient 2 b + jetCoefficient 1 a*jetCoefficient 1 b +
      jetCoefficient 2 a*jetCoefficient 0 b := by
  rw [jetCoefficient_mul (by decide : 2<5),Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => jetCoefficient i a*jetCoefficient j b)]
  simp [Finset.sum_range_succ]

private theorem quartic_coeff012 (h : AngularJet d N) (q : Site d N → ℝ) (x : Site d N) :
    let P := quarticAnglePolynomial h q x
    P.coeff 0=0 ∧ P.coeff 1=h.first x ∧ P.coeff 2=h.second x := by
  simp [quarticAnglePolynomial,jetPolynomial,coeff_monomial]

def firstAngleSlope (g : Field d N) (μ s : ℝ) (x : Site d N) :=
  deriv (fun r => (pinnedAngularJet g μ r).first x) s
def secondAngleSlope (g : Field d N) (μ s : ℝ) (x : Site d N) :=
  deriv (fun r => (pinnedAngularJet g μ r).second x) s

private theorem multiplier_coeffs (g : Field d N) (μ s : ℝ) (x : Site d N) :
    let u := physicalAngleMultiplier g μ s x
    jetCoefficient 0 u=1 ∧ jetCoefficient 1 u=firstAngleSlope g μ s x ∧
      jetCoefficient 2 u=secondAngleSlope g μ s x := by
  dsimp only
  have h : physicalAngleMultiplier g μ s x =
      jet4 (1+physicalAngularDifferential (fun _ => g) id μ s x) := by simp [physicalAngleMultiplier]
  simp only [h,jetCoefficient_mk _ (by decide : 0<5),jetCoefficient_mk _ (by decide : 1<5),
    jetCoefficient_mk _ (by decide : 2<5),physicalAngularDifferential,id_eq,firstAngleSlope,secondAngleSlope]
  simp [jetPolynomial,coeff_monomial,coeff_one]

private theorem trig_coeffs (P : ℝ[X]) (h0 : P.coeff 0=0) :
    (torqueCos P).coeff 0=1 ∧ (torqueCos P).coeff 1=0 ∧ (torqueCos P).coeff 2= -(P.coeff 1)^2/2 ∧
    (torqueSin P).coeff 0=0 ∧ (torqueSin P).coeff 1=P.coeff 1 ∧ (torqueSin P).coeff 2=P.coeff 2 := by
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr h0
  have h₁ : P.coeff 1=q.coeff 0 := by rw [hq,show 1=0+1 by decide,coeff_X_mul]
  have hc : P^2=X^2*q^2 := by rw [hq,mul_pow]
  have hs : P^3=X^3*q^3 := by rw [hq,mul_pow]
  have hz (i : ℕ) (hi : i<3) : (P^3).coeff i=0 := (X_pow_dvd_iff.mp ⟨q^3,hs⟩) i hi
  have hz' (i : ℕ) (hi : i<2) : (P^2).coeff i=0 := (X_pow_dvd_iff.mp ⟨q^2,hc⟩) i hi
  have h₂ : (P^2).coeff 2=(P.coeff 1)^2 := by
    rw [hc,h₁,show (2:ℕ)=0+2 by decide,coeff_X_pow_mul,pow_two,mul_coeff_zero]
    ring
  simp [torqueCos,torqueSin,coeff_C_mul,coeff_one,hz _ (by decide : 0<3),hz _ (by decide : 1<3),
    hz _ (by decide : 2<3),hz' _ (by decide : 0<2),hz' _ (by decide : 1<2),h₂,h0] <;> ring

def exteriorSlope (slope : Site d N → ℝ) (e : PinnedEdgeSlot d N) : ℝ :=
  if e.2.2 then (nextSite e.1 e.2.1).elim 0 slope else 0

private theorem exterior_multiplier_coeffs (g : Field d N) (μ s : ℝ) (e : PinnedEdgeSlot d N) :
    let u := physicalAngleMultiplier g μ s
    let v := if e.2.2 then (nextSite e.1 e.2.1).elim 1 u else 1
    jetCoefficient 0 v=1 ∧ jetCoefficient 1 v=exteriorSlope (firstAngleSlope g μ s) e ∧
      jetCoefficient 2 v=exteriorSlope (secondAngleSlope g μ s) e := by
  have hc (i : ℕ) (hi : i<5) : jetCoefficient i 1=(1:ℝ[X]).coeff i := by rw [← map_one jet4,jetCoefficient_mk _ hi]
  cases he : e.2.2 <;> cases hn : nextSite e.1 e.2.1 <;>
    simp [he,hn,exteriorSlope,hc _ (by decide : 0<5),hc _ (by decide : 1<5),hc _ (by decide : 2<5),
      coeff_one,multiplier_coeffs]

theorem physical_edge_insertions_low (g : Field d N) (μ s : ℝ) (e : PinnedEdgeSlot d N) :
    let h := pinnedAngularJet g μ s
    let u := firstAngleSlope g μ s
    let v := secondAngleSlope g μ s
    physicalInsertionCoefficient g μ s 1 (.inl e) = u e.1+exteriorSlope u e ∧
    physicalInsertionCoefficient g μ s 2 (.inl e) =
      v e.1+exteriorSlope v e+u e.1*exteriorSlope u e-(pinnedGradient h.first e)^2/2 := by
  let P := physicalUncenteredPolynomial g μ s
  let b := polynomialLinear (pinnedIncidence d N) P e
  let H := pinnedAngularJet g μ s
  have h0 (x) : (P x).coeff 0=0 := (quartic_coeff012 ..).1
  have h1 (x) : (P x).coeff 1=H.first x := (quartic_coeff012 ..).2.1
  have bz : b.coeff 0=0 := by simp [b,polynomialLinear,finset_sum_coeff,h0]
  have bu : b.coeff 1=pinnedGradient H.first e := by
    simp only [b,polynomialLinear,finset_sum_coeff,coeff_C_mul,h1]
    rw [← pinnedIncidence_mulVec];rfl
  obtain ⟨hz,hb,hc,_⟩ := trig_coeffs b bz
  obtain ⟨u₀,u₁,u₂⟩ := multiplier_coeffs g μ s e.1
  obtain ⟨v₀,v₁,v₂⟩ := exterior_multiplier_coeffs g μ s e
  dsimp only [physicalInsertionCoefficient,physicalEdgeInsertion,algebraConductance,Sum.elim_inl]
  change jetCoefficient 1 ((jet4 (torqueCos b)*_)*_) = _ ∧ jetCoefficient 2 ((jet4 (torqueCos b)*_)*_) = _
  have j0 (a t : FourthJetRing) : jetCoefficient 0 (a*t)=jetCoefficient 0 a*jetCoefficient 0 t := by
    simp [jetCoefficient_zero]
  simp only [jc_mul_one,jc_mul_two,j0,u₀,u₁,u₂,v₀,v₁,v₂,
    jetCoefficient_mk _ (by decide : 0<5),jetCoefficient_mk _ (by decide : 1<5),
    jetCoefficient_mk _ (by decide : 2<5),hz,hb,hc,bu,zero_mul,one_mul,mul_one,zero_add,add_zero]
  change _ ∧ _ = _-(pinnedGradient H.first e)^2/2
  constructor <;> ring

theorem physical_mass_insertions_low (g : Field d N) (μ s : ℝ) (x : Site d N) :
    let h := pinnedAngularJet g μ s
    physicalInsertionCoefficient g μ s 1 (.inr x) = firstAngleSlope g μ s x ∧
    physicalInsertionCoefficient g μ s 2 (.inr x) = secondAngleSlope g μ s x-(h.first x)^2/2 := by
  let p := physicalUncenteredPolynomial g μ s x
  obtain ⟨hp,h₁,h₂⟩ := quartic_coeff012 (pinnedAngularJet g μ s) (uncenteredAngularFourth g μ s) x
  change p.coeff 0=0 at hp
  change p.coeff 1=_ at h₁
  obtain ⟨hz,hb,hc,_⟩ := trig_coeffs p hp
  obtain ⟨u₀,u₁,u₂⟩ := multiplier_coeffs g μ s x
  change jetCoefficient 1 (_ * jet4 (torqueCos p)) = _ ∧ jetCoefficient 2 (_ * jet4 (torqueCos p)) = _
  simp only [jc_mul_one,jc_mul_two,jetCoefficient_mk _ (by decide : 0<5),
    jetCoefficient_mk _ (by decide : 1<5),jetCoefficient_mk _ (by decide : 2<5),
    u₀,u₁,u₂,hz,hb,hc,h₁,one_mul,mul_one,mul_zero,add_zero,zero_add]
  simp [sub_eq_add_neg,neg_div,add_comm]

/-- Expanding both ends of the actual point source. Here H₁ and H₂
are computed from the same field as the angular derivatives of the two
multipliers; the equality holds sample by sample. -/
theorem physical_response_ends_low (g : Field d N) (μ s : ℝ) (z x : Site d N) (k : Fin 2) :
    let h := pinnedAngularJet g μ s
    let u := firstAngleSlope g μ s
    let v := secondAngleSlope g μ s
    let a := if k=0 then -Real.sin s else Real.cos s
    let f := if k=0 then Real.cos s else Real.sin s
    let E := fun n => jetCoefficient n (jetResponseEnds g μ s z x k)
    E 0 = a ∧ E 1 = a*(u x+u z)-f*h.first z ∧
      E 2 = a*(v x+v z+u x*u z-(h.first z)^2/2)-f*(h.first z*(u x+u z)+h.second z) := by
  let p := physicalUncenteredPolynomial g μ s z
  let a := if k=0 then -Real.sin s else Real.cos s
  let f := if k=0 then Real.cos s else Real.sin s
  let h := pinnedAngularJet g μ s
  obtain ⟨hp,h₁,h₂⟩ := quartic_coeff012 h (uncenteredAngularFourth g μ s) z
  change p.coeff 0=0 at hp
  change p.coeff 1=h.first z at h₁
  change p.coeff 2=h.second z at h₂
  obtain ⟨c₀,c₁,c₂,s₀,s₁,s₂⟩ := trig_coeffs p hp
  obtain ⟨ux₀,ux₁,ux₂⟩ := multiplier_coeffs g μ s x
  obtain ⟨uz₀,uz₁,uz₂⟩ := multiplier_coeffs g μ s z
  let source := C a*torqueCos p - C f*torqueSin p
  have sj (i : ℕ) (hi : i<5) : jetCoefficient i (jet4 source) =
      a*(torqueCos p).coeff i - f*(torqueSin p).coeff i := by
    simp only [jetCoefficient_mk _ hi,source,coeff_sub,coeff_C_mul]
  have j0 (a t : FourthJetRing) : jetCoefficient 0 (a*t)=jetCoefficient 0 a*jetCoefficient 0 t := by
    simp [jetCoefficient_zero]
  dsimp only
  change jetCoefficient 0 (jet4 source * _ * _) = a ∧ jetCoefficient 1 (jet4 source * _ * _) = _ ∧
    jetCoefficient 2 (jet4 source * _ * _) = _
  simp only [jc_mul_two,jc_mul_one,j0,ux₀,ux₁,ux₂,uz₀,uz₁,uz₂,sj _ (by decide : 0<5),
    sj _ (by decide : 1<5),sj _ (by decide : 2<5),c₀,c₁,c₂,s₀,s₁,s₂,h₁,h₂,
    mul_zero,zero_mul,sub_zero,mul_one,one_mul,zero_sub]
  dsimp only [a,f,h]
  exact ⟨True.intro,by ring,by ring⟩

end
end RFHeisenberg
