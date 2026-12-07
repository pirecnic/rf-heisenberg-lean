import RFHeisenberg.EndpointPrimitives

/-! Common rotations of both physical bond endpoints preserve their circular
mean, signed current and quadratic remainder. Normalizing each endpoint
primitive by its circular mean also fixes its translation constant. -/
namespace RFHeisenberg
open Real Function MeasureTheory
noncomputable section

theorem endpointMean_translate (f : ℝ → ℝ) (hf : Periodic f endpointPeriod) (q : ℝ) :
    endpointMean (fun s => f (s+q)) = endpointMean f := by
  unfold endpointMean
  rw [intervalIntegral.integral_comp_add_right]
  congr 1
  simpa only [zero_add,add_comm endpointPeriod q] using hf.intervalIntegral_add_eq q 0

private theorem endpointMean_constant (c : ℝ) : endpointMean (fun _ => c)=c := by
  have hp : 0<endpointPeriod := by unfold endpointPeriod; positivity
  simp only [endpointMean,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp

/-- Two circularly normalized primitives of the same continuous derivative
agree, including their additive constants. -/
theorem normalized_primitive_unique {f h D : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (D s) s) (hh : ∀ s, HasDerivAt h (D s) s)
    (hfm : endpointMean f=0) (hhm : endpointMean h=0) : f=h := by
  have hdiff (s) : HasDerivAt (fun x => f x-h x) 0 s := by simpa using (hf s).sub (hh s)
  have hconst (s : ℝ) : f s-h s=f 0-h 0 := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=s) (f':=fun _ => (0:ℝ))
      (fun y _ => hdiff y) intervalIntegrable_const
    exact sub_eq_zero.mp (by simpa using hi.symm : (f s-h s)-(f 0-h 0)=0)
  have hfC := continuous_iff_continuousAt.mpr (fun s => (hf s).continuousAt)
  have hhC := continuous_iff_continuousAt.mpr (fun s => (hh s).continuousAt)
  have hm : endpointMean (fun s => f s-h s)=0 := by
    simp only [endpointMean] at hfm hhm ⊢
    rw [intervalIntegral.integral_sub (hfC.intervalIntegrable ..) (hhC.intervalIntegrable ..),sub_div,hfm,hhm,sub_self]
  rw [funext hconst,endpointMean_constant] at hm
  exact funext fun s => sub_eq_zero.mp ((hconst s).trans hm)

private theorem translated_bond {T S U V : ℝ → ℝ} {q : ℝ}
    (hT : ∀ s, U (s+q)=T s+q) (hS : ∀ s, V (s+q)=S s+q) (s u : ℝ) :
    transformedBond U V (s+q) (u+q)=transformedBond T S s u := by
  simp [transformedBond,hT,hS]

/-- The physical bond remainder is exactly covariant using shortest lifts
translated by a common real angle. This uses no derivatives of the current. -/
theorem bondRemainder_translate {T S D U V E : ℝ → ℝ} {q : ℝ}
    (hT : ∀ s, U (s+q)=T s+q) (hS : ∀ s, V (s+q)=S s+q) (hD : ∀ s, E (s+q)=D s) (s u : ℝ) :
    bondRemainder U V E (s+q) (u+q)=bondRemainder T S D s u := by
  simp only [bondRemainder,translated_bond hT hS,bondPrimitive]
  rw [←intervalIntegral.integral_comp_add_right]
  simp only [hT,hS,hD,add_sub_add_right_eq_sub]

/-- The four absolute components occurring in a bond's normal form transform
at the two actual translated endpoints. -/
theorem endpoint_primitives_translate (T S D K U V E L : ℝ → ℝ) (q : ℝ)
    (ht : ∀ s, HasDerivAt T (D s) s) (hs : ∀ s, HasDerivAt S (K s) s) (hd : Continuous D)
    (hu : ∀ s, HasDerivAt U (E s) s) (hv : ∀ s, HasDerivAt V (L s) s) (he : Continuous E)
    (htp : ∀ s, T (s+endpointPeriod)=T s+endpointPeriod)
    (hsp : ∀ s, S (s+endpointPeriod)=S s+endpointPeriod)
    (hup : ∀ s, U (s+endpointPeriod)=U s+endpointPeriod)
    (hvp : ∀ s, V (s+endpointPeriod)=V s+endpointPeriod)
    (hT : ∀ s, U (s+q)=T s+q) (hS : ∀ s, V (s+q)=S s+q) (hD : ∀ s, E (s+q)=D s) :
    endpointBondMean U V=endpointBondMean T S ∧ endpointFlux U V E=endpointFlux T S D ∧
      (∀ s, leftEndpointPrimitive U V E (s+q)=leftEndpointPrimitive T S D s) ∧
      ∀ s, rightEndpointPrimitive U V E (s+q)=rightEndpointPrimitive T S D s := by
  have H := endpoint_primitives_spec T S D K ht hs hd htp hsp
  have H' := endpoint_primitives_spec U V E L hu hv he hup hvp
  have hb : Periodic (fun s => transformedBond U V s s) endpointPeriod := by
    intro s; simp [transformedBond,hup,hvp]
  have heper : Periodic E endpointPeriod := by
    intro s
    have hu' : HasDerivAt (fun z => U (z+endpointPeriod)) (E (s+endpointPeriod)) s := by
      simpa only [Function.comp_def,mul_one] using (hu (s+endpointPeriod)).comp s ((hasDerivAt_id s).add_const endpointPeriod)
    rw [funext hup] at hu'
    exact hu'.unique ((hu s).add_const endpointPeriod)
  have hfp : Periodic (endpointSlope U V E) endpointPeriod := by
    intro s; simp [endpointSlope,heper s,hup,hvp]
  have hm : endpointBondMean U V=endpointBondMean T S := by
    unfold endpointBondMean
    rw [←endpointMean_translate _ hb q]
    simp only [translated_bond hT hS]
  have hflux : endpointFlux U V E=endpointFlux T S D := by
    unfold endpointFlux
    rw [←endpointMean_translate _ hfp q]
    simp [endpointSlope,hD,hT,hS];rfl
  let P := leftEndpointPrimitive U V E
  let p := leftEndpointPrimitive T S D
  have hmP : endpointMean (fun s => P (s+q))=0 := (endpointMean_translate P H'.1 q).trans H'.2.2.1
  have hz (s) : HasDerivAt (fun z => P (z+q)) (endpointSlope T S D s-endpointFlux T S D) s := by
    have hh := (H'.2.2.2.2.1 (s+q)).comp s ((hasDerivAt_id s).add_const q)
    simpa [P,Function.comp_def,endpointSlope,hflux,hD,hT,hS] using hh
  have hP := normalized_primitive_unique hz H.2.2.2.2.1 hmP H.2.2.1
  refine ⟨hm,hflux,congrFun hP,?_⟩
  intro s
  simp only [rightEndpointPrimitive,translated_bond hT hS,hm,show leftEndpointPrimitive U V E (s+q)=
    leftEndpointPrimitive T S D s from congrFun hP s]

/-- Four-axis normalization is unchanged if the two raw functions differ by
a locally prescribed integer number of quarter turns. -/
theorem four_axis_sum_translate (f h : ℝ → ℝ) (hp : Periodic h endpointPeriod)
    (k : ℕ) (he : ∀ s, h (s+k*(π/2))=f s) :
    (∑ i : Fin 4, h (i.val*(π/2)))=∑ i : Fin 4, f (i.val*(π/2)) := by
  let q := π/2
  have one (s : ℝ) : (∑ i : Fin 4, h (s+q+i.val*q))=∑ i : Fin 4, h (s+i.val*q) := by
    have h3 : s+q+3*q=s+endpointPeriod := by dsimp [q,endpointPeriod];ring
    simp only [Fin.sum_univ_four,Fin.val_zero,zero_mul,add_zero]
    norm_num
    rw [show s+q+q=s+2*q by ring,show s+q+2*q=s+3*q by ring,h3,hp s]
    ring
  have many (n : ℕ) (s : ℝ) : (∑ i : Fin 4, h (s+n*q+i.val*q))=∑ i : Fin 4, h (s+i.val*q) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,show s+((n:ℝ)+1)*q=(s+n*q)+q by ring,one,ih]
  calc
    _ = ∑ i : Fin 4, h ((k:ℝ)*q+i.val*q) := by simpa using (many k 0).symm
    _ = _ := Finset.sum_congr rfl (fun i _ => by rw [add_comm];exact he (i.val*q))

/-- The classical angular distance used to select a principal representative
cannot change the value of a function of period `2π`. -/
theorem circle_periodic_rep {f : ℝ → ℝ} (hp : Periodic f endpointPeriod) {s u : ℝ}
    (h : (s:Angle)=(u:Angle)) : f s=f u := by
  obtain ⟨m,hm⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  have hh : s=u+(m:ℝ)*endpointPeriod := by unfold endpointPeriod;linarith only [hm]
  rw [hh,hp.int_mul m u]

end
end RFHeisenberg
