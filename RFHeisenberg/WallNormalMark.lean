import RFHeisenberg.WallBlockCharges

/-! A charge on the sites and bonds owned by one physical wall block. The
site allowance comes from the angular torque and the bond allowance includes
both the squared residual flux and all incident face charges. -/
namespace RFHeisenberg.Collar
open Real Wall MeasureTheory KilledWalk
noncomputable section
variable {d N : ℕ}

private theorem sum_pair_moment (q : ℕ) (hq : 0<q) (f h : Field d N → ℝ)
    (hf : Continuous f) (hh : Continuous h) (hf₀ : ∀ g, 0≤f g) (hh₀ : ∀ g, 0≤h g)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hfI : (∫ g, (f g)^q ∂squareFieldLaw (Site d N) 1)≤a^q)
    (hhI : (∫ g, (h g)^q ∂squareFieldLaw (Site d N) 1)≤b^q) :
    (∫ g, (f g+h g)^q ∂squareFieldLaw (Site d N) 1)≤(a+b)^q := by
  let X (i : Bool) := if i then f else h
  let B (i : Bool) := if i then a else b
  have H := moment_sum_le (squareFieldLaw (Site d N) 1) q hq X B
    (fun i => by cases i <;> assumption)
    (fun i g => by cases i <;> first | exact hf₀ g | exact hh₀ g)
    (fun i => by cases i <;> first
      | exact integrable_continuous_square (by norm_num) (hf.pow q)
      | exact integrable_continuous_square (by norm_num) (hh.pow q))
    (fun i => by cases i <;> assumption)
  simpa [X,B,Fintype.sum_bool] using H

private theorem site_error_scale_nonneg (N r : ℕ) {μ t : ℝ} (ht : 0≤t) :
    0≤siteTorqueErrorScale N r μ t := by
  unfold siteTorqueErrorScale; split <;> positivity

private theorem wall_edge_charge (d : ℕ) (hd : 5≤d) (q : ℕ) (hq : 0<q) {b : ℝ} (hb : 0≤b) :
    ∃ D : ℝ, 0≤D ∧ ∀ {N : ℕ} {t : ℝ}, 0<t → t≤1 → wallWidth t≤N →
      ∀ (e : PinnedEdgeSlot d N) (Y : Field d N → ℝ), Continuous Y →
      (∫ g, (Y g)^(2*q) ∂squareFieldLaw (Site d N) 1)≤b^q →
      let μ := wallMass t
      let r := wallReadRadius t
      let z := normalEdgeCharge μ t (edgeTolerance d) r e Y
      Continuous z ∧ (∀ g, 0≤z g) ∧
        (∫ g, (z g)^q ∂squareFieldLaw (Site d N) 1)≤(D*t^6)^q := by
  let η := edgeTolerance d
  have hη : 0<η := edgeTolerance_pos d
  obtain ⟨C,hC,HC⟩ := incidentFaceCharge_moment d hd hη q hq
  refine ⟨16*b/(4*η)+C,by positivity,?_⟩
  intro N t ht ht₁ hN e Y hY hI μ r z
  obtain ⟨hm,hm₁,hmN⟩ := wall_mass_window ht ht₁ hN
  let scale := localFluxScale μ t r
  let k := scale^2/(4*η)
  have hk : 0≤k := by dsimp [k];positivity
  let f (g : Field d N) := k*(Y g)^2
  let h := incidentFaceCharge μ η t r e
  have hc : Continuous f := continuous_const.mul (hY.pow 2)
  have he (g) : z g=f g+h g := by
    dsimp only [z,normalEdgeCharge,h,incidentFaceCharge,f,k,scale,η];ring
  have hf (g) : 0≤f g := mul_nonneg hk (sq_nonneg _)
  have hhi := incidentFaceCharge_continuous μ η t r e
  have hhi₀ := incidentFaceCharge_nonneg μ η t r e
  refine ⟨by simpa only [show z=(fun g => f g+h g) from funext he] using hc.add hhi,
    fun g => (he g).symm ▸ add_nonneg (hf g) (hhi₀ g),?_⟩
  have hfI : (∫ g, (f g)^q ∂squareFieldLaw (Site d N) 1)≤(k*b)^q := by
    simp only [f,mul_pow,←pow_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hI (pow_nonneg hk _)
  have hs₀ : 0≤scale := by dsimp [scale,localFluxScale,μ];positivity
  have hs : scale≤4*t^3 := (wall_local_error_scales ht ht₁ N).2
  have hcoef : k≤16*t^6/(4*η) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (pow_le_pow_left₀ hs₀ hs 2).trans_eq (by ring)
  simp_rw [he]
  apply (sum_pair_moment q hq f h hc hhi hf hhi₀ (mul_nonneg hk hb) (by positivity)
    hfI (HC hm hm₁ hmN r t e)).trans
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (16*t^6/(4*η))*b+C*t^6 := add_le_add_right (mul_le_mul_of_nonneg_right hcoef hb) _
    _ = _ := by ring

theorem lower_power_moment {q : ℕ} (hq : 0<q) (f : Field d N → ℝ) (hc : Continuous f)
    {B : ℝ} (hB : 0≤B) (H : (∫ g, (f g)^(2*q) ∂squareFieldLaw (Site d N) 1)≤B) :
    (∫ g, (f g)^q ∂squareFieldLaw (Site d N) 1)≤(1+B)^q := by
  let ν := squareFieldLaw (Site d N) 1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  have hs (g) : (f g)^q≤1+(f g)^(2*q) := by
    rw [Nat.mul_comm,pow_mul];nlinarith only [sq_nonneg ((f g)^q-1),sq_nonneg ((f g)^q)]
  have HH := integral_mono (μ:=ν) (integrable_continuous_square (by norm_num) (hc.pow q))
    (integrable_continuous_square (by norm_num) (continuous_const.add (hc.pow (2*q)))) hs
  rw [integral_add (integrable_const _) (integrable_continuous_square (by norm_num) (hc.pow (2*q)))] at HH
  have hconst : (∫ _g : Field d N, (1:ℝ) ∂ν)=1 := by simp
  rw [hconst] at HH
  exact (HH.trans (add_le_add_left H 1)).trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1≤1+B) hq)

/-- At the wall mass and width, each actual rectangular block admits a common
nonnegative local charge for both bounds and every label. Its normalized
q-th moment costs at most the q-th power of C times the square root of the
disorder ratio. The angle-independent random baseline is handled separately. -/
theorem wall_normal_mark (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (h₁ : δ≤1)
    (hsmall : 5*δ≤1/π^2) :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ q : ℕ, 0<q → ∃ D : ℝ, 0≤D ∧ ∀ {N : ℕ} {t : ℝ}
      (ht : 0<t) (ht₁ : t≤1) (hN : wallWidth t≤N) (_ : wallReadRadius t<wallWidth t),
      let hw := (wallWidth_bounds ht ht₁).1
      let owner := rectangularOwner (d:=d) hw hN
      let W := (wallWidth t:ℝ)^(d-2)
      ∃ Z : Seed.Cell d → Field d N → ℝ,
        (∀ v, Continuous (Z v)) ∧ (∀ v g, 0≤Z v g) ∧
        (∀ v g h, (∀ y∈rectMarkReads hw hN v 1, g y=h y) → Z v g=Z v h) ∧
        (∀ v, (∫ g, (Z v g)^q ∂squareFieldLaw (Site d N) 1)≤(D*t^(1/2:ℝ))^q) ∧
        ∀ g, (∀ x j, |g x j|≤1) → ∀ a v,
          c*rectCost a hw hN v-W*Z v g ≤ normalBlockEnergy owner v (wallMass t) t δ (wallReadRadius t) g a ∧
          normalBlockEnergy owner v (wallMass t) t δ (wallReadRadius t) g a ≤ C*rectCost a hw hN v+W*Z v g := by
  obtain ⟨c,C,hc,hC,HC⟩ := wall_block_clean_bounds d hd hδ.le
  refine ⟨c,C,hc,hC,?_⟩
  intro q hq
  obtain ⟨A,B,hA,hB,H⟩ := normal_block_bounds d hd hδ h₁ hsmall (q-1)
  have hn : 2*(q-1)+2=2*q := by omega
  obtain ⟨D,hD,HD⟩ := wall_edge_charge d hd q hq (by positivity : 0≤1+B)
  let K : ℝ := 2^d
  let L := K*((d:ℝ)*2)
  have hK : 0≤K := by dsimp [K];positivity
  have hL : 0≤L := by dsimp [L];positivity
  refine ⟨12*K*(1+A)+4*L*D,by positivity,?_⟩
  intro N t ht ht₁ hN hr hw owner W
  let μ := wallMass t
  let r := wallReadRadius t
  obtain ⟨hm,hm₁,hmN⟩ := wall_mass_window ht ht₁ hN
  obtain ⟨X,Y,hX,hY,HXY⟩ := H hm hm₁ hmN ht.le ht₁ r
  let scale := siteTorqueErrorScale N r μ t
  have hs₀ : 0≤scale := site_error_scale_nonneg N r ht.le
  let E e := normalEdgeCharge μ t (edgeTolerance d) r e (Y e)
  have hBq : B≤(1+B)^q := by
    apply (show B≤1+B by linarith).trans
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1≤1+B) hq
  have he (e : PinnedEdgeSlot d N) := HD ht ht₁ hN e (Y e) (hY e).1
    ((by simpa only [hn] using (hY e).2.2.2 : (∫ g, (Y e g)^(2*q) ∂squareFieldLaw (Site d N) 1)≤B).trans hBq)
  let S v := blockSites owner v
  let T v := blockSlots owner v
  let f v (g : Field d N) := (∑ x∈S v, scale*X x g)/W
  let h v (g : Field d N) := (∑ e∈T v, E e g)/W
  have hw' : 0<(wallWidth t:ℝ) := Nat.cast_pos.mpr hw
  have hW : 0<W := pow_pos hw' _
  have hf (v) : Continuous (f v) := (continuous_finset_sum _ (fun x _ => continuous_const.mul (hX x).1)).div_const W
  have hh (v) : Continuous (h v) := (continuous_finset_sum _ (fun e _ => (he e).1)).div_const W
  have hf₀ v g : 0≤f v g := div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg hs₀ ((hX x).2.1 g)) hW.le
  have hh₀ v g : 0≤h v g := div_nonneg (Finset.sum_nonneg fun e _ => (he e).2.1 g) hW.le
  refine ⟨fun v g => f v g+h v g,fun v => (hf v).add (hh v),
    fun v g => add_nonneg (hf₀ v g) (hh₀ v g),?_,?_,?_⟩
  · intro v g g' hread
    have get (x : Site d N) (hx : owner x=v) : ∀ y, responseRadius x y≤r+1 → g y=g' y := by
      intro y hy
      change rectOwner hw hN x=v at hx
      apply hread;rw [←hx]
      exact mem_rectMarkReads_of_responseRadius hw hN hy (by dsimp [r];omega)
    apply congrArg₂ (·+·)
    · apply congrArg (·/W);apply Finset.sum_congr rfl;intro x hx
      rw [(hX x).2.2.1 g g' (get x (Finset.mem_filter.mp hx).2)]
    · apply congrArg (·/W);apply Finset.sum_congr rfl;intro e he'
      have hy := get e.1 (Finset.mem_filter.mp he').2
      change _ + incidentFaceCharge μ (edgeTolerance d) t r e g = _ + incidentFaceCharge μ (edgeTolerance d) t r e g'
      rw [(hY e).2.2.1 g g' hy,incidentFaceCharge_reads _ _ _ _ _ _ _ hy]
  · intro v
    have hw₂ : t^2*(wallWidth t:ℝ)≤2 := by simpa [wallWidth] using (ceiling_wall_scale ht ht₁).2
    have hS : ((S v).card:ℝ) ≤ K*(wallWidth t:ℝ)^d := by
      have H' : ((S v).card:ℝ) ≤ (2*(wallWidth t:ℝ))^d := by exact_mod_cast rect_block_sites_card (d:=d) hw hN v
      simpa [K,mul_pow] using H'
    have hT : ((T v).card:ℝ) ≤ L*(wallWidth t:ℝ)^d := by
      have H' : ((T v).card:ℝ) ≤ (2*(wallWidth t:ℝ))^d*((d:ℝ)*2) := by
        exact_mod_cast rect_block_slots_card (d:=d) hw hN v
      apply H'.trans_eq;dsimp [L,K];rw [mul_pow];ring
    have Hf := wall_sum_moment (S v) q hq X (fun x => (hX x).1) (fun x => (hX x).2.1)
      (by positivity : 0≤1+A) (fun x => lower_power_moment hq (X x) (hX x).1 hA
        (by simpa only [hn] using (hX x).2.2.2)) hs₀ hw' hK ht hw₂ hS (by omega : 2≤d)
    have Hh := wall_sum_moment (T v) q hq E (fun e => (he e).1) (fun e => (he e).2.1)
      (by positivity : 0≤D*t^6) (fun e => (he e).2.2) zero_le_one hw' hL ht hw₂ hT (by omega : 2≤d)
    simp only [one_mul,mul_one] at Hh
    have hfull := sum_pair_moment q hq (f v) (h v) (hf v) (hh v) (hf₀ v) (hh₀ v)
      (by positivity) (by positivity) Hf Hh
    apply hfull.trans;apply pow_le_pow_left₀ (by positivity)
    have ht₄ : 0<t^4 := by positivity
    have hs := (wall_local_error_scales ht ht₁ N).1
    have hex : t^(9/2:ℝ)=t^(1/2:ℝ)*t^4 := by
      rw [←rpow_natCast t 4,←rpow_add ht];norm_num
    have ht₂ : t^2≤t^(1/2:ℝ) := by
      rw [←rpow_natCast t 2];exact rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num)
    change scale ≤ 3*t^(9/2:ℝ) at hs
    rw [hex] at hs
    calc
      _ ≤ (4*K*(1+A)*(3*(t^(1/2:ℝ)*t^4)))/t^4+4*L*(D*t^6)/t^4 := by gcongr
      _ = 12*K*(1+A)*t^(1/2:ℝ) + (4*L*D)*t^2 := by field_simp;ring
      _ ≤ _ := by rw [add_mul];gcongr
  · intro g hg a v
    have hxy := HXY g hg a owner v
    have clean := HC hm hm₁ hmN ht ht₁ hN a v
    have hZ : W*(f v g+h v g) =
        (∑ x∈S v, scale*X x g)+∑ e∈T v, E e g := by
      dsimp only [f,h];field_simp
    rw [hZ]
    exact ⟨(sub_le_sub_right clean.1 _).trans hxy.1,hxy.2.trans (add_le_add_right clean.2 _)⟩

end
end RFHeisenberg.Collar
