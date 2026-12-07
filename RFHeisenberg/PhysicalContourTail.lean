import RFHeisenberg.ContourLinks
import RFHeisenberg.ProjectionEndpoints
import RFHeisenberg.ProjectionChanges
import RFHeisenberg.DyadicCutoff

/-! # Field-energy tails for the entire anchored contour class (F.1)

An observation cell may contain fewer than the allowed number of sites, as at
the boundary of the physical box. Compact configuration constraints are fixed
before the field is sampled. The witness coloring can depend on the field.
-/

namespace RFHeisenberg.Chaining
open RFHeisenberg.Block MeasureTheory
noncomputable section
open scoped Classical

def exteriorSymmetry : FieldColor := (Equiv.refl _, fun _ => false)

def contourFieldEvent {d N : ℕ} (C : Set (Config d N)) (J : ℝ)
    (cell : Site d N → LatticePoint d) (n : ℕ) (u : ℝ) : Set (Field d N) :=
  {g | ∃ v : FiniteColoring d exteriorSymmetry, IsContourColoring n v ∧
    u*n < |minimumEnergy C J g - mapMinimum C J (fun x => v.val (cell x)) g|}

def contourCutoffFactor (d : ℕ) := 64*d^2
def contourRadiusExponent (d : ℕ) : ℝ := ((d-1 : ℕ) : ℝ)⁻¹
def contourLastScaleCoeff (d : ℕ) : ℝ :=
  2 * (contourCutoffFactor d : ℝ)^contourRadiusExponent d
def contourEntropyFactor (d : ℕ) : ℝ := contourCutoffFactor d + 3*projectionEntropyCoeff d

/-- The natural fluctuation scale here is `t * sqrt m`, where `m` is the
microscopic occupancy bound. The coefficients in the threshold and exponential
tail depend only on the dimension. -/
theorem physical_contour_tail {d N : ℕ} (hd : 3 ≤ d)
    {C : Set (Config d N)} (hC : IsCompact C) (hne : C.Nonempty) (J : ℝ)
    {t : ℝ} (ht : 0 < t) (cell : Site d N → LatticePoint d)
    (m : ℕ) (hm : 0 < m)
    (hocc : ∀ z, (Finset.univ.filter (fun x : Site d N => cell x = z)).card ≤ m)
    (n : ℕ) (hn : 0 < n) (u : ℝ)
    (hu : 32*Real.sqrt ((128*(6*d : ℝ))*contourEntropyFactor d) *
      (t*Real.sqrt m) ≤ u) :
    squareFieldLaw (Site d N) t (contourFieldEvent C J cell n u) ≤ ENNReal.ofReal
      (2*(contourLastScaleCoeff d)^2 * Real.exp
        (-((u/(t*Real.sqrt m))^2 / (36*128*(6*d : ℝ))) *
          (n:ℝ)^(1-contourRadiusExponent d)/(2*contourLastScaleCoeff d))) := by
  classical
  let K := contourCutoffFactor d
  let L := dyadicCutoff (by omega : 2 ≤ d) (K:ℝ) (n:ℝ)
  let V := (128*(6*d : ℝ)) * m * t^2
  let A := Real.sqrt ((128*(6*d : ℝ))*contourEntropyFactor d)*(t*Real.sqrt m)
  have hdpos : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hK : 1 ≤ K := by dsimp [K, contourCutoffFactor]; nlinarith
  have hV : 0 < V := by dsimp [V]; positivity
  have hE : 1 ≤ contourEntropyFactor d := by
    have hpos := projectionEntropyCoeff_pos d
    unfold contourEntropyFactor
    change 1 ≤ (K:ℝ)+_
    linarith only [hpos, (by exact_mod_cast hK : (1:ℝ) ≤ K)]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA2 : A^2 = contourEntropyFactor d * V := by
    dsimp [A,V]
    simp only [mul_pow, Real.sq_sqrt (show 0 ≤ 128 * (6 * (d:ℝ)) * contourEntropyFactor d by positivity),
      Real.sq_sqrt (Nat.cast_nonneg m)]
    ring
  have huA : 32*A ≤ u := by simpa only [A,mul_assoc] using hu
  let good (a : FieldMap d N) := ∃ v : FiniteColoring d exteriorSymmetry,
    IsContourColoring n v ∧ (fun x => v.val (cell x)) = a
  let I := {a : FieldMap d N // good a}
  let color (i : I) := Classical.choose i.property
  have hc (i : I) : IsContourColoring n (color i) := (Classical.choose_spec i.property).1
  have hrestrict (i : I) : (fun x => (color i).val (cell x)) = i.val :=
    (Classical.choose_spec i.property).2
  let π (i : I) := evaluatedProjection cell (color i)
  have hstop : K*n < (2^L)^(d-1) := by
    exact_mod_cast dyadicCutoff_stop (by omega : 2 ≤ d) (K:ℝ) (n:ℝ)
  have he : ∀ i, π i L = identityFieldMap := by
    intro i
    obtain ⟨S,hcard,_,_,hS⟩ := hc i
    have h := projectedMap_eq_exterior_of_scale (color i) S (by omega : 0 < d)
      (by positivity : 0 < 2^L) hcard hS (by
        simpa [K, contourCutoffFactor, FieldColor, Fintype.card_perm] using hstop)
    funext x
    exact congrFun h (ownerCell (2^L) (cell x))
  have hsize (j) (_ : j < L) (e) (he' : e ∈ projectionLinks π j) :
      ((differingSites e.1 e.2).card : ℝ) ≤ (6*(d:ℝ)*m)*n*2^j := by
    obtain ⟨i,rfl⟩ := (mem_projectionLinks _ _ _).mp he'
    obtain ⟨S,hcard,_,_,hS⟩ := hc i
    have hp := (supported_boundary_count (color i) S hS).trans (Nat.mul_le_mul_left _ hcard)
    have hh := microscopic_dyadic_disagreement_card (color i) (by positivity : 0 < 2^j) cell m hocc
    have hh' : (differingSites (π i j) (π i (j+1))).card ≤ m*(3*(2^j)*(discordantBonds (color i)).card) := by
      simpa only [π,evaluatedProjection,differingSites,pow_succ',Nat.mul_assoc] using hh
    exact_mod_cast (show (differingSites (π i j) (π i (j+1))).card ≤ 6*d*m*n*2^j from
      hh'.trans ((Nat.mul_le_mul_left m (Nat.mul_le_mul_left _ hp)).trans_eq (by ring)))
  have hcount (j) (hj : j < L) :
      2*((projectionLinks π j).card : ℝ) ≤ Real.exp
        (A^2*n*((j:ℝ)+1)/((128*(6*(d:ℝ)*m)*t^2)*(2:ℝ)^(j*(d-1)))) := by
    have hscale : (2^j)^(d-1) ≤ K*n := by
      exact_mod_cast dyadicCutoff_before (by omega : 2 ≤ d) hj
    have h := evaluatedProjection_link_entropy (by omega : 2 ≤ d) color hc cell j K hscale
    apply h.trans_eq
    congr 1
    rw [hA2, show 128*(6*(d:ℝ)*m)*t^2 = V by dsimp [V]; ring]
    change contourEntropyFactor d * _ * _ / _ = _
    field_simp
  have htail := optimized_projection_chaining hd hC hne J ht π L he A u n (6*(d:ℝ)*m)
    hA huA (by positivity) (by positivity) hsize hcount
  have hsub : contourFieldEvent C J cell n u ⊆ {g | ∃ i, u*n <
      |minimumEnergy C J g - mapMinimum C J (π i 0) g|} := by
    rintro g ⟨v,hv,hbad⟩
    let i : I := ⟨fun x => v.val (cell x),v,hv,rfl⟩
    refine ⟨i,?_⟩
    have h0 : π i 0 = i.val := by
      funext x
      simpa only [π,evaluatedProjection,pow_zero,ownerCell_one,projectedColor_one] using
        congrFun (hrestrict i) x
    rwa [h0]
  apply ((measure_mono hsub).trans htail).trans (ENNReal.ofReal_le_ofReal ?_)
  let r := (u/6)^2/V
  have hr : 1 ≤ r := by
    apply (le_div_iff₀ hV).mpr
    have h₁ : V ≤ A^2 := by rw [hA2]; nlinarith [mul_nonneg (sub_nonneg.mpr hE) hV.le]
    nlinarith only [h₁, mul_nonneg (show 0 ≤ u-32*A by linarith) (show 0 ≤ u+32*A by linarith)]
  have hB : 0 < contourLastScaleCoeff d := by
    unfold contourLastScaleCoeff
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < K)) _)
  have hp : contourRadiusExponent d ≤ 1/2 := by
    unfold contourRadiusExponent
    rw [inv_eq_one_div]
    gcongr
    exact_mod_cast (by omega : 2 ≤ d-1)
  have hKn : (1:ℝ) ≤ (K:ℝ)*n := by exact_mod_cast (by nlinarith : 1 ≤ K*n)
  have hscale := dyadicCutoff_size (by omega : 2 ≤ d) hKn
  rw [Real.mul_rpow (Nat.cast_nonneg K) (Nat.cast_nonneg n), ← mul_assoc] at hscale
  have hlast := absorb_layer_count L n (contourLastScaleCoeff d) (contourRadiusExponent d) r 1
    (by exact_mod_cast hn) hB hp zero_lt_one hr hscale
  have hreal : (u/(t*Real.sqrt m))^2 / (36*128*(6*d : ℝ)) = r := by
    dsimp [r,V]
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    ring
  rw [hreal]
  rw [div_one] at hlast
  apply le_trans (le_of_eq ?_) hlast
  congr 2
  dsimp [r,V]
  ring

end
end RFHeisenberg.Chaining
