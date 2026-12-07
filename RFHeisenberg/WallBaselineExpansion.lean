import RFHeisenberg.AcceptedDiagonalTaylor
import RFHeisenberg.BlockTaylorMean
import RFHeisenberg.WallBaselinePotential
import RFHeisenberg.WallBaselineReads

/-! Block baseline at the physical wall parameters, with an explicit
samplewise expansion and a volume-independent moment bound for its error. -/
namespace RFHeisenberg.Collar
open Real Wall MeasureTheory
noncomputable section
variable {d N : ℕ}

/-- The angle average of the physical diagonal energy, with the identity
lift at every exterior endpoint. -/
def acceptedDiagonalAt (μ t δ : ℝ) (r : ℕ) (P : Finset (Site d N)) (E : Finset (PinnedEdgeSlot d N))
    (g : Field d N) (s : ℝ) :=
  let v y := acceptedLocalCorrection μ t δ r y g
  (∑ e∈E,transformedBond (siteLift v e.1) (otherLift v e) s s)+
    ∑ x∈P,-t*longitudinal g (siteLift v x s) x

private theorem acceptedDiagonalAt_cont (hd : 0<d) (μ t δ : ℝ) (r : ℕ) (P : Finset (Site d N))
    (E : Finset (PinnedEdgeSlot d N)) (g : Field d N) : Continuous (acceptedDiagonalAt μ t δ r P E g) := by
  let v y := acceptedLocalCorrection μ t δ r y g
  have hc x := (acceptedLocalCorrection_C1 hd μ t δ r x g).continuous
  have hl x : Continuous (siteLift v x) := continuous_id.add (hc x)
  have ho e : Continuous (otherLift v e) := by
    change Continuous (fun s : ℝ => s+(edgeNext e).elim 0 (fun y => v y s))
    cases he : edgeNext e with
    | none => simpa using (continuous_id : Continuous (fun s : ℝ => s))
    | some y => exact continuous_id.add (hc y)
  apply Continuous.add
  · exact continuous_finset_sum _ (fun e _ => continuous_const.sub (continuous_cos.comp ((hl e.1).sub (ho e))))
  · exact continuous_finset_sum _ (fun x _ => continuous_const.mul ((continuous_const.mul
      (continuous_cos.comp (hl x))).add (continuous_const.mul (continuous_sin.comp (hl x)))))

theorem wall_diagonal_expansion (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {t : ℝ} (ht : 0<t) (ht₁ : t≤1) (hN : wallWidth t≤N)
      (j : Seed.Cell d),
      let w := wallWidth t
      let owner := rectangularOwner (d:=d) (wallWidth_bounds ht ht₁).1 hN
      let P := blockSites owner j
      let E := blockLiveSlots owner j
      let W := (w:ℝ)^(d-2)
      let μ := wallMass t
      let r := wallReadRadius t
      let ν := squareFieldLaw (Site d N) 1
      ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g, 0≤Y g) ∧
        (∫ g, (Y g)^(2*v+2) ∂ν)≤(C*t)^(2*v+2) ∧
        ∀ᵐ g ∂ν, |endpointMean (acceptedDiagonalAt μ t δ r P E g)-
          (t^2*readBlockQuadratic μ r P E g+t^4*endpointMean (readEnergyFourthAt μ r P E g))|≤W*Y g := by
  obtain ⟨B,hB,H⟩ := acceptedBlockTaylorResidual_moment d hd hδ v
  let K := (2:ℝ)^d*(1+(d:ℝ)*2)
  have hK : 0≤K := by dsimp [K];positivity
  refine ⟨4*K*B,by positivity,?_⟩
  intro N t ht ht₁ hN j w owner P E W μ r ν
  have hw := (wallWidth_bounds ht ht₁).1
  have hw' : 0<(w:ℝ) := Nat.cast_pos.mpr hw
  have hW : 0<W := pow_pos hw' _
  have hP : (P.card:ℝ)≤(2*(w:ℝ))^d := by exact_mod_cast rect_block_sites_card (d:=d) hw hN j
  have hE : (E.card:ℝ)≤(2*(w:ℝ))^d*((d:ℝ)*2) := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (rect_block_slots_card (d:=d) hw hN j)
  have hcount : (P.card:ℝ)+E.card≤K*(w:ℝ)^d := by
    apply (add_le_add hP hE).trans_eq;dsimp [K];rw [mul_pow];ring
  obtain ⟨hm,hm₁,hmN⟩ := wall_mass_window ht ht₁ hN
  obtain ⟨X,hc,h₀,hI,hX⟩ := H hm hm₁ hmN ht.le ht₁ r P E (fun _ he => (Finset.mem_filter.mp he).2)
  refine ⟨fun g => t^5*X g/W,(continuous_const.mul hc).div_const _,
    fun g => div_nonneg (mul_nonneg (pow_nonneg ht.le _) (h₀ g)) hW.le,?_,?_⟩
  · simp only [mul_pow,div_pow,integral_div,integral_const_mul]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hI (by positivity)) (by positivity)).trans
    rw [←mul_pow,←div_pow]
    simp only [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    apply (div_le_iff₀ hW).mpr
    have htW : t^2*(w:ℝ)≤2 := by simpa [w,wallWidth] using (ceiling_wall_scale ht ht₁).2
    have hh := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hw'.le) htW 2
    have hid : (w:ℝ)^d=W*(w:ℝ)^2 := by dsimp only [W];rw [←pow_add];congr 1;omega
    calc
      _ ≤ t^5*(B*(K*(w:ℝ)^d)) := by gcongr
      _ = (B*K*t*W)*(t^2*(w:ℝ))^2 := by rw [hid];ring
      _ ≤ (B*K*t*W)*2^2 := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  · filter_upwards [hX] with g hg
    rw [←readEnergyTaylorAt_mean hd]
    apply (endpointMean_distance_le (acceptedDiagonalAt_cont (by omega) ..) (readEnergyTaylorAt_continuous hd ..) hg).trans_eq
    field_simp

end
end RFHeisenberg.Collar
