import RFHeisenberg.QuarticLocalMoment
import RFHeisenberg.BlockLocalVariance
import RFHeisenberg.BlockQuarticPolynomial

/-! Covariance and even moments of the actual fourth-order block
coefficient. Only read-ball overlaps contribute to its variance. -/
namespace RFHeisenberg
noncomputable section
open MeasureTheory MvPolynomial Real KilledWalk
variable {d N : ℕ}

private def quarticBasedAt (μ s : ℝ) (r : ℕ) (E : Finset (PinnedEdgeSlot d N)) (x : Site d N)
    (g : Field d N) :=
  (∑ j : Fin d × Bool, if (x,j)∈E then localFourthBond μ r (x,j) g s else 0)+localFourthSite μ r x g s

private theorem quarticBasedAt_sum (μ s : ℝ) (r : ℕ) (P : Finset (Site d N))
    (E : Finset (PinnedEdgeSlot d N)) (he : E⊆edgeSlotsBasedIn P) (g : Field d N) :
    (∑ x∈P,quarticBasedAt μ s r E x g)=readEnergyFourthAt μ r P E g s := by
  let f (e : PinnedEdgeSlot d N) := localFourthBond μ r e g s
  have hsum : (∑ e∈edgeSlotsBasedIn P,if e∈E then f e else 0) = ∑ e∈E,f e := by
    rw [←Finset.sum_filter]
    congr 1
    ext e;simp only [Finset.mem_filter,and_iff_right_of_imp (fun h => he h)]
  dsimp only [quarticBasedAt]
  rw [Finset.sum_add_distrib]
  change _+_= (∑ e∈E, f e)+_
  congr 1
  rw [←hsum,edgeSlotsBasedIn,Finset.sum_product]

private theorem quarticBasedAt_reads (μ s : ℝ) (r : ℕ) (E : Finset (PinnedEdgeSlot d N)) (x : Site d N)
    (g h : Field d N) (H : ∀ y,responseRadius x y≤r+1 → g y=h y) :
    quarticBasedAt μ s r E x g=quarticBasedAt μ s r E x h := by
  have hu (j : ℕ) (y : Site d N) (hy : responseRadius x y≤1) :
      blockReadJet j μ r g s y=blockReadJet j μ r h s y := by
    have hr : readBallField y r g=readBallField y r h := by
      funext w z
      by_cases hz : responseRadius y z≤r
      · have he := H z (by have := responseRadius_triangle x y z;omega)
        simp [readBallField,hz,he]
      · simp [readBallField,hz]
    simp [blockReadJet,hr]
  have hx j := hu j x (by rw [readRadius_self];decide)
  have hb (j : ℕ) (k : Fin d × Bool) : pinnedGradient (blockReadJet j μ r g s) (x,k)=
      pinnedGradient (blockReadJet j μ r h s) (x,k) := by
    rcases k with ⟨k,b⟩
    cases b <;> cases he : nextSite x k <;> simp [pinnedGradient,he,hx]
    exact hu j _ (readRadius_adjacent he).1
  unfold quarticBasedAt
  simp only [localFourthBond,hb,localFourthSite,hx,longitudinal,transverse,H x (by rw [readRadius_self];omega)]

private theorem quarticBasedAt_cont (μ s : ℝ) (r : ℕ) (E : Finset (PinnedEdgeSlot d N)) (x : Site d N) :
    Continuous (quarticBasedAt μ s r E x) := by
  have hC (P : Finset (Site d N)) (E : Finset (PinnedEdgeSlot d N)) :
      Continuous (fun g => readEnergyFourthAt μ r P E g s) := by
    obtain ⟨p,_,H⟩ := readEnergyFourthAt_polynomial μ s r P E
    simp only [←H,evalField,MvPolynomial.eval_eq'];fun_prop
  have hs : Continuous (fun g : Field d N => localFourthSite μ r x g s) := by
    simpa [readEnergyFourthAt,localFourthSite] using hC {x} ∅
  have he (e : PinnedEdgeSlot d N) : Continuous (fun g : Field d N => localFourthBond μ r e g s) := by
    simpa [readEnergyFourthAt,localFourthBond] using hC ∅ {e}
  apply Continuous.add _ hs
  exact continuous_finset_sum _ fun j _ => by by_cases h : (x,j)∈E <;> simp [h,he,continuous_const]

theorem readFourthAt_centered_moment (d : ℕ) (hd : 5≤d) (v : ℕ) :
    ∃ b : ℝ, 0≤b ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N → ∀ (s : ℝ) (r : ℕ)
      (P : Finset (Site d N)) (E : Finset (PinnedEdgeSlot d N)), E⊆edgeSlotsBasedIn P →
      let ν := squareFieldLaw (Site d N) 1
      let G (g : Field d N) := readEnergyFourthAt μ r P E g s
      (∫ g,(G g-∫ h,G h ∂ν)^(2*v+2) ∂ν) ≤
        ((coordinateDamping v)⁻¹^8*(P.card*((4*(r+1)+1:ℕ)^d:ℕ)*b))^(v+1) := by
  obtain ⟨c,hc,H⟩ := localFourth_moment d hd 0
  let K := max 1 c
  have hK : 1≤K := le_max_left ..
  have hK₀ := zero_le_one.trans hK
  have hcK : c≤K^2 := (le_max_right 1 c).trans (by nlinarith only [hK,sq_nonneg (K-1)])
  let B := ((d:ℝ)*2+1)*K
  have hB : 0≤B := by dsimp [B];positivity
  refine ⟨B^2,sq_nonneg B,?_⟩
  intro N μ hm hμ hN s r P E he ν G
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  obtain ⟨hsite,hbond⟩ := H hm hμ hN r
  choose S hSc hS₀ hSM hS using hsite
  choose T hTc hT₀ hTM hT using hbond
  let F := quarticBasedAt μ s r E
  let m x := ∫ g,F x g ∂ν
  let Z (x : Site d N) g := F x g-m x
  have hcF x : Continuous (F x) := quarticBasedAt_cont .. 
  have hiF x := integrable_continuous_square (by norm_num : 0<(1:ℝ)) (hcF x)
  have hM (x : Site d N) : (∫ g,(F x g)^2 ∂ν)≤B^2 := by
    let Y (i : Option (Fin d × Bool)) : Field d N → ℝ := i.elim (S x) (fun j => T (x,j))
    have hY i : Continuous (Y i) := by cases i with
      | none => exact hSc x
      | some j => exact hTc (x,j)
    have hY₀ i g : 0≤Y i g := by cases i with
      | none => exact hS₀ x g
      | some j => exact hT₀ (x,j) g
    have hI i : (∫ g,(Y i g)^2 ∂ν)≤K^2 := by cases i with
      | none => exact (hSM x).trans hcK
      | some j => exact (hTM (x,j)).trans hcK
    have henv : ∀ᵐ g ∂ν, |F x g|≤∑ i,Y i g := by
      filter_upwards [hS x] with g hg
      simp only [F,quarticBasedAt,Fintype.sum_option,Y,Option.elim_none,Option.elim_some]
      apply (abs_add_le ..).trans
      rw [add_comm (S x g)]
      apply add_le_add _ (hg s)
      exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => by
        by_cases h : (x,j)∈E <;> simp [h,hT,hT₀])
    have h := moment_sum_le ν 2 (by decide) Y (fun _ => K) (fun _ => hK₀) hY₀
      (fun i => integrable_continuous_square (by norm_num) ((hY i).pow 2)) hI
    apply (integral_mono_ae (integrable_continuous_square (by norm_num) ((hcF x).pow 2))
      (integrable_continuous_square (by norm_num) ((continuous_finset_sum Finset.univ (fun i _ => hY i)).pow 2))
      (henv.mono fun g hg => by
        change (F x g)^2 ≤ (∑ i,Y i g)^2
        rw [←sq_abs (F x g)];exact pow_le_pow_left₀ (abs_nonneg _) hg 2)).trans
    simpa [B,Fintype.card_option,Fintype.card_prod,add_comm] using h
  have hZ x : (∫ g,(Z x g)^2 ∂ν)≤B^2 := by
    have hmp : MemLp (F x) 2 ν := (memLp_two_iff_integrable_sq (hcF x).aestronglyMeasurable).mpr
      (integrable_continuous_square (by norm_num) ((hcF x).pow 2))
    have h := ProbabilityTheory.variance_eq_sub hmp
    rw [ProbabilityTheory.variance_eq_integral hmp.aemeasurable] at h
    exact h.le.trans ((sub_le_self _ (sq_nonneg _)).trans (hM x))
  have hg g : ∑ x∈P,F x g=G g := quarticBasedAt_sum μ s r P E he g
  have hmean : ∫ g,G g ∂ν=∑ x∈P,m x := by
    simp_rw [←hg];exact integral_finset_sum _ (fun x _ => hiF x)
  have hsum g : (∑ x∈P,Z x g)=G g-∫ h,G h ∂ν := by
    simp only [Z,Finset.sum_sub_distrib,hg,hmean]
  obtain ⟨p,hp,eP⟩ := readEnergyFourthAt_polynomial μ s r P E
  let q := p-MvPolynomial.C (∫ h,G h ∂ν)
  have hq : q.totalDegree≤4 := (totalDegree_sub ..).trans (max_le hp (by simp))
  have hrep g : evalField q g=∑ x∈P,Z x g := by
    rw [hsum];simpa only [q,evalField,map_sub,eval_C] using congrArg (·-(∫ h,G h ∂ν)) (eP g)
  have h := block_local_sum_even_moment P (r+1) v Z (fun x => (hcF x).sub continuous_const)
    (fun x g h hr => congrArg (·-m x) (quarticBasedAt_reads μ s r E x g h hr))
    (fun x => by
      change (∫ g,F x g-m x ∂ν)=0
      rw [integral_sub (hiF x) (integrable_const _)]
      have hu : ν.real Set.univ=1 := by simp
      change (∫ g,F x g ∂ν)-(∫ _ : Field d N,m x ∂ν)=0
      rw [integral_const,hu,one_smul]
      exact sub_self _)
    (sq_nonneg B) hZ q hq hrep
  simpa only [hsum] using h

end
end RFHeisenberg
