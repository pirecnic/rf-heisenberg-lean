import RFHeisenberg.WalkGreenMoments

/-! # Maximal off-pole value of the actual full-lattice Green kernel

A finite-time Green function at a site outside the nearest-neighbour shell
is an average of earlier off-pole Green functions. On the shell all the
values coincide by signed coordinate symmetry. This proves the comparison
by induction without requiring a maximum to be attained on an infinite set.
-/

namespace RFHeisenberg.KilledWalk
open Filter
open scoped ENNReal BigOperators Topology
noncomputable section
variable {d : ℕ}

private def permuteGrid (e : Equiv.Perm (Fin d)) (a : Grid d) : Grid d := fun j => a (e.symm j)

private theorem permute_injective (e : Equiv.Perm (Fin d)) : Function.Injective (permuteGrid e) := by
  intro a c h
  funext i
  simpa [permuteGrid] using congrFun h (e i)

private theorem permute_step (e : Equiv.Perm (Fin d)) (a : Grid d) (i : Fin d) (s : Bool) :
    step (permuteGrid e a) (e i,s) = permuteGrid e (step a (i,s)) := by
  funext j
  obtain ⟨k,rfl⟩ := e.surjective j
  have hinv : e.symm (e k) = k := e.symm_apply_apply k
  change (step (permuteGrid e a) (e i,s)) (e k) = (step a (i,s)) (e.symm (e k))
  rw [hinv]
  by_cases hk : k=i
  · subst k; simp [step,permuteGrid]
  · have hh : e k ≠ e i := fun h => hk (e.injective h)
    simp [step,permuteGrid,Function.update_of_ne hk, Function.update_of_ne hh]

private theorem freeCount_permute (e : Equiv.Perm (Fin d)) (n : ℕ) (a c : Grid d) :
    freeCount n (permuteGrid e a) (permuteGrid e c) = freeCount n a c := by
  induction n generalizing a c with
  | zero =>
    rw [freeCount_zero,freeCount_zero]
    simp only [(permute_injective e).eq_iff]
  | succ n ih =>
    rw [freeCount_succ, freeCount_succ]
    rw [← Equiv.sum_comp e (fun i =>
      freeCount n (step (permuteGrid e a) (i,true)) (permuteGrid e c) +
      freeCount n (step (permuteGrid e a) (i,false)) (permuteGrid e c))]
    simp_rw [permute_step,ih]

private theorem unit_step_neg (i : Fin d) : step 0 (i,false) = -step 0 (i,true) := by
  funext j
  by_cases h : j=i
  · subst j; simp [step]
  · simp [step, Function.update_of_ne h]

theorem neighbor_probability_eq (n : ℕ) (i j : Fin d) (s : Bool) :
    freeProbability n (step 0 (i,s)) 0 = freeProbability n (step 0 (j,true)) 0 := by
  have hdir : freeProbability n (step 0 (i,s)) 0 = freeProbability n (step 0 (i,true)) 0 := by
    cases s with
    | true => rfl
    | false =>
      rw [unit_step_neg]
      simpa using freeProbability_neg n (step 0 (i,true)) 0
  apply hdir.trans
  let e := Equiv.swap i j
  have he : e i = j := Equiv.swap_apply_left _ _
  have h := freeCount_permute e n (step 0 (i,true)) 0
  rw [← permute_step] at h
  have hz : permuteGrid e 0 = 0 := rfl
  rw [hz,he] at h
  simp only [freeProbability,h]

private theorem freeProbability_succ_mean (n : ℕ) (a : Grid d) :
    freeProbability (n+1) a 0 = (∑ i : Fin d, (freeProbability n (step a (i,true)) 0 +
      freeProbability n (step a (i,false)) 0))/(2*(d:ℝ)) := by
  unfold freeProbability
  rw [freeCount_succ, pow_succ]
  push_cast
  simp_rw [← add_div, ← Finset.sum_div, div_div]

private def partialGreen (t : ℕ) (a : Grid d) : ℝ :=
  ∑ n ∈ Finset.range t, freeProbability n a 0

private theorem partialGreen_nonneg (t : ℕ) (a : Grid d) : 0 ≤ partialGreen t a :=
  Finset.sum_nonneg fun n _ => freeProbability_nonneg n _ _

private theorem partialGreen_step_mono (t : ℕ) (a : Grid d) :
    partialGreen t a ≤ partialGreen (t+1) a := by
  simp [partialGreen, Finset.sum_range_succ,freeProbability_nonneg]

private theorem partialGreen_neighbor (t : ℕ) (i j : Fin d) (s : Bool) :
    partialGreen t (step 0 (i,s)) = partialGreen t (step 0 (j,true)) := by
  unfold partialGreen
  exact Finset.sum_congr rfl (fun n _ => neighbor_probability_eq n i j s)

private theorem partialGreen_succ (t : ℕ) (a : Grid d) :
    partialGreen (t+1) a = (if a=0 then 1 else 0) +
      (∑ i : Fin d, (partialGreen t (step a (i,true)) + partialGreen t (step a (i,false))))/(2*(d:ℝ)) := by
  unfold partialGreen
  rw [Finset.sum_range_succ']
  simp_rw [freeProbability_succ_mean, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp [freeProbability,freeCount_zero,Finset.sum_add_distrib,add_comm]

private theorem step_back {a : Grid d} (i : Fin d) (s : Bool) (h : step a (i,s)=0) :
    a = step 0 (i,!s) := by
  funext j
  have he := congrFun h j
  by_cases hj : j=i
  · subst j
    cases s <;> simp [step] at he ⊢ <;> omega
  · simp [step,Function.update_of_ne hj] at he ⊢
    exact he

private theorem partialGreen_offpole (hd : 0 < d) (i₀ : Fin d) (t : ℕ) (a : Grid d)
    (ha : a ≠ 0) : partialGreen t a ≤ partialGreen t (step 0 (i₀,true)) := by
  induction t generalizing a with
  | zero => simp [partialGreen]
  | succ t ih =>
    by_cases shell : ∃ i : Fin d, ∃ s : Bool, a = step 0 (i,s)
    · obtain ⟨i,s,rfl⟩ := shell
      exact (partialGreen_neighbor _ i i₀ s).le
    · have hnb (i : Fin d) (s : Bool) : step a (i,s) ≠ 0 :=
        fun h => shell ⟨i,!s,step_back i s h⟩
      rw [partialGreen_succ t a, if_neg ha, zero_add]
      apply le_trans _ (partialGreen_step_mono t _)
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ ≤ ∑ _i : Fin d, (partialGreen t (step 0 (i₀,true)) + partialGreen t (step 0 (i₀,true))) :=
          Finset.sum_le_sum (fun i _ => add_le_add (ih _ (hnb i true)) (ih _ (hnb i false)))
        _ = _ := by simp; ring

private theorem partialGreen_pole (hd : 0 < d) (i₀ : Fin d) (t : ℕ) :
    partialGreen (t+1) (0:Grid d) = 1 + partialGreen t (step 0 (i₀,true)) := by
  rw [partialGreen_succ, if_pos rfl]
  congr 1
  simp_rw [partialGreen_neighbor t _ i₀]
  simp
  field_simp
  ring

private theorem partialGreen_tendsto (a : Grid d) :
    Tendsto (fun t => ENNReal.ofReal (partialGreen t a)) atTop (𝓝 (fullGreen a 0)) := by
  simp only [partialGreen, ENNReal.ofReal_sum_of_nonneg (fun i _ => freeProbability_nonneg i _ _)]
  exact ENNReal.summable.hasSum.tendsto_sum_nat

/-- Each one-step neighbour attains the exact excess of the diagonal over one. -/
theorem fullGreen_neighbor_eq (hd : 0 < d) (i : Fin d) (s : Bool) :
    1 + fullGreen (step 0 (i,s)) 0 = fullGreen (0:Grid d) 0 := by
  have h (t : ℕ) : 1+ENNReal.ofReal (partialGreen t (step 0 (i,s))) =
      ENNReal.ofReal (partialGreen (t+1) (0:Grid d)) := by
    rw [partialGreen_neighbor t i i s, partialGreen_pole hd i,
      ENNReal.ofReal_add (by norm_num) (partialGreen_nonneg _ _), ENNReal.ofReal_one]
  apply tendsto_nhds_unique (tendsto_const_nhds.add (partialGreen_tendsto _))
  exact (((partialGreen_tendsto (0:Grid d)).comp (tendsto_add_atTop_nat 1)).congr (fun t => (h t).symm))

theorem fullGreen_offpole_origin (hd : 0 < d) (a : Grid d) (ha : a ≠ 0) :
    1+fullGreen a 0 ≤ fullGreen (0:Grid d) 0 := by
  let i₀ : Fin d := ⟨0,hd⟩
  have h (t : ℕ) : 1+ENNReal.ofReal (partialGreen t a) ≤ ENNReal.ofReal (partialGreen (t+1) (0:Grid d)) := by
    rw [partialGreen_pole hd i₀, ENNReal.ofReal_add (by norm_num) (partialGreen_nonneg _ _),
      ENNReal.ofReal_one]
    exact add_le_add_left (ENNReal.ofReal_le_ofReal (partialGreen_offpole hd i₀ t a ha)) _
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.add (partialGreen_tendsto a))
    ((partialGreen_tendsto (0:Grid d)).comp (tendsto_add_atTop_nat 1)) h

theorem fullGreen_one_add_offpole (hd : 0 < d) (a c : Grid d) (hac : c ≠ a) :
    1 + fullGreen a c ≤ fullGreen a a := by
  rw [fullGreen_displacement a c,fullGreen_displacement a a,sub_self]
  have he : fullGreen (0:Grid d) (c-a) = fullGreen (c-a) 0 := by
    unfold fullGreen
    exact tsum_congr (fun n => congrArg ENNReal.ofReal (freeProbability_symm n _ _))
  rw [he]
  exact fullGreen_offpole_origin hd _ (sub_ne_zero.mpr hac)

theorem fullGreen_offpole (hd : 0 < d) (a c : Grid d) (hac : c ≠ a) :
    fullGreen a c ≤ fullGreen a a - 1 :=
  ENNReal.le_sub_of_add_le_left ENNReal.one_ne_top (fullGreen_one_add_offpole hd a c hac)

theorem fullGreen_toReal_offpole (hd : 0 < d) (a c : Grid d) (hac : c ≠ a)
    (hfin : fullGreen a a ≠ ∞) :
    (fullGreen a c).toReal ≤ (fullGreen a a).toReal - 1 := by
  have he := fullGreen_one_add_offpole hd a c hac
  have hcf : fullGreen a c ≠ ∞ := ne_top_of_le_ne_top hfin
    ((le_add_self : fullGreen a c ≤ 1+fullGreen a c).trans he)
  have ht := ENNReal.toReal_mono hfin he
  rw [ENNReal.toReal_add ENNReal.one_ne_top hcf, ENNReal.toReal_one] at ht
  linarith

end
end RFHeisenberg.KilledWalk
