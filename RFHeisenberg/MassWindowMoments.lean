import RFHeisenberg.ThirdSlopeMoments

/-! Closure of the physical moment estimates on the common mass window
of the finite-box image expansion. Only samplewise multiplication is used. -/
namespace RFHeisenberg
noncomputable section
variable {d : ℕ} {ι κ : ℕ → Type*}

def HasMassWindowMoments (F : LocalObservable d ι) := HasUniformEvenMoments (massWindow d F)

theorem window_of_agreement {F G : LocalObservable d ι} (hF : HasUniformEvenMoments F)
    (he : ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N → ∀ (s : ℝ) (i : ι N) g, F μ s i g=G μ s i g) :
    HasMassWindowMoments G := by
  constructor
  · intro N μ s i
    change Continuous (fun g => if 0<μ ∧ μ≤1 ∧ 1≤μ*N then G μ s i g else 0)
    by_cases hm : 0<μ ∧ μ≤1 ∧ 1≤μ*N
    · simp only [if_pos hm,←he hm.1 hm.2.1 hm.2.2]
      exact hF.1 μ s i
    · simp only [if_neg hm];exact continuous_const
  · intro v
    obtain ⟨b,hb,H⟩ := hF.2 v
    refine ⟨b,hb,?_⟩
    intro N μ s i
    by_cases hm : 0<μ ∧ μ≤1 ∧ 1≤μ*N
    · simpa only [massWindow,if_pos hm,he hm.1 hm.2.1 hm.2.2] using H μ s i
    · simpa [massWindow,hm] using hb

theorem HasUniformEvenMoments.onMassWindow {F : LocalObservable d ι} (hF : HasUniformEvenMoments F) :
    HasMassWindowMoments F := window_of_agreement hF (fun _ _ _ _ _ _ => rfl)

theorem HasMassWindowMoments.congr {F G : LocalObservable d ι} (hF : HasMassWindowMoments F)
    (he : ∀ {N : ℕ} (μ s : ℝ) (i : ι N) g, F μ s i g=G μ s i g) : HasMassWindowMoments G :=
  window_of_agreement hF (fun hm hμ hn s i g => by simp [massWindow,hm,hμ,hn,he])

theorem HasMassWindowMoments.reindex {F : LocalObservable d ι} (hF : HasMassWindowMoments F)
    (idx : ∀ {N : ℕ}, κ N → ι N) :
    HasMassWindowMoments (d:=d) (ι:=κ) (fun μ s i g => F μ s (idx i) g) :=
  window_of_agreement (HasUniformEvenMoments.reindex hF idx)
    (fun hm hμ hn s i g => by simp [massWindow,hm,hμ,hn])

theorem HasMassWindowMoments.sub {F G : LocalObservable d ι} (hF : HasMassWindowMoments F)
    (hG : HasMassWindowMoments G) :
    HasMassWindowMoments (d:=d) (ι:=ι) (fun μ s i g => F μ s i g-G μ s i g) :=
  window_of_agreement (HasUniformEvenMoments.sub hF hG)
    (fun hm hμ hn s i g => by simp [massWindow,hm,hμ,hn])

theorem HasMassWindowMoments.add {F G : LocalObservable d ι} (hF : HasMassWindowMoments F)
    (hG : HasMassWindowMoments G) :
    HasMassWindowMoments (d:=d) (ι:=ι) (fun μ s i g => F μ s i g+G μ s i g) :=
  window_of_agreement (HasUniformEvenMoments.add hF hG)
    (fun hm hμ hn s i g => by simp [massWindow,hm,hμ,hn])

theorem HasMassWindowMoments.mul {F G : LocalObservable d ι} (hF : HasMassWindowMoments F)
    (hG : HasMassWindowMoments G) :
    HasMassWindowMoments (d:=d) (ι:=ι) (fun μ s i g => F μ s i g*G μ s i g) :=
  window_of_agreement (HasUniformEvenMoments.mul hF hG)
    (fun hm hμ hn s i g => by simp [massWindow,hm,hμ,hn])

theorem HasMassWindowMoments.neg {F : LocalObservable d ι} (hF : HasMassWindowMoments F) :
    HasMassWindowMoments (d:=d) (ι:=ι) (fun μ s i g => -F μ s i g) :=
  window_of_agreement (HasUniformEvenMoments.neg hF)
    (fun hm hμ hn s i g => by simp [massWindow,hm,hμ,hn])

theorem HasMassWindowMoments.halfSquare {F : LocalObservable d ι} (hF : HasMassWindowMoments F) :
    HasMassWindowMoments (d:=d) (ι:=ι) (fun μ s i g => (F μ s i g)^2/2) :=
  window_of_agreement (HasUniformEvenMoments.halfSquare hF)
    (fun hm hμ hn s i g => by simp [massWindow,hm,hμ,hn])

theorem HasMassWindowMoments.exterior {F : LocalObservable d (Site d)} (hF : HasMassWindowMoments F) :
    HasMassWindowMoments (d:=d) (ι:=PinnedEdgeSlot d)
      (fun μ s e g => exteriorSlope (fun x => F μ s x g) e) := by
  let idx {N} (e : PinnedEdgeSlot d N) := if e.2.2 then nextSite e.1 e.2.1 else none
  apply window_of_agreement (HasUniformEvenMoments.optional hF idx)
  intro N μ hm hμ hn s e g
  cases h : e.2.2 <;> cases hz : nextSite e.1 e.2.1 <;> simp [idx,h,hz,exteriorSlope,massWindow,hm,hμ,hn]

theorem HasMassWindowMoments.gradient {F : LocalObservable d (Site d)} (hF : HasMassWindowMoments F) :
    HasMassWindowMoments (d:=d) (ι:=PinnedEdgeSlot d)
      (fun μ s e g => pinnedGradient (fun x => F μ s x g) e) := by
  let idx {N} (e : PinnedEdgeSlot d N) := if e.2.2=true ∨ (e.1 e.2.1).val=0 then some e.1 else none
  apply window_of_agreement (HasUniformEvenMoments.sub (HasUniformEvenMoments.optional hF idx) hF.exterior)
  intro N μ hm hμ hn s e g
  cases h : e.2.2 <;> by_cases h0 : (e.1 e.2.1).val=0 <;> simp [idx,h,h0,massWindow,hm,hμ,hn,exteriorSlope,pinnedGradient]

theorem HasMassWindowMoments.sumIndex {F : LocalObservable d ι} {G : LocalObservable d κ}
    (hF : HasMassWindowMoments F) (hG : HasMassWindowMoments G) :
    HasMassWindowMoments (d:=d) (ι:=fun n => ι n ⊕ κ n) (fun μ s i => i.elim (F μ s) (G μ s)) := by
  apply window_of_agreement (HasUniformEvenMoments.sumIndex hF hG)
  intro N μ hm hμ hn s i g
  cases i <;> simp [massWindow,hm,hμ,hn]

theorem HasMassWindowMoments.square_budgets {F : LocalObservable d ι} (hF : HasMassWindowMoments F) :
    ∃ b : ℝ, 0≤b ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (s : ℝ) (i : ι N), ResponseSquareBudget (F μ s i) b := by
  obtain ⟨b,hb,H⟩ := HasUniformEvenMoments.square_budgets hF
  refine ⟨b,hb,?_⟩
  intro N μ hm hμ hn s i
  exact (H μ s i).congr fun g => by simp [massWindow,hm,hμ,hn]

end
end RFHeisenberg
