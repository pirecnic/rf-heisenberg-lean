import RFHeisenberg.ThirdLocalCoefficients
import RFHeisenberg.MassWindowMoments

/-! Joint moment inputs for all matrix words in the derivative of the
centered fourth correction. Site and row indices need not be distinct. -/
namespace RFHeisenberg
open Real
noncomputable section
variable {d : ℕ}

theorem physical_third_insertion_moments (hd : 5≤d) :
    HasMassWindowMoments (d:=d) (ι:=AngularMassSlot d)
      (fun μ s i g => physicalInsertionCoefficient g μ s 3 i) := by
  let idx {N} (e : PinnedEdgeSlot d N) := e.1
  have u := (local_first_slope_moments hd).onMassWindow
  have v := (local_second_slope_moments hd).onMassWindow
  have w : HasMassWindowMoments (d:=d) (ι:=Site d) (fun μ s x g => thirdAngleSlope g μ s x) :=
    third_value_slope_moments d hd true
  have f := (local_first_value_moments hd).onMassWindow
  have q := (local_second_value_moments hd).onMassWindow
  have h₁ := ((f.gradient.mul q.gradient).neg).sub
    (f.gradient.halfSquare.mul ((u.reindex idx).add u.exterior))
  have h₂ := ((((w.reindex idx).add w.exterior).add ((v.reindex idx).mul u.exterior)).add
    ((u.reindex idx).mul v.exterior))
  have hm := (w.sub (f.mul q)).sub (f.halfSquare.mul u)
  apply ((h₁.add h₂).sumIndex hm).congr
  intro N μ s i g
  cases i with
  | inl e => exact (physical_edge_insertion_three g μ s e).symm
  | inr x => exact (physical_mass_insertion_three g μ s x).symm

theorem physical_third_end_moments (hd : 5≤d) :
    HasMassWindowMoments (d:=d) (ι:=ResponseEndIndex d) (derivativeEnd 3) := by
  let z {N} (i : ResponseEndIndex d N) := i.1
  let x {N} (i : ResponseEndIndex d N) := i.2.1
  let aa {N} (s : ℝ) (i : ResponseEndIndex d N) := if i.2.2=0 then -sin s else cos s
  let ff {N} (s : ℝ) (i : ResponseEndIndex d N) := if i.2.2=0 then cos s else sin s
  have A := (local_constant_moments (d:=d) (ι:=ResponseEndIndex d) (fun _ s i => aa s i) 1
    (fun _ s i => by dsimp [aa];split <;> simp [abs_cos_le_one,abs_sin_le_one])).onMassWindow
  have F := (local_constant_moments (d:=d) (ι:=ResponseEndIndex d) (fun _ s i => ff s i) 1
    (fun _ s i => by dsimp [ff];split <;> simp [abs_cos_le_one,abs_sin_le_one])).onMassWindow
  have u := (local_first_slope_moments hd).onMassWindow
  have v := (local_second_slope_moments hd).onMassWindow
  have w : HasMassWindowMoments (d:=d) (ι:=Site d) (fun μ s y g => thirdAngleSlope g μ s y) :=
    third_value_slope_moments d hd true
  have h := (local_first_value_moments hd).onMassWindow.reindex z
  have q := (local_second_value_moments hd).onMassWindow.reindex z
  have b : HasMassWindowMoments (d:=d) (ι:=Site d) (fun μ s y g => (pinnedAngularJet g μ s).third y) :=
    third_value_slope_moments d hd false
  have sixth := (local_constant_moments (d:=d) (ι:=ResponseEndIndex d) (fun _ _ _ => (1/6:ℝ)) 1
    (fun _ _ _ => by norm_num)).onMassWindow
  have hcube := (((h.mul h).mul h).mul sixth).congr
    (G:=fun μ s i g => ((pinnedAngularJet g μ s).first (z i))^3/6) (fun _ _ _ _ => by ring)
  have h₁ := ((A.mul (h.mul q)).neg).sub (F.mul ((b.reindex z).sub hcube))
  have h₂ := (((A.mul h.halfSquare).neg).sub (F.mul q)).mul ((u.reindex x).add (u.reindex z))
  have h₃ := (F.mul h).mul (((v.reindex x).add (v.reindex z)).add ((u.reindex x).mul (u.reindex z)))
  have h₄ := A.mul (((((w.reindex x).add (w.reindex z)).add ((v.reindex x).mul (u.reindex z))).add
    ((u.reindex x).mul (v.reindex z))))
  exact (((h₁.add h₂).sub h₃).add h₄).congr (fun _ _ i _ => (physical_end_three _ _ _ i.1 i.2.1 i.2.2).symm)

theorem fourth_sensitivity_product_budgets (d : ℕ) (hd : 5≤d) :
    ∃ b : ℝ, 0≤b ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
    ∀ (s : ℝ) (e : ResponseEndIndex d N) (i j k : AngularMassSlot d N),
    let E := fun n => derivativeEnd n μ s e
    let c := fun n => randomInsertion n μ s
    ResponseSquareBudget (E 3) b ∧
    ResponseSquareBudget (fun g => E 2 g*c 1 i g) b ∧
    ResponseSquareBudget (fun g => E 1 g*c 2 i g) b ∧
    ResponseSquareBudget (fun g => E 0 g*c 3 i g) b ∧
    ResponseSquareBudget (fun g => E 1 g*c 1 i g*c 1 j g) b ∧
    ResponseSquareBudget (fun g => E 0 g*c 1 i g*c 2 j g) b ∧
    ResponseSquareBudget (fun g => E 0 g*c 2 i g*c 1 j g) b ∧
    ResponseSquareBudget (fun g => E 0 g*c 1 i g*c 1 j g*c 1 k g) b := by
  let I := fun N => ResponseEndIndex d N × AngularMassSlot d N × AngularMassSlot d N × AngularMassSlot d N
  let z {N} (u : I N) := u.1
  let i {N} (u : I N) := u.2.1
  let j {N} (u : I N) := u.2.2.1
  let k {N} (u : I N) := u.2.2.2
  have E₀ := (physical_end_moments hd (by decide : 0≤2)).onMassWindow.reindex z
  have E₁ := (physical_end_moments hd (by decide : 1≤2)).onMassWindow.reindex z
  have E₂ := (physical_end_moments hd (by decide : 2≤2)).onMassWindow.reindex z
  have E₃ := (physical_third_end_moments hd).reindex z
  have c₁ := (physical_first_insertion_moments hd).onMassWindow
  have c₂ := (physical_second_insertion_moments hd).onMassWindow
  have c₃ := physical_third_insertion_moments hd
  obtain ⟨a,ha,A⟩ := E₃.square_budgets
  obtain ⟨b,hb,B⟩ := (E₂.mul (c₁.reindex i)).square_budgets
  obtain ⟨c,hc,C⟩ := (E₁.mul (c₂.reindex i)).square_budgets
  obtain ⟨f,hf,F⟩ := (E₀.mul (c₃.reindex i)).square_budgets
  obtain ⟨l,hl,L⟩ := ((E₁.mul (c₁.reindex i)).mul (c₁.reindex j)).square_budgets
  obtain ⟨m,hm,M⟩ := ((E₀.mul (c₁.reindex i)).mul (c₂.reindex j)).square_budgets
  obtain ⟨n,hn,T⟩ := ((E₀.mul (c₂.reindex i)).mul (c₁.reindex j)).square_budgets
  obtain ⟨p,hp,P⟩ := (((E₀.mul (c₁.reindex i)).mul (c₁.reindex j)).mul (c₁.reindex k)).square_budgets
  refine ⟨a+b+c+f+l+m+n+p,by positivity,?_⟩
  intro N μ hμ h₁ hN s e i j k
  let ix : I N := (e,i,j,k)
  exact ⟨(A hμ h₁ hN s ix).mono (by linarith), (B hμ h₁ hN s ix).mono (by linarith),
    (C hμ h₁ hN s ix).mono (by linarith), (F hμ h₁ hN s ix).mono (by linarith),
    (L hμ h₁ hN s ix).mono (by linarith), (M hμ h₁ hN s ix).mono (by linarith),
    (T hμ h₁ hN s ix).mono (by linarith), (P hμ h₁ hN s ix).mono (by linarith)⟩

end
end RFHeisenberg
