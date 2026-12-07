import RFHeisenberg.PhysicalFaceRotation
import RFHeisenberg.PhysicalBlockBaseline

/-! Four-axis centering at every site of an actual common-rotation stencil.
The pin case uses the identity rotation at the fixed outer spin. -/
namespace RFHeisenberg
open Real Function KilledWalk
noncomputable section
variable {d N : ℕ}

private theorem read_adj {e : PinnedEdgeSlot d N} {y : Site d N} (hy : edgeNext e=some y) :
    responseRadius e.1 y≤1 ∧ responseRadius y e.1≤1 := by
  rcases e with ⟨x,i,b⟩
  cases b <;> simp_all [edgeNext]
  exact readRadius_adjacent hy

private theorem longitudinal_iter (g : Field d N) (k : ℕ) (x : Site d N) (s : ℝ) :
    longitudinal ((quarterSpinField^[k]) g) (s+k*(π/2)) x=longitudinal g s x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,show s+((k:ℝ)+1)*(π/2)=(s+k*(π/2))+π/2 by ring]
    simp only [longitudinal,quarterSpinField,Matrix.cons_val_zero,Matrix.cons_val_one,cos_add_pi_div_two,sin_add_pi_div_two,neg_mul_neg] at ⊢ ih
    linarith only [ih]

/-- Both the stored baseline and the centered potential at the actual circle
representative are invariant under a common quarter turn of the read stencil.
The hypothesis on `k` only applies to a site incident to a physical pin. -/
theorem physical_site_quarter_reads (hd : 0<d) (μ t δ : ℝ) (r k : ℕ) (x : Site d N)
    (g h : Field d N) (u z : Angle) (hz : z=u+(((k:ℝ)*(π/2):ℝ):Angle))
    (hr : ∀ y, responseRadius x y≤r+1 → h y=(quarterSpinField^[k]) g y)
    (hpin : ∀ e : PinnedEdgeSlot d N, e.1=x → ActivePinnedSlot e → edgeNext e=none → k=0) :
    let v := fun y => acceptedLocalCorrection μ t δ r y g
    let v' := fun y => acceptedLocalCorrection μ t δ r y h
    siteAxisBaseline h t v' x=siteAxisBaseline g t v x ∧
      sitePotential h t v' x z.toReal=sitePotential g t v x u.toReal := by
  intro v v'
  let q := (k:ℝ)*(π/2)
  have reads (a : Site d N) (ha : responseRadius x a≤1) (y : Site d N) (hy : responseRadius a y≤r) :
      h y=(quarterSpinField^[k]) g y := hr y (by have := responseRadius_triangle x a y;omega)
  have hself : responseRadius x x≤1 := by rw [readRadius_self];decide
  have hchart s : v' x (s+q)=v x s := acceptedLocalCorrection_iterate_reads hd μ t δ r x g h k (reads x hself) s
  have hlong s : longitudinal h (siteLift v' x (s+q)) x=longitudinal g (siteLift v x s) x := by
    rw [show siteLift v' x (s+q)=siteLift v x s+q by dsimp only [siteLift];rw [hchart];ring]
    have hh := hr x (by rw [readRadius_self];omega)
    simpa only [longitudinal,hh,q] using longitudinal_iter g k x (siteLift v x s)
  have hend (e : PinnedEdgeSlot d N) (s : ℝ) :
      endpointOnSite v' e x (s+q)=endpointOnSite v e x s := by
    by_cases htouch : e.1=x ∧ ActivePinnedSlot e ∨ edgeNext e=some x
    · cases hy : edgeNext e with
      | some y =>
        have adj := read_adj hy
        have ne : responseRadius x e.1≤1 ∧ responseRadius x y≤1 := by
          rcases htouch with ⟨h₁,_⟩|h₂
          · exact ⟨by rw [h₁];exact hself,by rw [←h₁];exact adj.1⟩
          · rw [hy] at h₂
            have he := Option.some.inj h₂
            subst y;exact ⟨adj.2,hself⟩
        exact (physical_bond_quarter_reads hd μ t δ r k g h e y hy (reads _ ne.1) (reads _ ne.2)).2.2.1 x s
      | none =>
        have he : e.1=x ∧ ActivePinnedSlot e := htouch.resolve_right (by simp [hy])
        have hk := hpin e he.1 he.2 hy
        have hsame : v' e.1=v e.1 := by
          apply acceptedLocalCorrection_reads μ t δ r e.1 h g
          intro y hy'
          simpa [hk] using reads e.1 (he.1 ▸ hself) y hy'
        have hL : siteLift v' e.1=siteLift v e.1 := by funext s;simp only [siteLift,hsame]
        have hR : otherLift v' e=otherLift v e := by funext s;simp only [otherLift,hy,Option.elim_none]
        simp only [endpointOnSite,hL,hR,hsame,q,hk,Nat.cast_zero,zero_mul,add_zero]
    · have hn (v : Site d N → ℝ → ℝ) (s) : endpointOnSite v e x s=0 := by
        have h₁ : ¬(e.1=x ∧ ActivePinnedSlot e) := fun hh => htouch (Or.inl hh)
        have h₂ : edgeNext e≠some x := fun hh => htouch (Or.inr hh)
        change (if e.1=x ∧ ActivePinnedSlot e then _ else 0)+(if edgeNext e=some x then _ else 0)=0
        simp [h₁,h₂]
      rw [hn,hn]
  let F := sitePotentialRaw g t v x
  let H := sitePotentialRaw h t v' x
  have hraw s : H (s+q)=F s := by
    dsimp only [H,F,sitePotentialRaw]
    rw [hlong]
    exact congrArg (_+·) (Finset.sum_congr rfl fun e _ => hend e s)
  have hp := (physical_sitePotential_derivative h t v' (fun y => acceptedLocalCorrection_C1 hd μ t δ r y h)
    (fun y => acceptedCorrection_periodic μ t δ r y h) x).1
  have hpR : Periodic H endpointPeriod := by
    intro s
    have h := hp s
    change H (s+endpointPeriod)-_=H s-_ at h
    linarith only [h]
  have hs := four_axis_sum_translate F H hpR k hraw
  have hs' : siteAxisBaseline h t v' x=siteAxisBaseline g t v x := congrArg (·/4) hs
  refine ⟨hs',?_⟩
  have hw : H z.toReal=H (u.toReal+q) := by
    apply circle_periodic_rep hpR
    simp [hz,q,Angle.coe_add]
  change H z.toReal-siteAxisBaseline h t v' x=F u.toReal-siteAxisBaseline g t v x
  rw [hw,hraw,hs']

end
end RFHeisenberg
