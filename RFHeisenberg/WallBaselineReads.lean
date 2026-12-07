import RFHeisenberg.ObservedNearBlockBounds

/-! Dependence of the actual block baseline on the physical square field.
This applies to any two samples agreeing on the read, even when their
accepted and rejected angular corrections elsewhere differ. -/
namespace RFHeisenberg.Collar
open Real Wall KilledWalk
noncomputable section
variable {d N w : ℕ}

def rectBaseline (hw : 0<w) (hN : w≤N) (j : Seed.Cell d) (μ t δ : ℝ) (r : ℕ) (g : Field d N) :=
  let owner := rectangularOwner (d:=d) hw hN
  physicalBlockBaseline (blockSites owner j) (blockLiveSlots owner j) g t
    (fun x => acceptedLocalCorrection μ t δ r x g)

theorem rectBaseline_reads (hd : 0<d) (hw : 0<w) (hN : w≤N) (j : Seed.Cell d)
    (μ t δ : ℝ) {r : ℕ} (hr : r<w) (g h : Field d N)
    (hh : ∀ z∈rectMarkReads hw hN j 1, g z=h z) :
    rectBaseline hw hN j μ t δ r g=rectBaseline hw hN j μ t δ r h := by
  let owner := rectangularOwner (d:=d) hw hN
  let v (b : Field d N) y := acceptedLocalCorrection μ t δ r y b
  have get (x : Site d N) (hx : owner x=j) (y : Site d N) (hy : responseRadius x y≤r+1) : g y=h y := by
    apply hh
    change rectOwner hw hN x=j at hx
    rw [←hx]
    exact mem_rectMarkReads_of_responseRadius hw hN hy (by omega)
  have hx (x : Site d N) (hx : x∈blockSites owner j) :
      siteAxisBaseline g t (v g) x=siteAxisBaseline h t (v h) x := by
    apply (physical_site_quarter_reads hd μ t δ r 0 x h g 0 0 (by simp)
      (fun y hy => by simpa using get x (Finset.mem_filter.mp hx).2 y hy) (by intros;rfl)).1
  apply congrArg₂ (·+·) (Finset.sum_congr rfl hx)
  apply Finset.sum_congr rfl
  intro e he
  have hbase := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  have hadj {y : Site d N} (hy : edgeNext e=some y) : responseRadius e.1 y≤1 := by
    rcases e with ⟨x,i,b⟩
    cases b <;> simp_all [edgeNext]
    exact (readRadius_adjacent hy).1
  have near x (hn : responseRadius e.1 x≤1) : v g x=v h x := by
    apply acceptedLocalCorrection_reads
    intro y hy
    exact get _ hbase _ (by have := responseRadius_triangle e.1 x y;omega)
  have hl := near e.1 (by rw [readRadius_self];decide)
  have hL : siteLift (v g) e.1=siteLift (v h) e.1 := by funext s;simp only [siteLift,hl]
  have hR : otherLift (v g) e=otherLift (v h) e := by
    funext s
    cases hy : edgeNext e with
    | none => simp [otherLift,hy]
    | some y => simp [otherLift,hy,near y (hadj hy)]
  exact congrArg₂ endpointBondMean hL hR

end
end RFHeisenberg.Collar
