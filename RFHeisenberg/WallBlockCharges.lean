import RFHeisenberg.WallNormalBlockScales
import RFHeisenberg.PhysicalFaceAllocationRotation
import RFHeisenberg.WallBlockCoercivity
import RFHeisenberg.ObservedMarkReads

/-! The local face allowance assigned to a bond, including the slots at a
physical boundary. A bound on its moments requires the multiplicity of this
bond in the relative faces, since a bound on all faces of the box is too large. -/
namespace RFHeisenberg.Collar
open Wall Real KilledWalk MeasureTheory
noncomputable section
variable {d N w : ℕ}

theorem rect_block_sites_card (hw : 0<w) (hN : w≤N) (v : Seed.Cell d) :
    (blockSites (rectangularOwner (d:=d) hw hN) v).card ≤ (2*w)^d := by
  classical
  by_cases hv : v∈rectIndex d N w
  · obtain ⟨o,_,rfl⟩ := Finset.mem_image.mp hv
    have h := sum_rectangular_block hw hN o (fun _ => 1)
    have he : ((blockSites (rectangularOwner hw hN) (blockIndex o)).card:ℝ) =
        (Fintype.card (Shape o):ℝ) := by
      simpa [blockSites,←Finset.sum_filter] using h
    have hn : (blockSites (rectangularOwner hw hN) (blockIndex o)).card = Fintype.card (Shape o) := by
      exact_mod_cast he
    change (blockSites (rectangularOwner hw hN) (blockIndex o)).card ≤ _
    rw [hn]
    change Fintype.card ((i : Fin d) → Fin (width N w (o i))) ≤ _
    simp only [Fintype.card_pi,Fintype.card_fin]
    calc
      _ ≤ ∏ _i : Fin d, 2*w := Finset.prod_le_prod' (fun i _ => (width_bounds hw (o i)).2.le)
      _ = _ := by simp
  · have he : blockSites (rectangularOwner (d:=d) hw hN) v=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hv ((Finset.mem_filter.mp hx).2 ▸ rectOwner_mem hw hN x)
    rw [he,Finset.card_empty];exact Nat.zero_le _

theorem rect_block_slots_card (hw : 0<w) (hN : w≤N) (v : Seed.Cell d) :
    (blockSlots (rectangularOwner (d:=d) hw hN) v).card ≤ (2*w)^d*(d*2) := by
  have he : blockSlots (rectangularOwner (d:=d) hw hN) v =
      edgeSlotsBasedIn (blockSites (rectangularOwner hw hN) v) := by
    ext e; simp [blockSlots,edgeSlotsBasedIn,blockSites]
  rw [he,edgeSlotsBasedIn_card]
  exact Nat.mul_le_mul_right _ (rect_block_sites_card hw hN v)

def incidentFaceCharge (μ η t : ℝ) (r : ℕ) (e : PinnedEdgeSlot d N) (g : Field d N) :=
  ∑ F : RelativeFace d N, ∑ i : Fin 4, if faceSlot F i=some e then cubicFaceCharge μ η t r F g else 0

theorem incidentFaceCharge_nonneg (μ η t : ℝ) (r : ℕ) (e : PinnedEdgeSlot d N) (g : Field d N) :
    0 ≤ incidentFaceCharge μ η t r e g := by
  apply Finset.sum_nonneg; intro F _
  apply Finset.sum_nonneg; intro i _
  split
  · unfold cubicFaceCharge; positivity
  · exact le_rfl

theorem incidentFaceCharge_continuous (μ η t : ℝ) (r : ℕ) (e : PinnedEdgeSlot d N) :
    Continuous (incidentFaceCharge μ η t r e) := by
  apply continuous_finset_sum; intro F _
  apply continuous_finset_sum; intro i _
  by_cases h : faceSlot F i=some e
  · simp only [h,if_true,cubicFaceCharge]
    exact continuous_const.mul ((local_face_continuous ..).abs.pow 3)
  · simp [h,continuous_const]

theorem incidentFaceCharge_reads (μ η t : ℝ) (r : ℕ) (e : PinnedEdgeSlot d N) (g h : Field d N)
    (H : ∀ y, responseRadius e.1 y≤r+1 → g y=h y) :
    incidentFaceCharge μ η t r e g=incidentFaceCharge μ η t r e h := by
  apply Finset.sum_congr rfl; intro F _
  apply Finset.sum_congr rfl; intro i _
  by_cases hi : faceSlot F i=some e
  · have hf := face_slot_radius F i e hi
    have hh := localFacePotential_quarter_reads μ F F.1.1 r 0 h g (fun y hy => by
      have ht := responseRadius_triangle e.1 F.1.1 y
      simpa using H y (by omega))
    simp [hi,cubicFaceCharge,hh]
  · simp [hi]

theorem incidentFaceCharge_moment (d : ℕ) (hd : 5≤d) {η : ℝ} (hη : 0<η) (q : ℕ) (hq : 0<q) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (r : ℕ) (t : ℝ) (e : PinnedEdgeSlot d N),
      (∫ g, (incidentFaceCharge μ η t r e g)^q ∂squareFieldLaw (Site d N) 1)≤(C*t^6)^q := by
  classical
  obtain ⟨b,hb,H⟩ := local_face_charge_moment d hd hη q hq
  refine ⟨(8*d)*b,by positivity,?_⟩
  intro N μ hm hμ hN r t e
  let W (u : RelativeFace d N × Fin 4) : ℝ := if faceSlot u.1 u.2=some e then 1 else 0
  let X (u : RelativeFace d N × Fin 4) (g : Field d N) := W u*cubicFaceCharge μ η t r u.1 g
  have hW (u) : 0≤W u := by dsimp [W];split <;> norm_num
  have hx (u g) : 0≤X u g := by dsimp only [X,cubicFaceCharge];have := hW u;positivity
  have hxc u : Continuous (X u) := by
    apply continuous_const.mul
    exact continuous_const.mul ((local_face_continuous ..).abs.pow 3)
  have Hq u : (∫ g, (X u g)^q ∂squareFieldLaw (Site d N) 1)≤(W u*(b*t^6))^q := by
    have hh := H hm hμ hN {u.1} r t
    simp at hh
    dsimp only [X];simp only [mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_pow] using hh) (pow_nonneg (hW _) _)
  have HH := moment_sum_le (squareFieldLaw (Site d N) 1) q hq X (fun u => W u*(b*t^6))
    (fun u => mul_nonneg (hW _) (by positivity)) hx
    (fun u => integrable_continuous_square (by norm_num) ((hxc u).pow q)) Hq
  have he g : (∑ u, X u g)=incidentFaceCharge μ η t r e g := by
    rw [Fintype.sum_prod_type];simp [incidentFaceCharge,X,W,ite_mul]
  have hcount : (∑ u, W u)≤8*d := by
    rw [Fintype.sum_prod_type];exact slot_multiplicity e
  simp only [he,←Finset.sum_mul] at HH
  apply HH.trans
  apply pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun u _ => hW u) (by positivity))
  exact (mul_le_mul_of_nonneg_right hcount (by positivity : 0≤b*t^6)).trans_eq (by ring)

end
end RFHeisenberg.Collar
