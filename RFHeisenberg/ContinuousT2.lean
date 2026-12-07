import RFHeisenberg.PhysicalWallBaseline
import RFHeisenberg.CombinedMarkMoment
import RFHeisenberg.WallChartThresholds
import RFHeisenberg.ObservedPhysicalProbability

/-! The continuous-circle part of (T.2). The same constants apply to every
box of side at least ceil((t/J)⁻²). All spins in the maximization are actual
global minimizers of the pinned microscopic Hamiltonian. -/
namespace RFHeisenberg
open Real MeasureTheory Filter Set Collar
open scoped Topology ENNReal
noncomputable section

theorem continuousT2 : ContinuousT2 := by
  apply continuousT2_of_observed_probability
  intro d hd
  obtain ⟨δ,κ,hδ,hδ₁,hδs,hκ,hκa,hmargin⟩ := wall_chart_thresholds d
  let p := d+1
  have hp : 0<p := by dsimp [p];omega
  have hpd : (d:ℝ)<(p:ℝ) := by exact_mod_cast Nat.lt_succ_self d
  let v := 6*p-1
  have heven : 2*v+2=12*p := by dsimp [v];omega
  obtain ⟨c,C,hc,hC,Hnormal⟩ := wall_normal_mark d hd hδ hδ₁.le hδs
  obtain ⟨A,hA,HA⟩ := Hnormal (12*p) (by omega)
  obtain ⟨B,hB,HB⟩ := physical_wall_baseline_moment d hd hδ v
  let D : ℝ := 8^((2*1+1)^d)*(A+B)^12
  have hD : 0≤D := by dsimp [D];positivity
  obtain ⟨CP,hCP,l,hl,Hprob⟩ := observed_probability_of_local_mark hd hc hC hκ hκa hpd
    (show 0<D+1 by linarith) 1
  obtain ⟨s,hs,_,Hrad⟩ := wall_read_radius_fits
  have hw₂ := wallWidth_tendsto.eventually_ge_atTop 2
  obtain ⟨l₀,hl₀,Hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (((HB.and hw₂).and (Ioo_mem_nhdsGT hs)).and (Ioo_mem_nhdsGT hl))
  refine ⟨δ,δ,κ,CP,l₀,hδ,hδ₁,hδ,hδ₁,hδs,hκ,hCP,hl₀,hmargin,?_⟩
  intro N t ht hsmall ht₁ hN o
  obtain ⟨⟨⟨Hbase,hw₂'⟩,htr⟩,htl⟩ := Hsmall ⟨ht,hsmall⟩
  let hw := (Wall.wallWidth_bounds ht ht₁).1
  let W := (wallWidth t:ℝ)^(d-2)
  let μ := wallMass t
  let r := wallReadRadius t
  have hr : r<wallWidth t := by have := Hrad ht htr.2.le;dsimp only [r];omega
  have hW : 0<W := pow_pos (Nat.cast_pos.mpr hw) _
  obtain ⟨Z,hZc,hZ₀,hZread,hZI,hnorm⟩ := HA ht ht₁ hN hr
  obtain ⟨m,hm⟩ := Hbase ht ht₁ hN hr
  simp only [heven] at hm
  let M := combinedWallMark hw hN μ t δ W r m Z
  let T := rotatedMarkEnvelope hw hN 1 M
  have reg := combinedWallMark_regular (by omega : 0<d) hw hN μ t δ W r hr hW m Z
    (fun j => (hZc j).measurable) hZ₀ hZread
  have hTi := combinedWallMark_rotated_moment (by omega : 0<d) hw hN ht ht₁ hW hA hB
    p hp m Z hZc hZ₀ hZI hm
  apply Hprob ht htl.2.le ht₁ hN o δ T
  · exact rotatedMarkEnvelope_measurable hw hN 1 M reg.1
  · intro j g
    exact (reg.2.1 j g).trans (original_le_rotatedMarkEnvelope hw hN 1 M reg.2.2 j g)
  · exact rotatedMarkEnvelope_local hw hN 1 M reg.2.2
  · intro j;apply (hTi j).trans;apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (by linarith : D≤D+1) (pow_nonneg ht.le 4)
  · filter_upwards [ae_field_in_square (Site d N) (by norm_num : (0:ℝ)<1)] with g hg
    simpa only [one_div,inv_inv] using observed_near_of_normal_mark (by omega : 0<d) hw₂' hN
      (inv_ne_zero ht.ne') μ δ r hr c C W hW m Z hZ₀ hZread (fun j => (hZc j).measurable)
      (by simpa only [one_div,inv_inv] using hnorm) g (fun x i => abs_le.mpr (hg x i)) o

end
end RFHeisenberg
