import CapillaryLp.CapillaryMeasure

/-! # The rim and the open cap, Remark 2.8 -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory Steiner
open scoped ENNReal

variable {K : Solid (n+1)} {z p : Space n} {S : Set (E n)} {k j : ℕ} {r : ℝ}

variable {f g : E n → ℝ} {e : E n → E (n+1)} {W : Set (E (n+1))}

theorem sphere_null (hn : 0 < n) (R : ℝ) : volume (sphere (0 : E n) R) = 0 := by
  let : NeZero n := ⟨hn.ne'⟩
  exact Measure.addHaar_sphere _ _ _

theorem push_rim_null (hn : 0 < n) (he : MeasurableEmbedding e) (R : ℝ) (f : E n → ℝ) :
    push R e f (e '' sphere 0 R) = 0 := by
  rw [push,he.map_apply,Set.preimage_image_eq _ he.injective]
  exact withDensity_absolutelyContinuous _ _
    (Measure.restrict_le_self (μ:=volume) (s:=disk n R) (sphere 0 R) |>.trans_eq
      (sphere_null hn R) |>.antisymm bot_le)

theorem Patch.rim_null (h : Patch K R u) (hn : 0 < n) (hu : Cap R u) (hk : k ≤ n) :
    areaMeasure K k (direction '' sphere 0 R) = 0 := by
  have hh := push_rim_null hn (direction_meas n) R (fun x => w x * area k u x)
  rw [push_classical h hu hk,Measure.restrict_apply
    ((direction_meas n).measurableSet_image' isClosed_sphere.measurableSet),
    normalCap,disk,inter_eq_self_of_subset_left (Set.image_mono sphere_subset_closedBall)] at hh
  exact hh

theorem Patch.open_cap (h : Patch K R u) (hn : 0 < n) (hu : Cap R u) (hk : k ≤ n) :
    (areaMeasure K k).restrict (normalCap n R) =
      (areaMeasure K k).restrict (direction '' ball 0 R) := by
  apply Measure.restrict_congr_set
  have h0 : ∀ᵐ q ∂areaMeasure K k, q ∉ direction '' sphere 0 R :=
    ae_iff.mpr (by simp only [not_not]; exact h.rim_null hn hu hk)
  filter_upwards [h0] with q hq
  refine ⟨?_,fun hq' => Set.image_mono ball_subset_closedBall hq'⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨x,mem_ball.mpr ((mem_closedBall.mp hx).lt_of_ne
    (fun he => hq ⟨x,mem_sphere.mpr he,rfl⟩)),rfl⟩

theorem remark_2_8 (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hk : k ≤ n) :
    capillaryMeasure R k u ≪ (μHE[n] : Measure (E (n+1))).restrict (translatedCap n R) ∧
    capillaryMeasure R k u (zeta R '' sphere 0 R) = 0 ∧
    capillaryMeasure R k u =
      (((areaMeasure (solid R u) k).restrict (direction '' ball 0 R)).map
        (shiftDown R)).withDensity (fun q => ENNReal.ofReal (capWeight R q)) := by
  have h := solid_patch hn hR hu
  refine ⟨capillary_ac hk R u,push_rim_null hn (zeta_meas n R) R _,?_⟩
  rw [← h.open_cap hn hu hk,h.capillary_weight hu hk]

end CapillaryLp

