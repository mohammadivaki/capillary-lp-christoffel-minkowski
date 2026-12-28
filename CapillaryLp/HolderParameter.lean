import CapillaryLp.DiskFields
import Mathlib.Analysis.Calculus.MeanValue

/-! # Differentiation of a family in the Hölder norm -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {s : Set X} {t z : X} {D : X → X →L[ℝ] Y} {f : X → Y}
  {m : ℕ}

theorem scalar_remainder {c : ℝ} (L : Y →L[ℝ] ℝ)
    (hs : Convex ℝ s) (ht : t ∈ s) (hz : z ∈ s) (hc : ∀ b ∈ s, ‖D b - D t‖ ≤ c)
    (hf : ∀ b ∈ s, HasFDerivAt (fun r => L (f r)) (L ∘L D b) b) :
    ‖L (f z - f t - D t (z-t))‖ ≤ ‖L‖ * c * ‖z-t‖ := by
  let G (r : X) := L (f r) - (L ∘L D t) r
  have hd (b : X) (hb : b ∈ s) :
      HasFDerivWithinAt G (L ∘L (D b - D t)) s b := by
    rw [ContinuousLinearMap.comp_sub]
    exact ((hf _ hb).sub (L ∘L D t).hasFDerivAt).hasFDerivWithinAt
  have hl (b : X) (hb : b ∈ s) : ‖L ∘L (D b - D t)‖ ≤ ‖L‖ * c :=
    (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hc _ hb) (norm_nonneg _))
  have he : L (f z - f t - D t (z-t)) = G z - G t := by
    simp only [G,map_sub,ContinuousLinearMap.comp_apply]
    abel
  rw [he]
  exact hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hl ht hz

variable {F : X → H n R α ℝ} {A : X → X →L[ℝ] H n R α ℝ}

theorem holder_deriv (ha : ContinuousAt A t)
    (hf : ∀ᶠ b in 𝓝 t, ∀ p : disk n R,
      HasFDerivAt (fun r => F r p) (HolderSpace.evalCLM p ∘L A b) b) :
    HasFDerivAt F (A t) t := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    ((Metric.continuousAt_iff'.mp ha _ (half_pos hε)).and hf)
  let L : disk n R → H n R α ℝ →L[ℝ] ℝ := HolderSpace.evalCLM
  have hc (b : X) (hb : b ∈ ball t r) : ‖A b - A t‖ ≤ ε/2 := by
    rw [← dist_eq_norm]; exact (h hb).1.le
  filter_upwards [ball_mem_nhds t hr] with z hz
  let B := ε/2 * ‖z-t‖
  have hb : 0 ≤ B := by unfold B; positivity
  refine le_trans (HolderSpace.norm_le_of_norm_le_of_norm_sub_le hb hb ?_ ?_) ?_
  · intro p
    have hh := scalar_remainder (f:=F) (L p) (convex_ball t r) (mem_ball_self hr) hz hc
      (fun _ hu => (h hu).2 p)
    refine hh.trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left hb (HolderSpace.norm_evalCLM_le_one p)
  · intro p q
    have hh := scalar_remainder (f:=F) (L p - L q) (convex_ball t r) (mem_ball_self hr) hz hc
      (fun _ hu => ((h hu).2 p).sub ((h hu).2 q))
    have hL : ‖L p - L q‖ ≤ dist p q ^ (α:ℝ) := by
      simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using
        (HolderSpace.holderWith_evalCLM (Y:=ℝ) (α:=α)).dist_le p q
    refine hh.trans ?_
    rw [mul_assoc,mul_comm]
    exact mul_le_mul_of_nonneg_left hL hb
  · unfold B; exact le_of_eq (by ring)

theorem holder_succ (ha : ContDiffAt ℝ (m : WithTop ℕ∞) A t)
    (hf : ∀ᶠ b in 𝓝 t, ∀ p : disk n R,
      HasFDerivAt (fun r => F r p) (HolderSpace.evalCLM p ∘L A b) b) :
    ContDiffAt ℝ (m+1 : WithTop ℕ∞) F t := by
  refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨A,?_,ha⟩
  have h : ∀ᶠ b in 𝓝 t, HasFDerivAt F (A b) b := by
    filter_upwards [ha.eventually (by simp),eventually_eventually_nhds.mpr hf] with b hb hb'
    exact holder_deriv hb.continuousAt hb'
  exact ⟨_,h,fun _ hb => hb⟩

end CapillaryLp.DiskSpace

