import CapillaryLp.RobinPair
import CapillaryLp.StereoLift
import CapillaryLp.FredholmZero

/-! # The Fredholm index of the full even pair in Lemma 6.1 -/

noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal ContDiff

namespace CapillaryLp.DiskSpace

open Wide HolderModel CapillaryLp.DiskSpace.LLN
open CapillaryLp.LLN

variable {n k : ℕ} {θ d : ℝ} {α : ℝ≥0} {u : E n → ℝ}
    {M : HolderModel n (Real.tan θ) α 2 ℝ} {N : HolderModel n (Real.tan θ) α 0 ℝ}
    {J : HolderModel n (Real.tan θ) α 1 ℝ}
    {L : M.Even →L[ℝ] N.Even × J.Boundary}

namespace RobinPair

/-- In stereographic coordinates the boundary component is −M, where M
has the inward oblique vector field of Lemma 6.1. -/
theorem stereo_boundary (hL : RobinPair M N J k u d L) (hθ : Acute θ)
    (hr : RangeCondition (Real.tan θ) α)
    (V : HolderModel n (radius θ) α 2 ℝ) (W : HolderModel n (radius θ) α 1 ℝ)
    {A : M.Even ≃L[ℝ] M.Even}
    (hA : ∀ y, EqOn (M.function (A y)) (CapillaryLp.lift (M.function y)) (disk n (Real.tan θ)))
    (y : M.Even) (z : Rim n (radius θ)) :
    W.boundaryAt z (stereoTrace J W hθ hr.low hr.high.le (L (A y)).2) =
      -inwardRobin V z (stereoPull M V hθ hr.low hr.high.le y) := by
  obtain ⟨s,hs,_,_,hy⟩ := M.representative hr (by decide) y
  have hc : C2 (Real.tan θ) (CapillaryLp.lift s) := fun x hx => (w_cd2 x).mul (hs _ hx)
  have he : EqOn (M.function (A y)) (CapillaryLp.lift s) (disk n (Real.tan θ)) :=
    fun x hx => (hA y hx).trans (congrArg (w x * ·) (hy hx))
  have hz := mem_disk.mpr (inverseChangeChart_rim hθ z.property).le
  rw [stereoTrace_apply,(hL.eval _ _ hc he).2,inwardRobin_apply,
    stereoPull_mu M V hθ hr.low hr.high.le (by decide) y z.property,
    stereoPull_apply M V hθ hr.low hr.high.le y (mem_disk.mpr z.property.le),
    M.grad_eq hr.pos (by decide) hy hs hz,hy hz]
  simp only [toAffineRim]
  rw [boundary_spherical hr.pos (hs.diff hz),
    show Real.cot θ = (Real.tan θ)⁻¹ by
      rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div]]
  ring

theorem boundary_onto (hL : RobinPair M N J k u d L) (hθ : Acute θ)
    (hr : RangeCondition (Real.tan θ) α)
    (V : HolderModel n (radius θ) α 2 ℝ) (W : HolderModel n (radius θ) α 1 ℝ)
    {A : M.Even ≃L[ℝ] M.Even}
    (hA : ∀ y, EqOn (M.function (A y)) (CapillaryLp.lift (M.function y)) (disk n (Real.tan θ)))
    (g : J.Boundary) : ∃ z, (L z).2 = g := by
  let T := stereoTrace J W hθ hr.low hr.high.le
  obtain ⟨s,hs⟩ := inwardRobin_surjective V W hθ hr.low hr.high (T g)
  obtain ⟨y,rfl⟩ := (stereoPull M V hθ hr.low hr.high.le).surjective s
  exact ⟨A y,T.injective (W.boundary_ext fun z =>
    (hL.stereo_boundary hθ hr V W hA y z).trans (hs z))⟩

/-- The domain consists of all even functions of order two. The two
components of the target have orders zero and one, respectively. -/
def stereo (hθ : Acute θ) (hr : RangeCondition (Real.tan θ) α)
    (V : HolderModel n (radius θ) α 2 ℝ) (G : HolderModel n (radius θ) α 0 ℝ)
    (W : HolderModel n (radius θ) α 1 ℝ) (A : M.Even ≃L[ℝ] M.Even)
    (P : M.Even →L[ℝ] N.Even × J.Boundary) :
    V.Even →L[ℝ] G.Even × W.Boundary :=
  ((stereoPull N G hθ hr.low hr.high.le).prodCongr
    (stereoTrace J W hθ hr.low hr.high.le)).toContinuousLinearMap ∘L P ∘L
      ((stereoPull M V hθ hr.low hr.high.le).symm.trans A).toContinuousLinearMap

/-- The full pair (L,−M) has index zero on the closed even spaces.
The shift acts on the interior equation and preserves the boundary operator. -/
theorem full_fredholm (hL : RobinPair M N J k u 0 L) (h : Background (Real.tan θ) k u)
    (hθ : Acute θ) (hr : RangeCondition (Real.tan θ) α)
    (V : HolderModel n (radius θ) α 2 ℝ) (G : HolderModel n (radius θ) α 0 ℝ)
    (W : HolderModel n (radius θ) α 1 ℝ)
    {A : M.Even ≃L[ℝ] M.Even}
    (hA : ∀ y, EqOn (M.function (A y)) (CapillaryLp.lift (M.function y)) (disk n (Real.tan θ))) :
    FredholmZero (stereo hθ hr V G W A L) := by
  let d : ℝ := k/2
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k from h.low)
  obtain ⟨B,hB,hb,hc⟩ := hL.compact_shift h hr d
  have hi := hB.shifted_inverse h hr (half_pos hk) (half_lt_self hk) fun g => by
    obtain ⟨z,hz⟩ := hL.boundary_onto hθ hr V W hA g
    exact ⟨z,(hb z).trans hz⟩
  let I := (stereoPull M V hθ hr.low hr.high.le).symm.trans A
  let T := (stereoPull N G hθ hr.low hr.high.le).prodCongr
    (stereoTrace J W hθ hr.low hr.high.le)
  have hi' : (stereo hθ hr V G W A B).IsInvertible :=
    ContinuousLinearMap.isInvertible_iff_bijective.mpr
      (T.bijective.comp (hi.bijective.comp I.bijective))
  refine fredholm_zero hi' ?_
  have he : stereo hθ hr V G W A B - stereo hθ hr V G W A L =
      T.toContinuousLinearMap ∘L (B - L) ∘L I.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun z => ?_
    exact (map_sub T (B (I z)) (L (I z))).symm
  rw [he]
  exact (hc.comp_clm I.toContinuousLinearMap).clm_comp T.toContinuousLinearMap

/-- Apply the kernel theorem after computing the Fredholm index. -/
theorem full_isomorphism (hL : RobinPair M N J k u 0 L) (h : Background (Real.tan θ) k u)
    (hθ : Acute θ) (hr : RangeCondition (Real.tan θ) α)
    (V : HolderModel n (radius θ) α 2 ℝ) (G : HolderModel n (radius θ) α 0 ℝ)
    (W : HolderModel n (radius θ) α 1 ℝ) : L.IsInvertible := by
  obtain ⟨A,hA⟩ := M.multiply hr (u:=w) (fun _ _ => w_smooth.contDiffAt)
    (fun x _ => w_pos x) (fun x _ => w_neg x)
  have hf := hL.full_fredholm h hθ hr V G W (A:=A) hA
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k from h.low)
  let I := (stereoPull M V hθ hr.low hr.high.le).symm.trans A
  let T := (stereoPull N G hθ hr.low hr.high.le).prodCongr
    (stereoTrace J W hθ hr.low hr.high.le)
  have hi := hL.injective h hr le_rfl hk
  have hiso := hf.isInvertible (T.injective.comp (hi.comp I.injective))
  refine ContinuousLinearMap.isInvertible_iff_bijective.mpr ⟨hi,fun y => ?_⟩
  obtain ⟨z,hz⟩ := hiso.bijective.2 (T y)
  exact ⟨I z,T.injective hz⟩

end RobinPair

end CapillaryLp.DiskSpace
