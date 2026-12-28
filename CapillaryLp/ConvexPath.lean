import CapillaryLp.Continuation

/-! # Convexity of the transformed data under interpolation -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}
variable {k : ℕ} {a b t p q θ : ℝ} {φ f g : E n → ℝ}

theorem datum_w (R : ℝ) (n : ℕ) : ConvexDatum R (w (n:=n)) := by
  refine ⟨fun x _ => w_cd2 x,fun _ _ => w_pos _,?_,?_⟩
  · intro x _ v
    rw [← form_Hess (w_cd2 x)]
    exact form_nn (Hess_w_pos x).posSemidef v
  · intro x _
    have hp := w_pos x
    rw [height,D_w,real_inner_self_eq_norm_sq,sub_nonneg,div_le_iff₀ hp,← sq,w_sq]
    linarith

theorem ConvexDatum.congr (hu : ConvexDatum R u) (hR : 0 < R) (hv : C2 R v)
    (he : EqOn u v (disk n R)) : ConvexDatum R v := by
  refine ⟨hv,fun _ hx => (hu.pos _ hx).trans_eq (he hx),?_,?_⟩
  · intro x hx a
    rw [← EK.D2_eq hR hu.reg hv he hx]
    exact hu.convex _ hx _
  · intro x hx
    have hm := mem_disk.mpr hx.le
    rw [height,← disk_deriv_eq hR hm (hu.reg.diff hm) (hv.diff hm) he,← he hm]
    exact hu.boundary _ hx

theorem positive_mix (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a+b) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) : 0 < a*x + b*y := by
  rcases ha.eq_or_lt with he|hl
  · rw [← he] at hs ⊢
    simpa using mul_pos (show 0 < b by linarith) hy
  exact add_pos_of_pos_of_nonneg (mul_pos hl hx) (mul_nonneg hb hy.le)

theorem ConvexDatum.mix (hu : ConvexDatum R u) (hv : ConvexDatum R v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a+b) :
    ConvexDatum R (a • u + b • v) := by
  have hc : C2 R (a • u) := fun _ hx => contDiffAt_const.smul (hu.reg _ hx)
  have hd : C2 R (b • v) := fun _ hx => contDiffAt_const.smul (hv.reg _ hx)
  refine ⟨fun _ hx => (hc _ hx).add (hd _ hx),fun _ hx =>
    positive_mix ha hb hs (hu.pos _ hx) (hv.pos _ hx),?_,?_⟩
  · intro x hx c
    rw [D2_add (hc _ hx) (hd _ hx),D2_smul (hu.reg _ hx),D2_smul (hv.reg _ hx)]
    change 0 ≤ a * D2 u x c c + b * D2 v x c c
    exact add_nonneg (mul_nonneg ha (hu.convex _ hx _)) (mul_nonneg hb (hv.convex _ hx _))
  · intro x hx
    have hm := mem_disk.mpr hx.le
    have he : height (a • u + b • v) x = a * height u x + b * height v x := by
      rw [height,height,height,fderiv_add (hc.diff hm) (hd.diff hm),
        fderiv_const_smul (hu.reg.diff hm),fderiv_const_smul (hv.reg.diff hm)]
      simp
      ring
    rw [he]
    exact add_nonneg (mul_nonneg ha (hu.boundary _ hx)) (mul_nonneg hb (hv.boundary _ hx))

def blend (a : ℝ) (f : E n → ℝ) (t : ℝ) (x : E n) := (1-t) * a + t * f x

theorem mix_coeff (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ (1-t)*a ∧ 0 < (1-t)*a + t := by
  have hn := mul_nonneg (sub_nonneg.mpr ht.2) ha.le
  refine ⟨hn,?_⟩
  rcases ht.1.eq_or_lt with he|he
  · rw [← he]; simpa
  exact add_pos_of_nonneg_of_pos hn he

theorem blend_pos (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1) (hf : Positive R f) :
    Positive R (blend a f t) := fun _ hx => positive_mix (sub_nonneg.mpr ht.2) ht.1
      (by linarith) ha (hf _ hx)

theorem blend_datum (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1) (hf : ConvexDatum R (lift f)) :
    ConvexDatum R (lift (blend a f t)) := by
  have he : lift (blend a f t) = ((1-t)*a) • w + t • lift f := by
    ext x
    simp [lift,blend]
    ring
  rw [he]
  exact (datum_w _ _).mix hf (mix_coeff ha ht).1 ht.1 (mix_coeff ha ht).2

end CapillaryLp

