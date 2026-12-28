import CapillaryLp.RankContinuity

/-! # A differential inequality for positive lower tests -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise


variable {k : ℕ} {a b : E n} {d q θ : ℝ} {φ f s ψ : E n → ℝ}

variable {X : Type*} [TopologicalSpace X] {p : X}
  {l m z : X → E n} {r t : X → ℝ} {A : X → Mat n}

namespace RankEquation

set_option maxHeartbeats 1000000 in
theorem cont_expansion (h : RankEquation R k d f u) (hl : ContinuousAt l p)
    (hm : ContinuousAt m p) (hr : ContinuousAt r p) (ht : ContinuousAt t p)
    (hz : ContinuousAt z p) (hx : l p ∈ disk n R) (hne : m p ≠ 0) :
    ContinuousAt (fun y => expansion k u (l y) (m y) (r y) (t y) (z y)) p := by
  let L (y : X) := (l y,Hess u (l y))
  have hu := cd4_Hess (h.reg _ hx)
  have hc : ContinuousAt L p := hl.prodMk (hu.continuousAt.comp hl)
  have hg : ContDiffAt ℝ 2 (operator k) (L p) := recipSigma_cd (h.level _ hx)
  have hD := (cd2_D_cont hg).comp (f := L) hc
  have hQ := (cd2_DD_cont hg).comp (f := L) hc
  have hb := ((cd2_D_cont hu).comp hl).clm_apply hm
  have ho := cont_omitted hl hm ht hz hne
  have hv := cont_symOuter (cont_act (cont_hw hl) hm) ((drift_cd (l p)).continuousAt.comp hl)
  have h0 : ContinuousAt (fun _ : X => (0:E n)) p := continuousAt_const
  have h1 := (hQ.clm_apply (hm.prodMk (hb.add hb))).clm_apply (h0.prodMk (ht.smul hv))
  have h2 := hD.clm_apply (h0.prodMk (cont_firstPart hl hm ht hz))
  have h3 := (hQ.clm_apply (h0.prodMk ((hb.add hb).sub (hr.smul ho)))).clm_apply (h0.prodMk ho)
  exact (h1.add h2).add h3

set_option maxHeartbeats 600000 in
theorem cont_rankCoeff (h : RankEquation R k d f u) (hl : ContinuousAt l p)
    (hm : ContinuousAt m p) (hr : ContinuousAt r p) (ht : ContinuousAt t p)
    (hz : ContinuousAt z p) (hx : l p ∈ disk n R) (hne : m p ≠ 0) :
    ContinuousAt (fun y => rankCoeff k d f u (l y) (m y) (r y) (t y) (z y)) p := by
  have hp := cont_wPair hl hm
  have h1 := h.cont_expansion hl hm hr ht hz hx hne
  have h2 := ((((h.rhs_cd hx).continuousAt.comp hl).mul (continuousAt_const (y := d))).div
    ((h.reg _ hx).continuousAt.comp hl) (h.pos _ hx).ne').mul (ht.mul hp)
  have hs : ContinuousAt (fun y => Hess u (l y)) p := (cd4_Hess (h.reg _ hx)).continuousAt.comp hl
  have h3 := (cont_lin hl hs (h.level _ hx)).clm_apply (cont_productPart hl hm ht hz)
  exact (((h1.add h2).sub h3).div hp (D2_w_pos _ hne).ne')

end RankEquation


end CapillaryLp

