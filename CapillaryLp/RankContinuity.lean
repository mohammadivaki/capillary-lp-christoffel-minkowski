import CapillaryLp.RankCoefficient

/-! # Continuity of the terms in the scalar inequality -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise


variable {k : ℕ} {a b : E n} {d q θ : ℝ} {φ f s ψ : E n → ℝ}


theorem cd2_D_cont {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} {p : F}
    (h : ContDiffAt ℝ 2 g p) : ContinuousAt (fderiv ℝ g) p :=
  (h.fderiv_right (m := 1) (by norm_num)).continuousAt

theorem cd2_DD_cont {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} {p : F}
    (h : ContDiffAt ℝ 2 g p) : ContinuousAt (DD g) p :=
  ((h.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
    (by norm_num)).continuousAt

variable {X : Type*} [TopologicalSpace X] {p : X}
  {l m z : X → E n} {r t : X → ℝ} {A : X → Mat n}

theorem cont_symOuter (hl : ContinuousAt l p) (hm : ContinuousAt m p) :
    ContinuousAt (fun y => symOuter (l y) (m y)) p :=
  (((symTensor n).continuous.continuousAt.comp hl).clm_apply hm)

theorem cont_outer (hl : ContinuousAt l p) (hm : ContinuousAt m p) :
    ContinuousAt (fun y => outer (l y) (m y)) p :=
  (((tensor n).continuous.continuousAt.comp hl).clm_apply hm)

theorem cont_act (hA : ContinuousAt A p) (hl : ContinuousAt l p) :
    ContinuousAt (fun y => act (A y) (l y)) p :=
  (((action n).continuous.continuousAt.comp hA).clm_apply hl)

theorem cont_wPair (hl : ContinuousAt l p) (hm : ContinuousAt m p) :
    ContinuousAt (fun y => D2 w (l y) (m y) (m y)) p :=
  (((cd2_D2_cont (w_cd2 (l p))).comp hl).clm_apply hm).clm_apply hm

theorem cont_hw (hl : ContinuousAt l p) :
    ContinuousAt (fun y => Hess w (l y)) p :=
  (cd4_Hess (w_cd4 (l p))).continuousAt.comp hl

theorem cont_hwD (hl : ContinuousAt l p) (hm : ContinuousAt m p) :
    ContinuousAt (fun y => fderiv ℝ (Hess w) (l y) (m y)) p :=
  ((cd2_D_cont (cd4_Hess (w_cd4 (l p)))).comp hl).clm_apply hm

theorem cont_productPart (hl : ContinuousAt l p) (hm : ContinuousAt m p)
    (ht : ContinuousAt t p) (hz : ContinuousAt z p) :
    ContinuousAt (fun y => productPart (l y) (m y) (t y) (z y)) p :=
  (ht.smul ((((cd2_DD_cont (cd4_Hess (w_cd4 (l p)))).comp hl).clm_apply hm).clm_apply hm)).add
    (cont_symOuter hz (cont_act (cont_hwD hl hm) hm))

set_option maxHeartbeats 600000 in
theorem cont_omitted (hl : ContinuousAt l p) (hm : ContinuousAt m p)
    (ht : ContinuousAt t p) (hz : ContinuousAt z p) (hne : m p ≠ 0) :
    ContinuousAt (fun y => omitted (l y) (m y) (t y) (z y)) p := by
  have ha := cont_act (cont_hw hl) hm
  exact ((ht.smul (cont_hwD hl hm)).add (cont_symOuter ha hz)).sub
    (((hz.inner (𝕜 := ℝ) hm).div (cont_wPair hl hm) (D2_w_pos _ hne).ne').smul (cont_outer ha ha))

theorem cont_firstPart (hl : ContinuousAt l p) (hm : ContinuousAt m p)
    (ht : ContinuousAt t p) (hz : ContinuousAt z p) :
    ContinuousAt (fun y => firstPart (l y) (m y) (t y) (z y)) p := by
  have ha := ((cont_wPair hl hm).smul hz).add (ht.smul (cont_act (cont_hwD hl hm) hm))
  exact (cont_symOuter (ha.add ha) ((drift_cd (l p)).continuousAt.comp hl)).add
    (ht.smul (cont_symOuter (cont_act (cont_hw hl) hm)
      (((cd2_D_cont (drift_cd (l p))).comp hl).clm_apply hm)))

theorem cont_lin (hl : ContinuousAt l p) (hA : ContinuousAt A p)
    (hp : 0 < scaledSigma k (l p) (A p)) :
    ContinuousAt (fun y => lin k (l y) (A y)) p :=
  (lin_cd hp).continuousAt.comp (f := fun y => (l y,A y)) (hl.prodMk hA)


end CapillaryLp

