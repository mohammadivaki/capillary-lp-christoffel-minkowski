import CapillaryLp.LLNInteriorChain

/-! # The interior equation as a smooth function of the derivatives of the support -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open Wide

variable {ι : Type} {n k : ℕ} {θ : ℝ} {α : ℝ≥0} {z : E n}
    {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}
    {U : ι → E n → ℝ} {u : E n → ℝ}

def jetInterior (k : ℕ) (u : E n → ℝ) (z : E n) :=
  jetValue k (inverseChangeChart z)
    (chartHessian (inverseChangeChart z) (u z) (fderiv ℝ u z) (Hess u z))

namespace Interior

abbrev FirstJet (n : ℕ) := E n × ℝ × (E n →L[ℝ] ℝ)

def first (u : E n → ℝ) (z : E n) : FirstJet n :=
  (inverseChangeChart z, u z, fderiv ℝ u z)

def equation (k : ℕ) (q : FirstJet n × Bil n) :=
  jetValue k q.1.1 (chartHessian q.1.1 q.1.2.1 q.1.2.2 (matOf n q.2))

theorem jetInterior_eq (k : ℕ) (u : E n → ℝ) :
    jetInterior k u = equation k ∘ pair (first u) (D2 u) := rfl

theorem lower_smooth (n : ℕ) :
    ContDiff ℝ ∞ (fun q : FirstJet n => lowerHessian q.1 q.2.1 q.2.2) := by
  have hc : ContDiff ℝ ∞ (changeChart (n:=n)) := contDiff_iff_contDiffAt.mpr changeChart_smooth
  have hc' := hc.fderiv_right (m:=∞) (by simp)
  have hc'' := hc'.fderiv_right (m:=∞) (by simp)
  have hw : ContDiff ℝ ∞ (w (n:=n)) := w_smooth
  have hw' := hw.fderiv_right (m:=∞) (by simp)
  have hw'' := hw'.fderiv_right (m:=∞) (by simp)
  apply Frozen.matrix_smooth
  intro i j
  have hx : ContDiff ℝ ∞ (fun q : FirstJet n => q.1) := contDiff_fst
  have hp : ContDiff ℝ ∞ (fun q : FirstJet n => q.2.2) := contDiff_snd.snd
  have hz (i : Fin n) := hp.clm_apply ((hc'.comp hx).clm_apply (contDiff_const (c:=e i)))
  have ht (i : Fin n) := (hw'.comp hx).clm_apply (contDiff_const (c:=e i))
  have hd := hp.clm_apply (((hc''.comp hx).clm_apply (contDiff_const (c:=e i))).clm_apply
    (contDiff_const (c:=e j)))
  have he := ((hw''.comp hx).clm_apply (contDiff_const (c:=e i))).clm_apply
    (contDiff_const (c:=e j))
  exact ((((hw.comp hx).mul hd).add ((ht i).mul (hz j))).add ((ht j).mul (hz i))).add
    (he.mul contDiff_snd.fst)

set_option maxHeartbeats 600000 in
theorem equation_smooth (n k : ℕ) : ContDiff ℝ ∞ (equation (n:=n) k) := by
  have hc : ContDiff ℝ ∞ (changeChart (n:=n)) := contDiff_iff_contDiffAt.mpr changeChart_smooth
  have hx : ContDiff ℝ ∞ (fun q : FirstJet n × Bil n => q.1.1) := contDiff_fst.fst
  have hD := ((conjugate_cd n).comp ((hc.fderiv_right (m:=∞) (by simp)).comp hx)).clm_apply
    ((matOf n).contDiff.comp contDiff_snd)
  have hL := (lower_smooth n).comp (contDiff_fst (F:=Bil n))
  have hs := Frozen.scale_smooth (Y:=Mat n) (w_smooth.comp hx) hD
  have hh := hL.add hs
  have hv := (Frozen.equationJet_smooth n k).comp (hx.prodMk hh)
  exact hv

theorem first_c2 (hθ : Acute θ) (hu : C4 (radius θ) u) (hz : z ∈ disk n (radius θ)) :
    ContDiffAt ℝ 2 (first u) z :=
  ((inverseChangeChart_smooth hθ hz).of_le (by simp)).prodMk
    ((hu.c3.c2 z hz).prodMk ((hu z hz).fderiv_right (by norm_num)))

theorem first_regular (hθ : Acute θ) (ha : 0 < α) (ha' : α ≤ 1)
    (hu : ∀ i, C4 (radius θ) (U i)) (H : UniformRegular (radius θ) α 4 U) :
    UniformRegular (radius θ) α 3 (fun i => first (U i)) := by
  have hs : Smooth (radius θ) (inverseChangeChart (n:=n)) :=
    fun _ hz => inverseChangeChart_smooth hθ hz
  have hg := UniformRegular.fixed (ι:=ι) (regular_smooth ha' hs 3) ha
  have hd := H.diff (radius_pos (of_acute hθ)) (fun i _ hx => (hu i).c3.c2.diff hx)
  exact hg.prod (H.down.prod hd)

theorem second_regular (hθ : Acute θ) (hu : ∀ i, C4 (radius θ) (U i))
    (H : UniformRegular (radius θ) α 4 U) :
    UniformRegular (radius θ) α 2 (fun i => D2 (U i)) := by
  have hR := radius_pos (of_acute hθ)
  have hd := H.diff hR (fun i _ hx => (hu i).c3.c2.diff hx)
  exact hd.diff hR (fun i _ hx => (hu i).c3.c2.diffD hx)

theorem equation_vertical (O : Operators M N k) (hθ : Acute θ) {s : M.Even}
    (hu : C2 (radius θ) u)
    (he : EqOn (M.function s) (u ∘ changeChart) (disk n (Real.tan θ)))
    (hz : z ∈ disk n (radius θ)) (B : Bil n) :
    vertical (equation k) (pair (first u) (D2 u) z) B = A O s z (matOf n B) := by
  let T := ContinuousLinearMap.inr ℝ (FirstJet n) (Bil n)
  have hd : HasFDerivAt (fun D => (first u z,D)) T (D2 u z) := by
    exact (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hv := (((equation_smooth n k).differentiable (by simp)) _).hasFDerivAt.comp _ hd
  have hh := A_derivative O hθ hu he hz 0
  simp only [sub_zero] at hh
  have hr := hh.comp (D2 u z) (matOf n).hasFDerivAt
  exact DFunLike.congr_fun (hv.unique hr) B

end Interior
end CapillaryLp.DiskSpace.LLN
