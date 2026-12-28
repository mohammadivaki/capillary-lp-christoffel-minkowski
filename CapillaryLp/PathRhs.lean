import CapillaryLp.Path
import CapillaryLp.DataRegular
import CapillaryLp.InteriorLower

/-! # A bound for the radial derivative of the density at the rim -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}


variable {k : ℕ} {p t δ M : ℝ} {S : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}

abbrev BasePoint (n : ℕ) := ℝ × E n × ℝ

def pathRhs (k : ℕ) (Q : ℝ → ℝ) (Φ : ℝ → E n → ℝ) (z : BasePoint n) :=
  rhs k (Q z.1) (Φ z.1) z.2.1 z.2.2

theorem DataPath.rhs_cd (h : DataPath R p S Q Φ) (hk : k ≤ n)
    (ht : t ∈ S) (hx : x ∈ disk n R) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (pathRhs k Q Φ) (t,x,r) := by
  let z := (t,x,r)
  have he : ContDiffAt ℝ 2 (fun p : BasePoint n => Φ p.1 p.2.1) z :=
    (h.data t ht x hx).comp (g := Function.uncurry Φ) z
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  exact cd_rhs (F := fun p : BasePoint n => Φ p.1) (Q := fun p => Q p.1)
    (X := fun p => p.2.1) (V := fun p => p.2.2) (p := z) hk
    contDiffAt_snd.fst contDiffAt_snd.snd ((h.exponent t ht).comp z contDiffAt_fst) he hr

theorem DataPath.rim_derivative (h : DataPath R p S Q Φ) (hR : 0 < R) (hk : k ≤ n)
    (ht : t ∈ S) (hu : Solves R k (Q t) (Φ t) u) (hx : ‖x‖ = R)
    (hc : ContDiffAt ℝ 3 u x) :
    fderiv ℝ (area k u) x x = fderiv ℝ (pathRhs k Q Φ) (t,x,u x) (0,x,u x) := by
  let g (y : E n) := (t,y,u y)
  have hm := mem_disk.mpr hx.le
  have hd : DifferentiableAt ℝ g x :=
    (differentiableAt_const t).prodMk (differentiableAt_id.prodMk (hu.cap.reg.diff hm))
  have hr : DifferentiableAt ℝ (pathRhs k Q Φ) (g x) :=
    (h.rhs_cd hk ht hm (hu.pos x hm)).differentiableAt (by norm_num)
  have he : EqOn (area k u) (pathRhs k Q Φ ∘ g) (disk n R) :=
    fun _ hy => hu.area_eq hk hy
  have hg : fderiv ℝ g x x = (0,x,u x) := by
    have hh := ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hu.cap.reg.diff hm).hasFDerivAt)).fderiv
    rw [show fderiv ℝ g x = _ from hh]
    simp [hu.cap.robin x hx]
  rw [disk_deriv_eq hR hm ((cd3_area hc k).differentiableAt one_ne_zero) (hr.comp x hd) he,
    fderiv_comp _ hr hd,ContinuousLinearMap.comp_apply,hg]

theorem DataPath.rhs_bound (h : DataPath R p S Q Φ) (hk : k ≤ n) (hδ : 0 < δ) (M : ℝ) :
    ∃ c J : ℝ, 1 ≤ c ∧ 0 ≤ J ∧ ∀ t ∈ S, ∀ x ∈ disk n R, ∀ r ∈ Icc δ M,
      rhs k (Q t) (Φ t) x r ≤ c * (Hess w x).det ∧
      fderiv ℝ (pathRhs k Q Φ) (t,x,r) (0,x,r) ≤ J * rhs k (Q t) (Φ t) x r := by
  let D : Set (BasePoint n) := S ×ˢ disk n R ×ˢ Icc δ M
  let G := pathRhs k Q Φ
  have hs : IsCompact D := h.compact.prod ((disk_compact n R).prod isCompact_Icc)
  have hc : ∀ z ∈ D, ContDiffAt ℝ 2 G z :=
    fun z hz => h.rhs_cd hk hz.1 hz.2.1 (hδ.trans_le hz.2.2.1)
  have hg : ContinuousOn G D := fun z hz => (hc z hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun z : BasePoint n => (Hess w z.2.1).det) D :=
    (det_w_cont n R).comp (continuous_snd.fst.continuousOn) (fun _ hz => hz.2.1)
  have hf : ContinuousOn (fderiv ℝ G) D :=
    fun z hz => ((hc z hz).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hl : ContinuousOn (fun z : BasePoint n => ((0:ℝ),z.2.1,z.2.2)) D := by fun_prop
  have hp : ∀ z ∈ D, G z ≠ 0 :=
    fun z hz => (rhs_pos hk (h.pos _ hz.1 _ hz.2.1) (hδ.trans_le hz.2.2.1) _).ne'
  obtain ⟨B,hB⟩ := hs.bddAbove_image (hg.div hd (fun _ _ => (Hess_w_pos _).det_pos.ne'))
  obtain ⟨C,hC⟩ := hs.bddAbove_image ((hf.clm_apply hl).div hg hp)
  refine ⟨max B 1,max C 0,le_max_right _ _,le_max_right _ _,?_⟩
  intro t ht x hx r hr
  have hm : (t,x,r) ∈ D := ⟨ht,hx,hr⟩
  have ha := rhs_pos hk (h.pos t ht x hx) (hδ.trans_le hr.1) (Q t)
  exact ⟨(div_le_iff₀ (Hess_w_pos x).det_pos).mp
    (le_trans (hB ⟨(t,x,r),hm,rfl⟩) (le_max_left _ _)),
    (div_le_iff₀ ha).mp (le_trans (hC ⟨(t,x,r),hm,rfl⟩) (le_max_left _ _))⟩

end CapillaryLp

