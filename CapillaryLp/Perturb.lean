import CapillaryLp.Radius

/-! # Small variations that preserve the boundary condition -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

theorem pos_unit_iff : (∀ a : E n, a ≠ 0 → 0 < D2 u x a a) ↔ ∀ a : E n, ‖a‖ = 1 → 0 < D2 u x a a := by
  refine ⟨fun h a ha => h a (norm_pos_iff.mp (by rw [ha]; norm_num)),?_⟩
  intro h a ha
  have he := h (‖a‖⁻¹ • a) (by simp [ha])
  simp at he
  have hp := norm_pos_iff.mpr ha
  field_simp at he
  simpa using he

set_option maxHeartbeats 800000 in
theorem Cap.vary (hu : Cap R u) (hp : Positive R u) (hv : C2 R v) (hr : Robin R v) :
    ∀ᶠ t : ℝ in 𝓝 0, Cap R (u + t • v) ∧ Positive R (u + t • v) := by
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ disk n R, 0 < u x + t * v x := by
    refine (disk_compact n R).eventually_forall_of_forall_eventually ?_
    intro x hx
    have hc : ContinuousAt (fun p : ℝ × E n => u p.2 + p.1 * v p.2) (0,x) :=
      ((hu.reg _ hx).continuousAt.comp continuousAt_snd).add
        (continuousAt_fst.mul ((hv _ hx).continuousAt.comp continuousAt_snd))
    exact hc.eventually (lt_mem_nhds (by simpa using hp x hx))
  let S := disk n R ×ˢ sphere (0:E n) 1
  have hc : IsCompact S := (disk_compact n R).prod (isCompact_sphere _ _)
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ S, 0 < D2 u p.1 p.2 p.2 + t * D2 v p.1 p.2 p.2 := by
    refine hc.eventually_forall_of_forall_eventually ?_
    intro p hp
    have hd (g : E n → ℝ) (hg : C2 R g) :
        ContinuousAt (fun z : ℝ × E n × E n => D2 g z.2.1 z.2.2 z.2.2) (0,p) :=
      (((cd2_D2_cont (hg _ hp.1)).comp (f := fun z : ℝ × E n × E n => z.2.1)
        continuousAt_snd.fst).clm_apply continuousAt_snd.snd).clm_apply continuousAt_snd.snd
    have he := (hd _ hu.reg).add (continuousAt_fst.mul (hd _ hv))
    exact he.eventually (lt_mem_nhds (by
      simpa using hu.pos _ hp.1 p.2 (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hp.2]; norm_num))))
  filter_upwards [h1,h2] with t ht ht'
  have hv' : C2 R (t • v) := fun _ hx => contDiffAt_const.smul (hv _ hx)
  refine ⟨⟨fun _ hx => (hu.reg _ hx).add (hv' _ hx),?_,?_⟩,ht⟩
  · intro x hx
    apply pos_unit_iff.mpr
    intro a ha
    rw [D2_add (hu.reg _ hx) (hv' _ hx),D2_smul (hv _ hx)]
    exact ht' (x,a) ⟨hx,mem_sphere_zero_iff_norm.mpr ha⟩
  · intro x hx
    have hm := mem_disk.mpr hx.le
    rw [fderiv_add (hu.reg.diff hm) (hv'.diff hm),fderiv_const_smul (hv.diff hm)]
    change fderiv ℝ u x x + t * fderiv ℝ v x x = u x + t * v x
    rw [hu.robin _ hx,hr _ hx]

theorem Cap.perturb (hu : Cap R u) (hp : Positive R u) (hv : C2 R v) (hr : Robin R v) :
    ∃ t : ℝ, 0 < t ∧ Cap R (u + t • v) ∧ Positive R (u + t • v) := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  exact (ht.and ((hu.vary hp hv hr).filter_mono nhdsWithin_le_nhds)).exists


end CapillaryLp

