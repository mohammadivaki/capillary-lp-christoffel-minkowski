import CapillaryLp.CurvatureDerivative

/-! # The open convex set of positive strictly convex Robin supports -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {a : ℝ} {w₀ u v : Solution n R α} {z : Argument n R α}

structure Strict (u : Solution n R α) : Prop where
  cap : Cap R (lift u)
  pos : Pos u

theorem strict_of_eq (hR : 0 < R) {f : E n → ℝ} (hf : Cap R f) (hp : Positive R f)
    (hu : EqOn (lift u) f (disk n R)) : Strict u := by
  refine ⟨⟨lift_c2 hR _,?_,lift_robin hR _⟩,fun x hx => (hp x hx).trans_eq (hu hx).symm⟩
  intro x hx b hb
  rw [← form_Hess (lift_c2 hR u x hx),disk_Hess_eq hR (lift_c2 hR u) hf.reg hu hx,
    form_Hess (hf.reg x hx)]
  exact hf.pos x hx b hb

theorem exists_quad (n : ℕ) (hR : 0 < R) (ha : α ≤ 1) :
    ∃ b : Solution n R α, Strict b ∧ EqOn (lift b) (parabola R) (disk n R) := by
  have hc : ∀ x ∈ disk n R, ContDiffAt ℝ 3 (parabola R) x :=
    fun _ _ => ((quad_smooth n).of_le (by simp : (3:WithTop ℕ∞) ≤ ∞)).contDiffAt.add contDiffAt_const
  have he : EvenOn R (parabola (n:=n) R) := by intro x _; simp [parabola,quad]
  obtain ⟨b,hb⟩ := bundle_c3 ha hc (parabola_cap _ _).robin he
  exact ⟨b,strict_of_eq hR (parabola_cap _ _) (parabola_pos _ hR) hb,hb⟩

theorem Strict.mix (hu : Strict u) (hv : Strict v) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Strict ((1-t) • u + t • v) := by
  rcases ht.1.eq_or_lt with he|ht'
  · simpa [← he] using hu
  rcases ht.2.eq_or_lt with he|ht''
  · simpa [he] using hv
  refine ⟨?_,?_⟩
  · rw [map_add,map_smul,map_smul]
    exact (hu.cap.smul (sub_pos.mpr ht'')).add (hv.cap.smul ht')
  · intro x hx
    rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
    exact add_pos (mul_pos (sub_pos.mpr ht'') (hu.pos x hx)) (mul_pos ht' (hv.pos x hx))

theorem eval_joint (hα : 0 < α) :
    Continuous (fun p : Solution n R α × disk n R => p.1.val p.2) :=
  ((HolderSpace.continuous_evalCLM hα).comp continuous_snd).clm_apply
    (continuous_subtypeVal.comp continuous_fst)

theorem pos_near (hα : 0 < α) (h : Pos u) : ∀ᶠ v in 𝓝 u, Pos v := by
  have he : ∀ᶠ v in 𝓝 u, ∀ p : disk n R, 0 < (v.val p).1 := by
    suffices ∀ᶠ v in 𝓝 u, ∀ p ∈ (univ : Set (disk n R)), 0 < (v.val p).1 by simpa using this
    refine isCompact_univ.eventually_forall_of_forall_eventually ?_
    intro p _
    apply (eval_joint hα).fst.continuousAt.eventually
    apply lt_mem_nhds
    have hh := h p p.2
    rw [lift_in _ p.2,raw_coe] at hh
    exact hh
  filter_upwards [he] with v hv
  intro x hx
  rw [lift_in _ hx,raw_apply _ hx]
  exact hv ⟨x,hx⟩

theorem strict_near (hR : 0 < R) (hα : 0 < α) (h : Strict u) :
    ∀ᶠ v in 𝓝 u, Strict v := by
  let S := (univ : Set (disk n R)) ×ˢ sphere (0:E n) 1
  have hc : IsCompact S := isCompact_univ.prod (isCompact_sphere _ _)
  have he : ∀ᶠ v in 𝓝 u, ∀ p ∈ S, (0:ℝ) < (v.val p.1).2.2 p.2 p.2 := by
    refine hc.eventually_forall_of_forall_eventually ?_
    intro p hp
    have hd : Continuous (fun z : Solution n R α × disk n R × E n =>
        (z.1.val z.2.1).2.2 z.2.2 z.2.2) :=
      ((((eval_joint hα).comp (continuous_fst.prodMk continuous_snd.fst)).snd.snd).clm_apply
        continuous_snd.snd).clm_apply continuous_snd.snd
    exact hd.continuousAt.eventually (lt_mem_nhds (by
      simp only [jet_at hR]
      exact h.cap.pos _ p.1.2 p.2
        (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hp.2]; norm_num))))
  filter_upwards [he,pos_near hα h.pos] with v hv hp
  refine ⟨⟨lift_c2 hR _,fun x hx => pos_unit_iff.mpr fun b hb => ?_,lift_robin hR _⟩,hp⟩
  have hb' := hv (⟨x,hx⟩,b) ⟨mem_univ _,mem_sphere_zero_iff_norm.mpr hb⟩
  rw [jet_at hR] at hb'
  exact hb'

end CapillaryLp.DiskSpace

