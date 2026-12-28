import CapillaryLp.Basic
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley

/-! # Extension across the boundary of the ball

The map (t,x) ↦ 2R² x / (R² + |x|² + t) maps the closed half-space into
the closed ball. On the graph t = R² − |x|² it is the identity in x.
-/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

theorem extend_disk {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {m : ℕ∞} {f : E n → Y} (hR : 0 < R) (hf : ContDiffOn ℝ m f (disk n R)) :
    ∃ g : E n → Y, ContDiff ℝ m g ∧ EqOn g f (disk n R) := by
  let d (p : ℝ × E n) := R^2 + ⟪p.2,p.2⟫ + p.1
  let F (p : ℝ × E n) := (2 * R^2 / d p) • p.2
  have hd : ContDiff ℝ m d :=
    (contDiff_const.add (contDiff_snd.inner ℝ contDiff_snd)).add contDiff_fst
  have hp (p : ℝ × E n) (h : p ∈ Ici (0:ℝ) ×ˢ univ) : 0 < d p := by
    have := mem_Ici.mp h.1
    rw [show d p = R^2 + ‖p.2‖^2 + p.1 by simp [d]]
    positivity
  have hm : MapsTo F (Ici (0:ℝ) ×ˢ univ) (disk n R) := by
    intro p h
    have hh := hp _ h
    dsimp only [F]
    rw [mem_disk,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_eq_mul_div,
      div_le_iff₀ hh]
    simp only [d,real_inner_self_eq_norm_sq]
    nlinarith [mul_nonneg hR.le (mem_Ici.mp h.1),mul_nonneg hR.le (sq_nonneg (R-‖p.2‖))]
  have hc : ContDiffOn ℝ m F (Ici (0:ℝ) ×ˢ univ) :=
    (contDiffOn_const.div hd.contDiffOn (fun p h => (hp p h).ne')).smul contDiff_snd.contDiffOn
  obtain ⟨G,hG,he⟩ := TauCeti.HalfSpaceExtension.exists_contDiff_eqOn_Ici_prod (hf.comp hc hm)
  let s (x : E n) := (R^2 - ⟪x,x⟫,x)
  have hs : ContDiff ℝ m s :=
    (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)).prodMk contDiff_id
  refine ⟨G ∘ s,hG.comp hs,fun x hx => ?_⟩
  have hi : s x ∈ Ici (0:ℝ) ×ˢ univ :=
    ⟨by simp only [s,mem_Ici,real_inner_self_eq_norm_sq]; nlinarith [mem_disk.mp hx,norm_nonneg x],
     mem_univ _⟩
  have hd' : d (s x) = 2 * R^2 := by simp only [s,d]; ring
  rw [Function.comp_apply,he hi,Function.comp_apply]
  dsimp only [F]
  rw [hd',div_self (by positivity),one_smul]

end CapillaryLp

