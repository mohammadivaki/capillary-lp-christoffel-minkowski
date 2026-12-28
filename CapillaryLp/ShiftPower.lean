import CapillaryLp.OrbitFamily

/-! # A change of exponent in the local inversion argument -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    {U : X → Solution n R α} {O : X → End n} {k : ℕ} {a c : ℝ} {g : E n → ℝ}
    {u v w₀ : Solution n R α} {b : H n R α (E n)} {t : X} {T : End n}

def scalePower (c : ℝ) (z : ℝ × ℝ) := z.1 * z.2 ^ c

def shiftData (c : ℝ) (w : Target n R α × H n R α ℝ) :=
  project (post (scalePower c) (HolderSpace.prodMkL (w.1.val,w.2)))

theorem scalePower_near {z : ℝ × ℝ} (hz : 0 < z.2) (c : ℝ) : SmoothNear (scalePower c) z := by
  filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hz)] with r hr
  exact contDiffAt_fst.mul (contDiffAt_snd.rpow_const_of_ne (show 0 < r.2 from hr).ne')

theorem shiftData_smooth {w : Target n R α × H n R α ℝ} (hw : ∀ p : disk n R, 0 < w.2 p)
    (c : ℝ) : ContDiffAt ℝ ∞ (shiftData c) w := by
  have hh (p : disk n R) : SmoothNear (scalePower c) (HolderSpace.prodMkL (w.1.val,w.2) p) := by
    rw [HolderSpace.prodMkL_apply]
    exact scalePower_near (hw p) _
  exact project.contDiff.contDiffAt.comp w ((post_smooth hh).1.comp w
    (HolderSpace.prodMkL.contDiff.contDiffAt.comp w
      (((target n R α).subtypeL.contDiff.contDiffAt.comp w contDiffAt_fst).prodMk contDiffAt_snd)))

theorem shiftData_apply (hR : 0 < R) (hu : Pos u) (f : Target n R α) (c : ℝ) (p : disk n R) :
    (shiftData c (f,value u)).val p = f.val p * lift u p ^ c := by
  let G (x : E n) := raw f.val x * lift u x ^ c
  have he : EvenOn R G := by
    intro x hx
    simp only [G,even f x hx,lift_even u x hx]
  have hh (q : disk n R) :
      SmoothNear (scalePower c) (HolderSpace.prodMkL (f.val,value u) q) := by
    rw [HolderSpace.prodMkL_apply,value_apply,jet_at hR]
    exact scalePower_near (hu _ q.2) _
  have hs (q : disk n R) : post (scalePower c) (HolderSpace.prodMkL (f.val,value u)) q = G q := by
    rw [(post_smooth hh).2.self_of_nhds q,HolderSpace.prodMkL_apply,value_apply,jet_at hR]
    simp only [scalePower,G,raw_coe]
  rw [shiftData,project_eq hs he]
  simp only [G,raw_coe]

theorem Level.curv_shift (h : Level k a g u) (hR : 0 < R)
    (hw : EqOn (lift w₀) (model R) (disk n R)) {f : Target n R α} (hf : ∀ p : disk n R, f.val p = g p)
    (c : ℝ) : curvature k ((c,w₀),u) = shiftData (a-c) (f,value u) := by
  refine Subtype.ext (HolderSpace.ext fun p => ?_)
  rw [curvature_model hR hw h.pos,h.eq _ p.2,shiftData_apply hR h.pos,hf,
    Real.rpow_sub (h.pos _ p.2),mul_div_assoc]

theorem Level.weak_shift (h : Level k a g u) (hR : 0 < R) (hc : 0 < c) (hck : c < k)
    (hw : EqOn (lift w₀) (model R) (disk n R)) : WeakInput k ((c,w₀),u) := by
  refine ⟨h.convex,h.pos,strict_of_eq hR (model_cap _ _) (model_positive _ hR) hw,hc,hck,?_⟩
  intro x hx
  rw [model_mixed hR k hw hx,h.eq _ hx]
  exact mul_pos (h.rhs _ hx) (Real.rpow_pos_of_pos (h.pos _ hx) _)

end CapillaryLp.DiskSpace

