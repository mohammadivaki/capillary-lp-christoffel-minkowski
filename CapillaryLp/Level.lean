import CapillaryLp.RotateData
import CapillaryLp.RotateJet

/-! # The mixed Hessian equation on a positive level set -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {a : ℝ} {g : E n → ℝ} {u v w₀ : Solution n R α}

structure Level (k : ℕ) (a : ℝ) (g : E n → ℝ) (u : Solution n R α) : Prop where
  convex : ∀ x ∈ disk n R, ∀ b, 0 ≤ D2 (lift u) x b b
  pos : Pos u
  rhs : Positive R g
  eq : ∀ x ∈ disk n R, area k (lift u) x = g x * lift u x ^ a

theorem Level.lower (h : Level k a g u) (hb : β ≤ α) : Level k a g (inclusion hb u) :=
  ⟨by simpa using h.convex,by simpa [Pos] using h.pos,h.rhs,by simpa using h.eq⟩

theorem exists_model (n : ℕ) (ha : α ≤ 1) :
    ∃ b : Solution n R α, EqOn (lift b) (model R) (disk n R) :=
  bundle_c3 ha (fun _ _ => ((model_smooth R).of_le (by simp : (3:WithTop ℕ∞) ≤ ∞)).contDiffAt)
    (model_cap n R).robin (model_even n R)

theorem model_mixed (hR : 0 < R) (k : ℕ) (hw : EqOn (lift w₀) (model R) (disk n R))
    (hx : x ∈ disk n R) (f : E n → ℝ) : mixedHess k f (lift w₀) x = area k f x := by
  rw [area,mixedHess,mixedHess,disk_Hess_eq hR (lift_c2 hR _) (model_cap _ _).reg hw hx,Hess_model]

theorem Level.weak (h : Level k a g u) (hR : 0 < R) (ha : 0 < a) (hak : a < k)
    (hw : EqOn (lift w₀) (model R) (disk n R)) : WeakInput k ((a,w₀),u) := by
  refine ⟨h.convex,h.pos,strict_of_eq hR (model_cap _ _) (model_positive _ hR) hw,ha,hak,?_⟩
  intro x hx
  rw [model_mixed hR k hw hx,h.eq _ hx]
  exact mul_pos (h.rhs _ hx) (Real.rpow_pos_of_pos (h.pos _ hx) _)

theorem curvature_model (hR : 0 < R) (hw : EqOn (lift w₀) (model R) (disk n R))
    (hp : Pos u) (k : ℕ) (a : ℝ) (p : disk n R) :
    (curvature k ((a,w₀),u)).val p = area k (lift u) p / lift u p ^ a := by
  rw [curvature_apply hR k (z:=((a,w₀),u)) hp,density,model_mixed hR k hw p.2,
    Real.rpow_neg (hp _ p.2).le,div_eq_mul_inv,mul_comm]

theorem Level.curv (h : Level k a g u) (hR : 0 < R)
    (hw : EqOn (lift w₀) (model R) (disk n R)) (p : disk n R) :
    (curvature k ((a,w₀),u)).val p = g p := by
  rw [curvature_model hR hw h.pos,h.eq _ p.2,mul_div_cancel_right₀ _
    (Real.rpow_pos_of_pos (h.pos _ p.2) _).ne']

theorem Level.even (h : Level k a g u) (hR : 0 < R) (hα : α ≤ 1) : EvenOn R g := by
  obtain ⟨b,hb⟩ := exists_model (R:=R) n hα
  intro x hx
  have hn : -x ∈ disk n R := by simpa using hx
  have he := DiskSpace.even (curvature k ((a,b),u)) x hx
  rw [raw_apply _ hn,raw_apply _ hx,h.curv hR hb,h.curv hR hb] at he
  exact he

end CapillaryLp.DiskSpace

