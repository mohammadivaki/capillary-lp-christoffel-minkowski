import CapillaryLp.Level

/-! # Orthogonal covariance of the equation -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {a : ℝ} {g : E n → ℝ} {u v w₀ : Solution n R α}

variable {T : E n →L[ℝ] E n}

theorem Ortho.det_sq (h : Ortho T) : (mat T).det^2 = 1 := by
  have he : conjugate T 1 = 1 := form_ext fun a b => by
    rw [form_conjugate,form_one,form_one,h _ _]
  have hd := congrArg Matrix.det he
  rwa [conjugate_apply,mul_one,det_mul,det_transpose,det_one,← sq] at hd

theorem Hess_linear (T : E n →L[ℝ] E n) {f : E n → ℝ} (hf : ContDiffAt ℝ 2 f (T x)) :
    Hess (f ∘ T) x = conjugate T (Hess f (T x)) := by
  refine form_ext fun a b => ?_
  rw [form_conjugate,form_Hess hf,form_Hess (hf.comp x T.contDiff.contDiffAt),D2_linear T hf]
  rfl

theorem Ortho.w_conjugate (h : Ortho T) (x : E n) :
    conjugate T (Hess w (T x)) = Hess w x := by
  have hw : w ∘ T = w := funext fun y => by simp only [Function.comp_apply,w,h y y]
  rw [← Hess_linear T ((w_smooth.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).contDiffAt),hw]

theorem Ortho.area (h : Ortho T) (hR : 0 < R) (k : ℕ)
    (hv : EqOn (lift v) (lift u ∘ T) (disk n R)) (hx : x ∈ disk n R) :
    area k (lift v) x = area k (lift u) (T x) := by
  have hc := lift_c2 hR u
  unfold CapillaryLp.area mixedHess
  rw [disk_Hess_eq hR (lift_c2 hR _) (h.reg hc) hv hx,Hess_linear _ (hc _ (h.mem hx)),
    ← h.w_conjugate x,conjugate_apply,conjugate_apply,md_congr,h.det_sq,one_mul]

theorem Level.rotate (h : Level k a g u) (hR : 0 < R) (ht : Ortho T)
    (hv : EqOn (lift v) (lift u ∘ T) (disk n R)) : Level k a (g ∘ T) v := by
  refine ⟨?_,fun x hx => (h.pos _ (ht.mem hx)).trans_eq (hv hx).symm,
    fun x hx => h.rhs _ (ht.mem hx),?_⟩
  · intro x hx b
    have hc := lift_c2 hR u
    rw [← form_Hess (lift_c2 hR _ _ hx),disk_Hess_eq hR (lift_c2 hR _) (ht.reg hc) hv hx,
      form_Hess (ht.reg hc _ hx),D2_linear T (hc _ (ht.mem hx))]
    exact h.convex _ (ht.mem hx) _
  · intro x hx
    rw [ht.area hR k hv hx,h.eq _ (ht.mem hx),hv hx]
    rfl

end CapillaryLp.DiskSpace

