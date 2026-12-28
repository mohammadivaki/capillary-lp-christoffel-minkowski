import CapillaryLp.WeakPair

/-! # The derivative at a positive convex support with positive mixed density -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {a : ℝ} {w₀ u v : Solution n R α} {z : Argument n R α}

structure WeakInput (k : ℕ) (z : Argument n R α) : Prop where
  convex : ∀ x ∈ disk n R, ∀ b, 0 ≤ D2 (lift z.2) x b b
  pos : Pos z.2
  right : Strict z.1.2
  lo : 0 < z.1.1
  hi : z.1.1 < k
  level : Positive R (mixedHess k (lift z.2) (lift z.1.2))

theorem WeakInput.psd (h : WeakInput k z) (hR : 0 < R) (hx : x ∈ disk n R) :
    (Hess (lift z.2) x).PosSemidef := by
  apply psd_form
  · exact Matrix.isHermitian_hessianMatrix (lift_c2 hR _ _ hx)
  · intro b
    rw [form_Hess (lift_c2 hR _ _ hx)]
    exact h.convex _ hx b

theorem WeakInput.inj (h : WeakInput k z) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n) :
    Function.Injective (derivative k z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv_zero
  have hc := lift_c2 hR z.2
  have hr := lift_robin hR z.2
  obtain ⟨hs,hf⟩ := weak_pair hR hk hkn.le (lift_cd hR z.2) h.pos hr h.convex h.right.cap
    (lift_cd hR _) (lift_cd hR v) (lift_robin hR _)
  have hl := variation_cont (by omega) k hc h.right.cap.reg (lift_c2 hR v)
  have hm := mixedHess_cont hc h.right.cap.reg k
  have hk' : (0:ℝ) < k := h.lo.trans h.hi
  let m := mixedHess k (lift z.2) (lift z.1.2)
  let l := mixedVariation k (lift z.2) (lift z.1.2) (lift v)
  have heq : EqOn (lift z.2 + (1:ℝ) • lift v) (lift z.2) (disk n R) := by
    have hl' : ContinuousOn (m + (1:ℝ) • l) (disk n R) := by simpa [m,l] using hm.add hl
    have hv := (lift_c2 hR v).cont
    have hu : ContinuousOn (lift z.2 + (1:ℝ) • lift v) (disk n R) := by simpa using hc.cont.add hv
    have he (x : E n) (_ : x ∈ disk n R) :
        (m + (1:ℝ) • l) x = m x + 1 * l x := rfl
    refine integral_pair_rigidity hR hc.cont hu hm hl' h.pos h.level (div_pos h.lo hk')
      ((div_lt_one hk').mpr h.hi) ?_ ?_ ?_
    · rw [pair_right_add hc.cont hm hl he,pair_left_add hc.cont hv hm,hs]
    · rw [pair_left_add hc.cont hv hl',pair_right_add hc.cont hm hl he,pair_right_add hv hm hl he]
      rw [← hs]
      linarith only [hf]
    · intro x hx
      simp only [Pi.add_apply,one_smul,add_sub_cancel_left,l,m]
      have hi := (derivative_raw hR hkn.le h.pos v hx).symm
      rw [hv_zero,Submodule.coe_zero,raw_zero,Pi.zero_apply,variation] at hi
      have h₀ := (mul_eq_zero.mp hi).resolve_left (Real.rpow_pos_of_pos (h.pos _ hx) _).ne'
      have hpos := h.pos x hx
      field_simp at h₀ ⊢
      linarith only [h₀]
  apply solution_ext hR
  rw [map_zero]
  intro x hx
  simpa using heq hx

end CapillaryLp.DiskSpace
