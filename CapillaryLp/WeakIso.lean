import CapillaryLp.WeakInput

/-! # Invertibility up to the convex boundary of the positive level set -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {a : ℝ} {w₀ u v : Solution n R α} {z : Argument n R α}

theorem slot_pos_weak (hk : 1 ≤ k) (hkn : k < n)
    {A P : Mat n} (ha : A.PosSemidef) (hp : P.PosDef) (hm : 0 < md k A P) (hx : x ≠ 0) :
    0 < slot k A P (CapillaryLp.outer x x) := by
  obtain ⟨c,hc,h⟩ := pd_lower hp
  have hb : ((‖action n A‖ / c) • P - A).PosSemidef := by
    apply psd_form (((hp.posSemidef.smul (by positivity : 0 ≤ ‖action n A‖ / c))).isHermitian.sub
      ha.isHermitian)
    intro a
    rw [form_sub,form_smul,sub_nonneg]
    refine (form_upper A a).trans ?_
    have he := mul_le_mul_of_nonneg_left (h a) (norm_nonneg (action n A))
    field_simp
    linarith
  exact slot_strict hk hkn ha hp hm hb hx

theorem WeakInput.represents (h : WeakInput k z) (hR : 0 < R) (hα : 0 < α)
    (hk : 1 ≤ k) (hkn : k < n) :
    Represents (derivative k z) (leading k z.1.1 ∘ coeffData z)
      (orderZero k z.1.1 ∘ coeffData z) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · exact (coeff_holds hR z).comp (g:=leading k z.1.1) hα (disk_compact n R)
      (fun _ hx => leading_cd _ _ (h.pos _ hx))
  · intro x hx b hb
    rw [Function.comp_apply,leading_apply hkn.le]
    exact mul_pos (Real.rpow_pos_of_pos (h.pos _ hx) _)
      (mul_pos (by positivity) (slot_pos_weak hk hkn (h.psd hR hx)
        (h.right.cap.Hess_posDef hx) (h.level _ hx) hb))
  · intro x hx M
    have hn := outer_ne hR (show x ∈ outer n R from hx.ge)
    have he := slot_mirror hn k (Hess (lift z.2) x) (Hess (lift z.1.2) x) M
    rw [Hess_mirror hR (lift_c2 hR _) (lift_robin hR _) hx,
      Hess_mirror hR (lift_c2 hR _) (lift_robin hR _) hx] at he
    simp only [Function.comp_apply,leading_apply hkn.le,coeffData,he]
  · exact (coeff_holds hR z).comp (g:=orderZero k z.1.1) hα (disk_compact n R)
      (fun _ hx => orderZero_cd _ _ (h.pos _ hx))
  · intro v x hx
    rw [derivative_raw hR hkn.le h.pos v hx,Function.comp_apply,Function.comp_apply,leading_apply hkn.le]
    simp only [variation,mixedVariation,mixedHess,orderZero,coeffData]
    ring

def improve (z : Argument n R α) (t : ℝ) : Argument n R α := (z.1,z.2 + t • z.1.2)

theorem WeakInput.improved (h : WeakInput k z) (hR : 0 < R) {t : ℝ} (ht : 0 < t) :
    RegularInput k (improve z t) := by
  refine ⟨⟨⟨lift_c2 hR _,?_,lift_robin hR _⟩,?_⟩,h.right,h.lo.le,h.hi⟩
  · intro x hx b hb
    simp only [DiskSpace.improve,map_add,map_smul]
    have hc := h.right.cap.smul ht
    rw [D2_add (lift_c2 hR _ x hx) (hc.reg _ hx)]
    exact add_pos_of_nonneg_of_pos (h.convex _ hx b) (hc.pos x hx b hb)
  · intro x hx
    simp only [DiskSpace.improve,map_add,map_smul,Pi.add_apply,Pi.smul_apply]
    exact add_pos (h.pos x hx) (mul_pos ht (h.right.pos x hx))

theorem WeakInput.bijective (h : WeakInput k z) (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k < n) : Function.Bijective (derivative k z) := by
  let D (t : ℝ) := derivative k (improve z t)
  have he : improve z 0 = z := by simp [improve]
  have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Function.Injective (D t) ∧ ∃ A c, Represents (D t) A c := by
    rcases ht.1.eq_or_lt with ht'|ht'
    · unfold D
      rw [← ht',he]
      exact ⟨h.inj hR hk hkn,_,_,h.represents hR hα hk hkn⟩
    have hd := h.improved hR ht'
    exact ⟨hd.inj hR hk hkn,_,_,derivative_represents hR hα hk hkn hd.left.cap hd.left.pos hd.right.cap⟩
  have hc : ContinuousOn D (Icc 0 1) := by
    intro t ht
    have hd : Continuous (improve z) := by unfold improve; fun_prop
    have hp : Pos (improve z t).2 := by
      rcases ht.1.eq_or_lt with ht'|ht'
      · rw [← ht',he]; exact h.pos
      exact (h.improved hR ht').left.pos
    exact ((derivative_cont k hp).comp hd.continuousAt).continuousWithinAt
  have ho : Function.Surjective (D 1) := derivative_surjective hR hα ha hk hkn (h.improved hR one_pos)
  have hf := robin_continuation isCompact_Icc isPreconnected_Icc hc (by omega) hR hα ha hi
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one) ho
  exact ⟨h.inj hR hk hkn,by simpa only [D,he] using hf⟩

end CapillaryLp.DiskSpace

