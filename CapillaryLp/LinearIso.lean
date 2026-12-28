import CapillaryLp.Coefficients
import CapillaryLp.PositiveSet
import CapillaryLp.Coercivity

/-! # Invertibility of the linearized mixed curvature equation -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {a : ℝ} {w₀ u v : Solution n R α} {z : Argument n R α}

structure RegularInput (k : ℕ) (z : Argument n R α) : Prop where
  left : Strict z.2
  right : Strict z.1.2
  lo : 0 ≤ z.1.1
  hi : z.1.1 < k

theorem RegularInput.inj (h : RegularInput k z) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n) :
    Function.Injective (derivative k z) :=
  derivative_injective hR hk hkn h.left.cap h.left.pos h.right.cap h.right.pos h.lo h.hi

theorem base_derivative (hR : 0 < R) (hk : k ≤ n) (hu : Strict u)
    (he : EqOn (lift u) (parabola R) (disk n R)) :
    Base (derivative k ((0,u),u)) k := by
  intro v p
  have hh := disk_Hess_eq hR hu.cap.reg (parabola_cap _ _).reg he p.2
  rw [derivative_apply hR hk (show Pos ((0,u),u).2 from hu.pos)]
  simp [variation,mixedVariation,hh,parabola_Hess,PolynomialData.baseForm]

def deform (b : Solution n R α) (z : Argument n R α) (t : ℝ) : Argument n R α :=
  ((t * z.1.1,(1-t) • b + t • z.1.2),(1-t) • b + t • z.2)

theorem deform_regular (h : RegularInput k z) (hb : Strict u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    RegularInput k (deform u z t) :=
  ⟨hb.mix h.left ht,hb.mix h.right ht,mul_nonneg ht.1 h.lo,
   (mul_le_of_le_one_left h.lo ht.2).trans_lt h.hi⟩

theorem derivative_surjective (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k < n) (h : RegularInput k z) :
    Function.Surjective (derivative k z) := by
  obtain ⟨b,hb,he⟩ := exists_quad n hR ha.le
  let D (t : ℝ) := derivative k (deform b z t)
  have hc : ContinuousOn D (Icc 0 1) := by
    intro t ht
    have hd : Continuous (deform b z) := by unfold deform; fun_prop
    exact ((derivative_cont k (deform_regular h hb ht).left.pos).comp
      hd.continuousAt).continuousWithinAt
  have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Function.Injective (D t) ∧ ∃ A c, Represents (D t) A c := by
    have hd := deform_regular h hb ht
    exact ⟨hd.inj hR hk hkn,_,_,derivative_represents hR hα hk hkn hd.left.cap hd.left.pos hd.right.cap⟩
  have ho : Function.Surjective (D 0) := by
    obtain ⟨hin,_,_,hr⟩ := hi 0 (left_mem_Icc.mpr zero_le_one)
    obtain ⟨_,hc,hC⟩ := hr.coercive (by omega) hR hα ha hin
    have he' : Base (D 0) k := by
      simpa [D,deform] using base_derivative hR hkn.le hb he
    exact he'.surjective (by omega) hk hR hα ha.le hr hc hC
  have hf := robin_continuation isCompact_Icc isPreconnected_Icc hc (by omega) hR hα ha hi
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ho
  simpa [D,deform] using hf

theorem derivative_bijective (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k < n) (h : RegularInput k z) :
    Function.Bijective (derivative k z) :=
  ⟨h.inj hR hk hkn,derivative_surjective hR hα ha hk hkn h⟩

end CapillaryLp.DiskSpace

