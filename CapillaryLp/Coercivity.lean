import CapillaryLp.Schauder
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity

/-! # The a priori estimate for an injective Robin operator -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {A : E n → DualMat n} {c : E n → ℝ} {T : Lin n R α}

theorem inclusion_injective (h : β ≤ α) : Function.Injective (inclusion (n:=n) (R:=R) h) := by
  intro u v he
  refine Subtype.ext (HolderSpace.ext fun p => ?_)
  rw [← inclusion_at h u p,← inclusion_at h v p,he]

theorem Represents.estimate (h : Represents T A c) (hn : 0 < n) (hR : 0 < R)
    (hα : 0 < α) (ha : α < 1) :
    ∃ C : ℝ, ∀ v, ‖v‖ ≤ C * (‖T v‖ + ‖inclusion hα.le v‖) := by
  obtain ⟨C,hC⟩ := h.normal_bound hn hR hα ha
  refine ⟨C,fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  let d := ‖T v‖ + ‖inclusion hα.le v‖
  have hn : inclusion hα.le v ≠ 0 :=
    fun he => hv (inclusion_injective hα.le (he.trans (map_zero _).symm))
  have hd : 0 < d := add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr hn)
  have he {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (y : Y) :
      ‖d⁻¹ • y‖ = d⁻¹ * ‖y‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have ht : ‖T (d⁻¹ • v)‖ ≤ 1 := by
    rw [map_smul,he,inv_mul_le_iff₀ hd,mul_one]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hi : ‖inclusion hα.le (d⁻¹ • v)‖ ≤ 1 := by
    rw [map_smul,he,inv_mul_le_iff₀ hd,mul_one]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hb : ‖d⁻¹ • v‖ ≤ C := hC ⟨_,ht,hi⟩
  rw [he,inv_mul_le_iff₀ hd,mul_comm] at hb
  exact hb

theorem Represents.coercive (h : Represents T A c) (hn : 0 < n) (hR : 0 < R)
    (hα : 0 < α) (ha : α < 1) (hi : Function.Injective T) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, ‖v‖ ≤ C * ‖T v‖ := by
  obtain ⟨C,hC⟩ := h.estimate hn hR hα ha
  obtain ⟨_,_,hK,hb⟩ :=
    ContinuousLinearMap.exists_compact_estimate_of_norm_le_mul_add_norm (inclusion_compact hα) hC
  have hd : Disjoint T.ker ⊤ := by rw [LinearMap.ker_eq_bot.mpr hi]; exact disjoint_bot_left
  obtain ⟨a,ha,he⟩ := T.exists_pos_mul_norm_le_of_compact_estimate hK hb
    (M:=⊤) (by rw [Submodule.top_coe]; exact isClosed_univ) hd
  refine ⟨a⁻¹,by positivity,fun v => ?_⟩
  rw [le_inv_mul_iff₀ ha]
  exact he v (Submodule.mem_top)

theorem robin_continuation {S : Set ℝ} {D : ℝ → Lin n R α} (hs : IsCompact S)
    (hp : IsPreconnected S) (hd : ContinuousOn D S) (hn : 0 < n) (hR : 0 < R)
    (hα : 0 < α) (ha : α < 1)
    (h : ∀ t ∈ S, Function.Injective (D t) ∧ ∃ A c, Represents (D t) A c)
    {s t : ℝ} (hs' : s ∈ S) (ht : t ∈ S) (ho : Function.Surjective (D s)) :
    Function.Surjective (D t) := by
  obtain ⟨C,hC⟩ := hs.exists_forall_norm_le_mul_norm_apply hd (by
    intro r hr
    obtain ⟨hi,A,c,h⟩ := h r hr
    obtain ⟨a,_,he⟩ := h.coercive hn hR hα ha hi
    exact ⟨a,he⟩)
  exact (hp.surjective_iff_of_forall_norm_le hd hC hs' ht).mp ho

end CapillaryLp.DiskSpace

