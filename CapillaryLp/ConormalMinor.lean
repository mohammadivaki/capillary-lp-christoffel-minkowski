import CapillaryLp.TraceBoundary
import CapillaryLp.TraceProduct

/-! # The omitted minor and the lower bound for the conormal derivative of the root -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.TraceEstimate

variable {n k : ℕ} {f r : ℝ} {H P Y : Mat n}

theorem minor_power (hk : 2 ≤ k) (hkn : k < n)
    (hh : H.PosDef) (hp : P.PosDef) (hy : Y.PosSemidef)
    (h₁ : (n:ℝ) * slot 1 H P Y = P.det)
    (he : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      j * r * slot j H P Y + ((n-j:ℕ):ℝ) * slot (n-j) P H Y = md j H P)
    (hf : 0 < f) (hf' : f ^ k * P.det = (n.choose k:ℝ) * md k H P) :
    slot (n-k) P H Y / md k H P ≤
      n * (f * slot k H P Y / md k H P) ^ ((k:ℝ) / ((k-1:ℕ):ℝ)) := by
  have hm := md_pos hh hp k
  have ht := minor_pos hh hp hy h₁ he (by omega : k-1 < n)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at ht
  have hN : 1 ≤ (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have hm' : md k H P ≤ f ^ k * (n * slot 1 H P Y) := by
    rw [h₁,hf']
    exact le_mul_of_one_le_left hm.le hN
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he' := minor_maclaurin hk hkn hh hp hy h₁ he
  rw [← slot_next hkn] at he'
  have hn' := slot_nn hp.posSemidef hh.posSemidef hy (n-k)
  apply le_of_pow_le_pow_left₀ (by omega : k-1 ≠ 0) (by positivity)
  rw [mul_pow,root_power (by omega : 1 ≤ k-1)
    (div_pos (mul_pos hf ht) hm),Real.rpow_natCast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_self_pow₀ hn (by omega : k-1 ≠ 0)) (by positivity))
  rw [div_pow,div_pow,mul_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  nth_rw 1 [show md k H P ^ k = md k H P ^ (k-1) * md k H P by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]]
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hm' (by positivity)
    _ = n * (f ^ k * (slot 1 H P Y * slot (n-k) P H Y ^ (k-1))) := by ring
    _ ≤ _ := by gcongr

theorem conormal_minor (hk : 2 ≤ k) (hkn : k ≤ n)
    (hh : H.PosDef) (hp : P.PosDef) (hy : Y.PosSemidef)
    (h₁ : (n:ℝ) * slot 1 H P Y = P.det)
    (he : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      j * r * slot j H P Y + ((n-j:ℕ):ℝ) * slot (n-j) P H Y = md j H P)
    (hf : 0 < f) (hf' : f ^ k * P.det = (n.choose k:ℝ) * md k H P) :
    f ≤ k * r * (f * slot k H P Y / md k H P) +
      (n:ℝ)^2 * f * (f * slot k H P Y / md k H P) ^ ((k:ℝ) / ((k-1:ℕ):ℝ)) := by
  have hm := md_pos hh hp k
  have ht := slot_nn hh.posSemidef hp.posSemidef hy k
  have hv := slot_nn hp.posSemidef hh.posSemidef hy (n-k)
  have ha := he k (by omega) hkn
  calc
    f = k * r * (f * slot k H P Y / md k H P) +
        ((n-k:ℕ):ℝ) * f * (slot (n-k) P H Y / md k H P) := by
      field_simp
      linear_combination -ha
    _ ≤ _ := by
      apply add_le_add_right
      rcases hkn.eq_or_lt with rfl|hl
      · rw [Nat.sub_self,Nat.cast_zero,zero_mul,zero_mul]
        positivity
      have hb := minor_power hk hl hh hp hy h₁ he hf hf'
      calc
        _ ≤ (n:ℝ) * f * (n * (f * slot k H P Y / md k H P) ^ ((k:ℝ) / ((k-1:ℕ):ℝ))) := by
          gcongr
          exact Nat.sub_le _ _
        _ = _ := by ring

/-- Substitute the inequality for the omitted minor in the boundary inequality
and use the lower bound for the trace of the linearization. -/
theorem conormal_lower (hk : 2 ≤ k) {l b A : ℝ} (hl : 0 < l) (hA : 0 ≤ A)
    (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ a f r T Z : ℝ, 0 ≤ a → l ≤ f → f ≤ b → 0 ≤ r → 0 ≤ T → 1 ≤ Z →
      a * T + r * Z ≤ A →
      f ≤ k * r * T + (n:ℝ)^2 * f * T ^ ((k:ℝ) / ((k-1:ℕ):ℝ)) →
      c ≤ T ∧ a ≤ A / c := by
  let d := (k:ℝ) / ((k-1:ℕ):ℝ)
  let g (t : ℝ) := k * A * t + (n:ℝ)^2 * b * t ^ d
  have hd : 0 < d := by
    have : 0 < k-1 := by omega
    unfold d
    positivity
  have hc : ContinuousAt g 0 := by
    unfold g
    exact (continuousAt_const.mul continuousAt_id).add (continuousAt_const.mul
      (continuousAt_id.rpow_const (Or.inr hd.le)))
  have hg : g 0 < l := by simpa [g,Real.zero_rpow hd.ne'] using hl
  obtain ⟨c,hc',h⟩ := Metric.mem_nhds_iff.mp (hc.eventually (gt_mem_nhds hg))
  refine ⟨c,hc',?_⟩
  intro a f r T Z ha h₁ h₂ hr ht hz hi hm
  have hz' : 0 ≤ Z := zero_le_one.trans hz
  have hsub : (l - (n:ℝ)^2 * b * T ^ d) * Z ≤ k * A * T := by
    have hs : l - (n:ℝ)^2 * b * T ^ d ≤ k * r * T := by
      rw [sub_le_iff_le_add]
      exact h₁.trans (hm.trans (by unfold d; gcongr))
    have hrz := (le_add_of_nonneg_left (mul_nonneg ha ht)).trans hi
    refine (mul_le_mul_of_nonneg_right hs hz').trans ?_
    rw [show (k:ℝ) * r * T * Z = k * (r * Z) * T by ring]
    gcongr
  have ht' : c ≤ T := by
    by_contra! hlt
    have hg' : g T < l := h (show T ∈ Metric.ball (0:ℝ) c by
      rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht])
    unfold g at hg'
    have hpos : 0 ≤ l - (n:ℝ)^2 * b * T ^ d := by
      linarith only [hg',show 0 ≤ k * A * T by positivity]
    linarith only [hsub,hg',le_mul_of_one_le_right hpos hz]
  exact ⟨ht',(le_div_iff₀ hc').mpr ((mul_le_mul_of_nonneg_left ht' ha).trans
    ((le_add_of_nonneg_right (mul_nonneg hr hz')).trans hi))⟩

end CapillaryLp.TraceEstimate
