import CapillaryLp.BarrierChoice
import TauCeti.Analysis.PDE.Ellipticity.Basic

/-! # The matrix of a linear functional on Hessians -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

open TauCeti.PDE

abbrev DualMat (n : ℕ) := Mat n →L[ℝ] ℝ

def principal (n : ℕ) : DualMat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun L => Matrix.of fun i j => L (Matrix.single i j 1)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem principal_entry (L : DualMat n) (i j : Fin n) :
    principal n L i j = L (Matrix.single i j 1) := rfl

theorem contract (L : DualMat n) (M : Mat n) :
    ∑ i, ∑ j, principal n L i j * M i j = L M := by
  calc
    _ = L (∑ i, ∑ j, Matrix.single i j (M i j)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [principal_entry,mul_comm,← smul_eq_mul,← map_smul,smul_single,smul_eq_mul,mul_one]
    _ = _ := congrArg L (matrix_eq_sum_single M).symm

theorem principal_form (L : DualMat n) (a b : E n) :
    form (principal n L) a b = L (outer b a) := by
  rw [← contract,form,dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [outer,vecMulVec_apply]; ring

theorem unit_lower {A : Mat n} {c : ℝ} (h : ∀ a : E n, ‖a‖ = 1 → c ≤ form A a a)
    (a : E n) : c * ‖a‖^2 ≤ form A a a := by
  by_cases ha : a = 0
  · simp [form,ha]
  have hb := h (‖a‖⁻¹ • a) (by simp [ha])
  rw [← inner_act] at hb ⊢
  change c ≤ ⟪action n A (‖a‖⁻¹ • a),‖a‖⁻¹ • a⟫ at hb
  rw [map_smul,real_inner_smul_left,real_inner_smul_right] at hb
  field_simp at hb
  exact hb

theorem pd_lower {P : Mat n} (hp : P.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : E n, c * ‖a‖^2 ≤ form P a a := by
  have hc : Continuous (fun z : E n => form P z z) := by
    simp_rw [← inner_act]
    exact (action n P).continuous.inner continuous_id
  obtain ⟨c,hc,h⟩ := compact_positive (isCompact_sphere (0:E n) 1) hc.continuousOn (by
    intro a ha
    have hn : a ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp ha]; norm_num)
    simpa [form] using hp.dotProduct_mulVec_pos (show a.ofLp ≠ 0 by simpa))
  exact ⟨c,hc,unit_lower fun a ha => h _ (mem_sphere_zero_iff_norm.mpr ha)⟩

theorem slot_pos_outer {k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {A P : Mat n} (ha : A.PosDef) (hp : P.PosDef) (hx : x ≠ 0) :
    0 < slot k A P (outer x x) := by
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
  exact slot_strict hk hkn ha.posSemidef hp (md_pos ha hp k) hb hx

theorem compact_elliptic {S : Set (DualMat n)} (hs : IsCompact S)
    (hp : ∀ L ∈ S, ∀ b : E n, b ≠ 0 → 0 < L (outer b b)) :
    ∃ lam Λ : ℝ, 0 < lam ∧ lam ≤ Λ ∧ ∀ L ∈ S,
      (∀ a : E n, lam * ‖a‖^2 ≤ form (principal n L) a a) ∧
        ∀ a b : E n, |form (principal n L) a b| ≤ Λ * ‖b‖ * ‖a‖ := by
  let f (z : DualMat n × E n) := form (principal n z.1) z.2 z.2
  have hf : Continuous f := by
    unfold f
    simp_rw [← inner_act]
    exact (((action n).continuous.comp ((principal n).continuous.comp continuous_fst)).clm_apply
      continuous_snd).inner continuous_snd
  obtain ⟨c,hc,h⟩ := compact_positive (hs.prod (isCompact_sphere (0:E n) 1)) hf.continuousOn (by
    rintro ⟨L,a⟩ ⟨hL,ha⟩
    change 0 < form (principal n L) a a
    rw [principal_form]
    exact hp L hL a (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp ha]; norm_num)))
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn
    ((action n).continuous.comp (principal n).continuous).continuousOn
  refine ⟨c,max c M,hc,le_max_left _ _,fun L hL =>
    ⟨unit_lower fun a ha => h (L,a) ⟨hL,mem_sphere_zero_iff_norm.mpr ha⟩,?_⟩⟩
  intro a b
  rw [← inner_act,mul_right_comm]
  apply (xy_estimate _ _).trans
  exact mul_le_mul_of_nonneg_right (((action n (principal n L)).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right ((hM L hL).trans (le_max_right _ _)) (norm_nonneg _))) (norm_nonneg _)

end CapillaryLp

