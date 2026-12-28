import CapillaryLp.RankEstimate

/-! # A uniform constant in the inequality for lower tests -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise


variable {k : ℕ} {a b : E n} {d q θ : ℝ} {φ f s ψ : E n → ℝ}


def TestBound (R : ℝ) (k : ℕ) (u : E n → ℝ) (C : ℝ) :=
  ∀ x : E n, ‖x‖ < R → ∀ ψ a, LowerTest u ψ x a →
    ψ x + ‖gradient ψ x‖ ≤ 1 →
      lin k x (Hess u x) (Hess ψ x) ≤ C * (ψ x + ‖gradient ψ x‖)

theorem RankEquation.test_bound (h : RankEquation R k d f u) :
    ∃ C : ℝ, 0 ≤ C ∧ TestBound R k u C := by
  let S := disk n R ×ˢ sphere (0:E n) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ disk n 1
  let F (p : E n × E n × ℝ × ℝ × E n) :=
    rankCoeff k d f u p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have hc : ContinuousOn F S := by
    intro p hp
    have hn : p.2.1 ≠ 0 := norm_pos_iff.mp
      (by rw [mem_sphere_zero_iff_norm.mp hp.2.1]; norm_num)
    exact (h.cont_rankCoeff continuousAt_fst continuousAt_snd.fst continuousAt_snd.snd.fst
      continuousAt_snd.snd.snd.fst continuousAt_snd.snd.snd.snd hp.1 hn).continuousWithinAt
  have hs : IsCompact S := (disk_compact n R).prod ((isCompact_sphere _ _).prod
    (isCompact_Icc.prod (isCompact_Icc.prod (disk_compact n 1))))
  obtain ⟨C,hC⟩ := hs.bddAbove_image hc
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx ψ a ht h1
  let r := ψ x + ‖gradient ψ x‖
  let t := ψ x / r
  let z := r⁻¹ • gradient ψ x
  have hr : 0 < r := add_pos_of_pos_of_nonneg ht.pos (norm_nonneg _)
  have he : ψ x = r*t := (mul_div_cancel₀ _ hr.ne').symm
  have hg : gradient ψ x = r • z := (smul_inv_smul₀ hr.ne' _).symm
  have hm : (x,a,r,t,z) ∈ S := by
    refine ⟨mem_disk.mpr hx.le,mem_sphere_zero_iff_norm.mpr ht.unit,⟨hr.le,h1⟩,
      ⟨(div_pos ht.pos hr).le,(div_le_one hr).mpr (le_add_of_nonneg_right (norm_nonneg _))⟩,?_⟩
    rw [mem_disk,show z = r⁻¹ • gradient ψ x from rfl,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr hr.le),inv_mul_le_iff₀ hr,mul_one]
    exact le_add_of_nonneg_left ht.pos.le
  have hle : F (x,a,r,t,z) ≤ C := hC ⟨_,hm,rfl⟩
  exact (h.test_coeff hx ht he hg).trans
    (mul_le_mul_of_nonneg_right (hle.trans (le_max_left _ _)) hr.le)


end CapillaryLp

