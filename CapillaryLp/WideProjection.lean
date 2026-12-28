import CapillaryLp.WideBody

/-! # The nearest-point projection of a point on the parallel boundary -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

variable {Y : E n → E (n+1)}

open scoped Pointwise

variable {r t : ℝ} {W : Set (E (n+1))}

namespace Wide

variable {a b z w₀ : E (n+1)} {c : ℝ} {D : Set (E (n+1))}

open Steiner

def raisedPoint (θ t : ℝ) (q : E (n+1)) := q + t • (Real.cos θ • vertical n)

theorem raisedPoint_cont (n : ℕ) (θ t : ℝ) : Continuous (raisedPoint (n:=n) θ t) :=
  continuous_id.add continuous_const

theorem mem_shifted (ht : 0 < t) :
    q ∈ shiftedParallel K θ t ↔ ‖gap K (raisedPoint θ t q)‖ ≤ t := by
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    refine (gap_le ha _).trans ?_
    rw [raisedPoint,show a - t • (Real.cos θ • vertical n) + t • b +
        t • (Real.cos θ • vertical n) - a = t • b by module,
      norm_smul,Real.norm_of_nonneg ht.le]
    rw [mem_closedBall,dist_zero_right] at hb
    exact mul_le_of_le_one_right ht.le hb
  intro hh
  let z := raisedPoint θ t q
  refine ⟨_,⟨_,foot_mem K z,rfl⟩,_,⟨t⁻¹ • gap K z,?_,rfl⟩,?_⟩
  · rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ ht,mul_one]
    exact hh
  · dsimp only
    rw [smul_inv_smul₀ ht.ne',gap]
    unfold z raisedPoint
    module

theorem shifted_compact (K : Solid (n+1)) (θ t : ℝ) : IsCompact (shiftedParallel K θ t) :=
  (K.isCompact.image (by fun_prop : Continuous
    (fun z : E (n+1) => z - t • (Real.cos θ • vertical n)))).add
      ((isCompact_closedBall _ _).smul t)

theorem shifted_gap (ht : 0 < t) (hq : q ∈ frontier (shiftedParallel K θ t)) :
    ‖gap K (raisedPoint θ t q)‖ = t := by
  refine le_antisymm ((mem_shifted ht).mp ((shifted_compact _ _ _).isClosed.frontier_subset hq))
    (le_of_not_gt fun hh => hq.2 ?_)
  rw [mem_interior_iff_mem_nhds]
  have hc := ((gap_cont K).comp (raisedPoint_cont n θ t)).norm
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hh)] with y hy
  exact (mem_shifted ht).mpr (le_of_lt hy)

theorem shifted_contact (h : CapillarySurface θ Γ K ν) (hθ : Angle θ)
    (ht : 0 < t) (hq : q ∈ frontier (shiftedParallel K θ t)) (hm : q ∈ upperHalf n) :
    q ∈ capillaryOffset θ ν t '' Γ := by
  let y := raisedPoint θ t q
  let z := foot K y
  let d := unit (gap K y)
  have he : ‖gap K y‖ = t := shifted_gap ht hq
  have hd : ‖d‖ = 1 := norm_unit (norm_pos_iff.mp (he.symm ▸ ht))
  have hg : t • d = gap K y := (congrArg (· • d) he.symm).trans (norm_smul_unit _)
  have hs : d ∈ supportingNormals K z := by
    refine ⟨foot_mem _ _,fun p hp => ?_⟩
    have hh := (foot_support K y).2 _ hp
    rw [← hg,real_inner_smul_right,real_inner_smul_right] at hh
    exact le_of_mul_le_mul_left hh ht
  have hr : q = z + t • (d - Real.cos θ • vertical n) := by
    rw [smul_sub,hg,gap]
    unfold z y raisedPoint
    module
  have hv : ⟪z,vertical n⟫ = 0 → Real.cos θ ≤ ⟪d,vertical n⟫ := by
    intro hz
    change 0 ≤ ⟪q,vertical n⟫ at hm
    rw [hr,inner_add_left,hz,zero_add,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,vertical_unit,one_pow,mul_one] at hm
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hm ht)
  obtain ⟨hz,he'⟩ := contact h hθ hs hd hv
  exact ⟨_,hz,by rw [capillaryOffset,translatedNormal,he']; exact hr.symm⟩


end Wide

end CapillaryLp

