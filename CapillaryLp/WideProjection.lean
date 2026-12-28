import CapillaryLp.WideBody

/-! # Supporting normals of the shifted parallel body -/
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

theorem shifted_convex (K : Solid (n+1)) (θ t : ℝ) :
    Convex ℝ (shiftedParallel K θ t) := by
  unfold shiftedParallel
  refine Convex.add ?_ ((convex_closedBall _ _).smul t)
  rw [show (fun q : E (n+1) => q - t • (Real.cos θ • vertical n)) =
      (fun q => -(t • (Real.cos θ • vertical n)) + q) by
        funext q; rw [sub_eq_add_neg, add_comm q]]
  exact K.convex.translate _

private theorem shifted_supporting_unit (h : CapillarySurface θ Γ K ν)
    (hq : q ∈ frontier (shiftedParallel K θ t)) :
    ∃ d : E (n+1), ‖d‖ = 1 ∧ ∀ w ∈ shiftedParallel K θ t, ⟪w,d⟫ ≤ ⟪q,d⟫ := by
  have hi := h.interior.mono (interior_mono
    ((enlarged_subset K θ t).trans (enlarged_shift K θ t)))
  obtain ⟨f,hf,hs⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point (shifted_convex K θ t) hq.2 hi
  let v : E (n+1) := (InnerProductSpace.toDual ℝ (E (n+1))).symm f
  have hv : v ≠ 0 := (map_ne_zero_iff _ (InnerProductSpace.toDual ℝ (E (n+1))).symm.injective).mpr hf
  have hrep (z : E (n+1)) : ⟪z,v⟫ = f z := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  refine ⟨unit v,norm_unit hv,fun w hw => ?_⟩
  rw [unit,real_inner_smul_right,real_inner_smul_right,hrep,hrep]
  exact mul_le_mul_of_nonneg_left (hs w hw) (inv_nonneg.mpr (norm_nonneg v))

/-- Step 6 of Theorem 2.4. At a supporting direction of the parallel body,
the summand in the unit ball equals that direction. -/
theorem shifted_decomposition (h : CapillarySurface θ Γ K ν)
    (ht : 0 < t) (hq : q ∈ frontier (shiftedParallel K θ t)) :
    ∃ z d : E (n+1), ‖d‖ = 1 ∧ d ∈ supportingNormals K z ∧
      q = z + t • (d - Real.cos θ • vertical n) := by
  obtain ⟨d,hd,hs⟩ := shifted_supporting_unit h hq
  obtain ⟨_,⟨z,hz,rfl⟩,_,⟨b,hb,rfl⟩,he⟩ :=
    (shifted_compact _ _ _).isClosed.frontier_subset hq
  change z - t • (Real.cos θ • vertical n) + t • b = q at he
  have htest (x₀ c : E (n+1)) (hx : x₀ ∈ K) (hc : ‖c‖ ≤ 1) :
      ⟪x₀,d⟫ + t * ⟪c,d⟫ ≤ ⟪z,d⟫ + t * ⟪b,d⟫ := by
    have hc' : c ∈ closedBall (0 : E (n+1)) 1 := by
      rwa [mem_closedBall,dist_zero_right]
    have hw := hs (x₀ - t • (Real.cos θ • vertical n) + t • c)
      ⟨_,⟨x₀,hx,rfl⟩,_,⟨c,hc',rfl⟩,rfl⟩
    simp only [← he,inner_add_left,inner_sub_left,real_inner_smul_left] at hw
    linarith only [hw]
  have hbd : b = d := by
    have hh := htest z d hz hd.le
    rw [add_le_add_iff_left,real_inner_self_eq_norm_sq,hd,one_pow,mul_le_mul_iff_right₀ ht] at hh
    rw [mem_closedBall,dist_zero_right] at hb
    have hle := real_inner_le_norm b d
    rw [hd,mul_one] at hle
    exact (inner_eq_one_iff_of_norm_eq_one (hb.antisymm (hh.trans hle)) hd).mp
      ((hle.trans hb).antisymm hh)
  have hn : d ∈ supportingNormals K z := by
    refine ⟨hz,fun x₀ hx => ?_⟩
    exact le_of_add_le_add_right (htest x₀ b hx (by rwa [mem_closedBall,dist_zero_right] at hb))
  refine ⟨z,d,hd,hn,?_⟩
  rw [← he,hbd]
  module

/-- A point of the parallel boundary strictly above the ground comes from
an interior point of the original capillary hypersurface. -/
theorem shifted_contact_above (h : CapillarySurface θ Γ K ν) (hθ : Angle θ)
    (ht : 0 < t) (hq : q ∈ frontier (shiftedParallel K θ t)) (hm : 0 < ⟪q,vertical n⟫) :
    q ∈ capillaryOffset θ ν t '' Γ := by
  obtain ⟨z,d,hd,hs,hr⟩ := shifted_decomposition h ht hq
  have hi : 0 < ⟪z,vertical n⟫ := by
    refine (show 0 ≤ ⟪z,vertical n⟫ from h.upper hs.1).lt_of_ne fun hz => ?_
    have hv : Real.cos θ < ⟪d,vertical n⟫ := by
      rw [hr,inner_add_left,← hz,zero_add,real_inner_smul_left,inner_sub_left,
        real_inner_smul_left,real_inner_self_eq_norm_sq,vertical_unit,one_pow,mul_one] at hm
      exact sub_pos.mp (pos_of_mul_pos_right hm ht.le)
    have hmem := ground_mem h hθ hs hz.symm ⟨hd,hv.le⟩
    have he := ground_normal h hs ⟨hmem,hz.symm⟩ ⟨hd,hv.le⟩
    exact hv.ne (he ▸ (h.angle z ⟨hmem,hz.symm⟩).symm)
  have hz : z ∈ Γ := by
    have hb := supporting_frontier hd hs
    rw [h.boundary] at hb
    exact hb.resolve_right fun h' => hi.ne' h'.2
  exact ⟨_,hz,by rw [capillaryOffset,translatedNormal,interior_normal h hs hz hi hd]; exact hr.symm⟩

theorem shifted_contact (h : CapillarySurface θ Γ K ν) (hθ : Angle θ)
    (ht : 0 < t) (hq : q ∈ frontier (shiftedParallel K θ t)) (hm : q ∈ upperHalf n) :
    q ∈ capillaryOffset θ ν t '' Γ := by
  obtain ⟨z,d,hd,hs,hr⟩ := shifted_decomposition h ht hq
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

