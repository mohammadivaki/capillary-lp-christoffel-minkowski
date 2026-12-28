import CapillaryLp.ConstructSurface

/-! # The vertical segments of the enclosed body -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

def down (q : E (n+1)) (t : ℝ) := q - (t * ⟪q,vertical n⟫) • vertical n

def columns (Γ : Set (E (n+1))) :=
  (fun p : E (n+1) × ℝ => down p.1 p.2) '' (Γ ×ˢ Icc 0 1)

theorem down_cont (n : ℕ) :
    Continuous (fun p : E (n+1) × ℝ => down p.1 p.2) := by unfold down; fun_prop

theorem columns_compact (h : IsCompact Γ) : IsCompact (columns Γ) :=
  (h.prod isCompact_Icc).image (down_cont n)

theorem vertical_ne (n : ℕ) : vertical n ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [vertical_unit]; norm_num)

theorem down_segment (q : E (n+1)) (t : ℝ) :
    down q t = (1-t) • q + t • down q 1 := by
  simp only [down,one_mul,mul_smul]
  module

namespace CapillarySurface

theorem inside_above (h : CapillarySurface θ Γ K ν)
    (hq : q ∈ _root_.interior (K : Set (E (n+1)))) : 0 < ⟪q,vertical n⟫ := by
  have hm := interior_subset hq
  refine lt_of_le_of_ne (h.upper hm) ?_
  intro he
  have hn : -vertical n ∈ supportingNormals K q := by
    refine ⟨hm,fun y hy => ?_⟩
    rw [inner_neg_right,inner_neg_right,neg_le_neg_iff,← he]
    exact h.upper hy
  exact (supporting_frontier (by rw [norm_neg,vertical_unit]) hn).2 hq

theorem inside_column (h : CapillarySurface θ Γ K ν)
    (hq : q ∈ _root_.interior (K : Set (E (n+1)))) : q ∈ columns Γ := by
  obtain ⟨t,ht,hb⟩ := ray_frontier K.isCompact (interior_subset hq) (vertical_ne n)
  have he : ⟪q + t • vertical n,vertical n⟫ = ⟪q,vertical n⟫ + t := by
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,vertical_unit,one_pow,mul_one]
  have hp := h.inside_above hq
  have ha := add_pos_of_pos_of_nonneg hp ht
  rw [h.boundary] at hb
  have hx := hb.resolve_right (fun hh => ha.ne' (he.symm.trans hh.2))
  refine ⟨(q+t • vertical n,t/(⟪q,vertical n⟫+t)),⟨hx,div_nonneg ht ha.le,
    (div_le_one ha).mpr (by linarith)⟩,?_⟩
  simp only [down,he,div_mul_cancel₀ _ ha.ne',add_sub_cancel_right]

theorem inside_base (h : CapillarySurface θ Γ K ν) (hθ : Acute θ)
    (hq : q ∈ _root_.interior (K : Set (E (n+1)))) : down q 1 ∈ K := by
  obtain ⟨t,ht,hb⟩ := ray_frontier K.isCompact (interior_subset hq)
    (neg_ne_zero.mpr (vertical_ne n))
  have ht' : 0 < t := ht.lt_of_ne (by
    rintro rfl
    rw [zero_smul,add_zero] at hb
    exact hb.2 hq)
  rw [h.boundary] at hb
  rcases hb with hh|⟨hk,hh⟩
  · have hm := (h.outward _ hh).2 q (interior_subset hq)
    rw [inner_add_left,real_inner_smul_left,inner_neg_left,real_inner_comm (ν _) (vertical n),
      le_add_iff_nonneg_right] at hm
    exact (not_le_of_gt (mul_neg_of_pos_of_neg ht'
      (neg_neg_of_pos (hθ.cos_pos.trans_le (h.normal_height hh)))) hm).elim
  · change ⟪q + t • -vertical n,vertical n⟫ = 0 at hh
    rw [inner_add_left,real_inner_smul_left,inner_neg_left,real_inner_self_eq_norm_sq,
      vertical_unit,one_pow,mul_neg_one,← sub_eq_add_neg,sub_eq_zero] at hh
    rw [down,one_mul,hh,sub_eq_add_neg,← smul_neg]
    exact hk

theorem extend_closed (h : CapillarySurface θ Γ K ν) {A : Set (E (n+1))} (ha : IsClosed A)
    (hs : _root_.interior (K : Set (E (n+1))) ⊆ A) : (K : Set (E (n+1))) ⊆ A := by
  have he := closure_minimal hs ha
  rwa [K.convex.closure_interior_eq_closure_of_nonempty_interior h.interior,
    K.isClosed.closure_eq] at he

theorem base_mem (h : CapillarySurface θ Γ K ν) (hθ : Acute θ) (hq : q ∈ K) :
    down q 1 ∈ K :=
  h.extend_closed (K.isClosed.preimage (show Continuous (fun q => down q 1) by
    unfold down; fun_prop)) (fun _ hz => h.inside_base hθ hz) hq

theorem columns_eq (h : CapillarySurface θ Γ K ν) (hθ : Acute θ) :
    (K : Set (E (n+1))) = columns Γ := by
  refine Subset.antisymm (h.extend_closed (columns_compact h.compact).isClosed
    (fun _ hq => h.inside_column hq)) ?_
  rintro _ ⟨⟨q,t⟩,⟨hq,ht⟩,rfl⟩
  change down q t ∈ K
  rw [down_segment]
  exact K.convex (h.mem hq) (h.base_mem hθ (h.mem hq))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

end CapillarySurface

end CapillaryLp

