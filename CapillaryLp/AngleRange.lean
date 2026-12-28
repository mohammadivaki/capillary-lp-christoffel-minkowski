import CapillaryLp.VerticalSegments
import CapillaryLp.LocalGauss

/-! # The capillary angle and the full range of normal directions -/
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

def Angle (θ : ℝ) : Prop := 0 < θ ∧ θ < Real.pi

theorem Angle.cos_abs (hθ : Angle θ) : |Real.cos θ| < 1 := by
  have hh := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [abs_lt]
  constructor <;> nlinarith [Real.sin_sq_add_cos_sq θ]

theorem Angle.lower (hθ : Angle θ) : -1 < Real.cos θ :=
  (abs_lt.mp hθ.cos_abs).1

theorem Angle.upper (hθ : Angle θ) : Real.cos θ < 1 :=
  (abs_lt.mp hθ.cos_abs).2

theorem of_acute (hθ : Acute θ) : Angle θ :=
  ⟨hθ.1,by linarith [hθ.2,Real.pi_pos]⟩

def directions (n : ℕ) (θ : ℝ) :=
  {d : E (n+1) | ‖d‖ = 1 ∧ Real.cos θ ≤ ⟪d,vertical n⟫}

theorem floor_iff (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hq : q ∈ Γ) :
    ⟪q,vertical n⟫ = 0 ↔ ⟪ν q,vertical n⟫ = Real.cos θ := by
  refine ⟨fun he => h.angle _ ⟨hq,he⟩,fun he => ?_⟩
  rcases (h.above hq).eq_or_lt with hh|hh
  · exact hh.symm
  have hc := h.interior_critical hq hh (fun _ hz => he.le.trans (h.normal_height hz))
  rw [hc,real_inner_self_eq_norm_sq,vertical_unit,one_pow] at he
  exact (hθ.upper.ne he.symm).elim

theorem segment_frontier (ha : a ∈ K) (hb : b ∉ K) :
    ∃ s ∈ Icc (0:ℝ) 1, (1-s) • a + s • b ∈ frontier (K : Set (E (n+1))) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem ha hb).symm
  obtain ⟨s,hs,hb'⟩ := ray_frontier K.isCompact ha hne
  refine ⟨s,⟨hs,?_⟩,by rwa [show (1-s) • a + s • b = a + s • (b - a) by module]⟩
  by_contra! ht
  have hp := zero_lt_one.trans ht
  have hi : s⁻¹ ∈ Icc (0:ℝ) 1 := ⟨by positivity,inv_le_one_of_one_le₀ ht.le⟩
  have he := K.convex.add_smul_sub_mem ha (K.isClosed.frontier_subset hb') hi
  rw [add_sub_cancel_left,inv_smul_smul₀ hp.ne',add_sub_cancel] at he
  exact hb he

theorem supporting_strict (hd : ‖d‖ = 1) (hs : d ∈ supportingNormals K q)
    (hz : z ∈ interior (K : Set (E (n+1)))) : ⟪z-q,d⟫ < 0 := by
  have hm := interior_subset hz
  rw [inner_sub_left,sub_neg]
  refine (hs.2 _ hm).lt_of_ne fun he => ?_
  have hn : d ∈ supportingNormals K z := ⟨hm,fun x hx => (hs.2 x hx).trans_eq he.symm⟩
  exact (supporting_frontier hd hn).2 hz


end Wide

end CapillaryLp

