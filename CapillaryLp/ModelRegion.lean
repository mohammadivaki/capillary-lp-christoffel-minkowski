import CapillaryLp.WideSteiner

/-! # The translated spherical cap and its boundary -/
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

variable {Z : E n → E (n+1)}

variable {j : ℕ} {u₀ : Space n}


def roundCap (n : ℕ) (θ r : ℝ) :=
  {q ∈ upperHalf n | ‖q + (r * Real.cos θ) • vertical n‖ = r}

def unitCap (n : ℕ) (θ : ℝ) := roundCap n θ 1

def translate (θ : ℝ) (q : E (n+1)) := q + Real.cos θ • vertical n

def modelPoint (θ : ℝ) (x : E n) := stereo x - Real.cos θ • vertical n

theorem mem_unitCap :
    q ∈ unitCap n θ ↔ q ∈ upperHalf n ∧ ‖translate θ q‖ = 1 := by
  simp [unitCap,roundCap,translate]

theorem translated_height (θ : ℝ) (q : E (n+1)) :
    ⟪translate θ q,vertical n⟫ = ⟪q,vertical n⟫ + Real.cos θ := by
  rw [translate,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    vertical_unit,one_pow,mul_one]

theorem translate_iff :
    translate θ q ∈ directions n θ ↔ q ∈ unitCap n θ := by
  rw [mem_unitCap]
  simp [directions,translated_height,upperHalf,and_comm]

theorem translate_model (θ : ℝ) (x : E n) : translate θ (modelPoint θ x) = stereo x :=
  sub_add_cancel _ _

theorem translated_bijective (n : ℕ) (θ : ℝ) :
    BijOn (translate θ) (unitCap n θ) (directions n θ) := by
  refine ⟨fun _ h => translate_iff.mpr h,fun _ _ _ _ h => add_right_cancel h,fun d hd => ?_⟩
  refine ⟨d - Real.cos θ • vertical n,translate_iff.mp ?_,sub_add_cancel _ _⟩
  rwa [translate,sub_add_cancel]

theorem model_bijective (n : ℕ) (hθ : Angle θ) :
    BijOn (modelPoint θ) (disk n (radius θ)) (unitCap n θ) := by
  have he (x : E n) : modelPoint θ x ∈ unitCap n θ ↔ x ∈ disk n (radius θ) := by
    rw [← translate_iff,translate_model,stereo_region hθ]
  refine ⟨fun _ hx => (he _).mpr hx,fun x _ y _ h => stereo_inj n (sub_left_inj.mp h),
    fun q hq => ?_⟩
  obtain ⟨x,hx,hx'⟩ := (stereo_bijective n hθ).surjOn (translate_iff.mpr hq)
  exact ⟨x,hx,(translated_bijective n θ).injOn ((he x).mpr hx) hq
    ((translate_model θ x).trans hx')⟩

theorem model_smooth (n : ℕ) (θ : ℝ) : ContDiff ℝ ∞ (modelPoint (n:=n) θ) :=
  (stereo_smooth n).sub contDiff_const

theorem unitCap_acute (n : ℕ) (hθ : Acute θ) :
    unitCap n θ = translatedCap n (Real.tan θ) := by
  ext q
  rw [mem_unitCap,mem_translatedCap hθ]
  rfl

theorem roundCap_scale (n : ℕ) (θ : ℝ) (hr : 0 < r) :
    roundCap n θ r = r • unitCap n θ := by
  ext q
  have he (p : E (n+1)) : r • p ∈ roundCap n θ r ↔ p ∈ unitCap n θ := by
    rw [mem_unitCap]
    change 0 ≤ ⟪r • p,vertical n⟫ ∧ ‖r • p + (r * Real.cos θ) • vertical n‖ = r ↔
      0 ≤ ⟪p,vertical n⟫ ∧ ‖p + Real.cos θ • vertical n‖ = 1
    rw [real_inner_smul_left,← smul_smul,← smul_add,norm_smul,Real.norm_of_nonneg hr.le,
      mul_nonneg_iff_of_pos_left hr,mul_eq_left₀ hr.ne']
  constructor
  · intro hq
    have hh := smul_inv_smul₀ hr.ne' q
    exact ⟨_,(he _).mp (hh.symm ▸ hq),hh⟩
  · rintro ⟨p,hp,rfl⟩
    exact (he _).mpr hp

theorem round_rim (hθ : Angle θ) (hr : 0 ≤ r) (hq : q ∈ ground n) :
    q ∈ roundCap n θ r ↔ ‖q‖ = r * Real.sin θ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  change ⟪q,vertical n⟫ = 0 at hq
  change 0 ≤ ⟪q,vertical n⟫ ∧ ‖_‖ = r ↔ _
  rw [and_iff_right hq.ge,← sq_eq_sq₀ (norm_nonneg _) hr,norm_add_sq_real,
    real_inner_smul_right,hq,norm_smul,vertical_unit,mul_one,Real.norm_eq_abs,sq_abs,
    ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr hs.le)]
  constructor <;> intro ha <;> nlinarith [congrArg (fun t => r^2*t) (Real.sin_sq_add_cos_sq θ)]

theorem model_contact (hn : 0 < n) (hθ : Angle θ) :
    (unitCap n θ ∩ ground n).Nonempty := by
  let i : Fin n := ⟨0,hn⟩
  let q := horizontal (Real.sin θ • e i)
  have hg : q ∈ ground n := vertical_component (_,0)
  refine ⟨q,(round_rim hθ zero_le_one hg).mpr ?_,hg⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [show ‖q‖ = ‖Real.sin θ • e i‖ from
    (horizontal_isometry n).norm_map_of_map_zero (by simp [horizontal]) _,
    norm_smul,Real.norm_of_nonneg hs.le]
  simp [e]


end Wide

end CapillaryLp

