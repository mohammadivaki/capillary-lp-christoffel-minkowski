import CapillaryLp.Graph

/-! # The cone and spherical cap contained in the even graph -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {x y : E n}

open scoped Pointwise

variable {Ω : Set (E n)} {f : E n → ℝ} {θ : ℝ}

def underGraph (Ω : Set (E n)) (f : E n → ℝ) : Set (Space n) :=
  {z | z.1 ∈ Ω ∧ 0 ≤ z.2 ∧ z.2 ≤ -f z.1}

def graphCone (n : ℕ) (R H : ℝ) : Set (Space n) :=
  {z | 0 ≤ z.2 ∧ ‖z.1‖ * R + z.2 ≤ H}

theorem even_min (hf : ConvexOn ℝ Ω f)
    (he : ∀ x ∈ Ω, -x ∈ Ω ∧ f (-x) = f x) (hx : x ∈ Ω) :
    (0:E n) ∈ Ω ∧ f 0 ≤ f x := by
  obtain ⟨hy,heq⟩ := he x hx
  have he' : (1/2:ℝ) • x + (1/2:ℝ) • -x = 0 := by module
  constructor
  · rw [← he']
    exact hf.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  · have h := hf.2 hx hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)
    rw [he',heq,smul_eq_mul] at h
    linarith

theorem CapillaryGraph.disk_subset (hf : CapillaryGraph θ Ω f) (hθ : Acute θ)
    (hz : 0 ∈ Ω) : disk n (-f 0 / Real.tan θ) ⊆ Ω :=
  GraphSegment.disk_subset (G := gradient f) hf.compact hf.convex.1
    (fun z hz => (hf.diff z hz).hasGradientAt.hasFDerivAt.hasFDerivWithinAt)
    (fun _ hz => hf.grad hθ hz) hf.boundary hθ.tan_pos hz

theorem CapillaryGraph.cone_subset (hf : CapillaryGraph θ Ω f) (hθ : Acute θ)
    (hz : 0 ∈ Ω) : graphCone n (Real.tan θ) (-f 0) ⊆ underGraph Ω f := by
  rintro z ⟨hz₁,hz₂⟩
  have hy := hf.disk_subset hθ hz (mem_disk.mpr
    ((le_div_iff₀ hθ.tan_pos).mpr ((le_add_of_nonneg_right hz₁).trans hz₂)))
  have hb := GraphSegment.radial (G := gradient f) hf.convex.1
    (fun y h => (hf.diff y h).hasGradientAt.hasFDerivAt.hasFDerivWithinAt)
    (fun _ h => hf.grad hθ h) hz hy
  exact ⟨hy,hz₁,by linarith⟩

theorem model_upper (hθ : Acute θ) (hx : x ∈ disk n (Real.tan θ)) :
    model (Real.tan θ) x ≤ Real.tan θ * Real.sin θ := by
  rw [model_angle hθ.cos_pos]
  have hw := w_le hx
  have he : Real.sqrt (1 + Real.tan θ^2) = (Real.cos θ)⁻¹ := by
    rw [← Real.inv_sqrt_one_add_tan_sq hθ.cos_pos,inv_inv]
  rw [he] at hw
  refine le_trans (sub_le_sub hw le_rfl) ?_
  rw [Real.tan_eq_sin_div_cos]
  have hc := hθ.cos_pos
  field_simp
  nlinarith only [Real.sin_sq_add_cos_sq θ]

theorem model_in_cone (n : ℕ) (hθ : Acute θ) {H : ℝ} (hh : 0 ≤ H) :
    (H/(Real.tan θ * Real.sin θ)) • body (Real.tan θ) (model (n := n) (Real.tan θ)) ⊆
      graphCone n (Real.tan θ) H := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
  have hp := mul_pos hθ.tan_pos hs
  intro z hz
  have hm := mem_smul_set.mp hz
  obtain ⟨y,hy,rfl⟩ := hm
  have h := mem_body_smul (div_nonneg hh hp.le) hy
  refine ⟨h.1,add_le_of_le_sub_right (dual_estimate hθ.tan_pos _ ?_)⟩
  intro x hx
  apply le_sub_iff_add_le.mpr
  refine (h.2 _ hx).trans ?_
  exact (mul_le_mul_of_nonneg_left (model_upper hθ hx) (div_nonneg hh hp.le)).trans_eq
    (div_mul_cancel₀ _ hp.ne')

theorem theorem_2_9 (hf : CapillaryGraph θ Ω f) (hθ : Acute θ) (hn : 0 < n) :
    (∀ x ∈ Ω, ‖gradient f x‖ ≤ Real.tan θ ∧ |f x| ≤ infDist x (frontier Ω) * Real.tan θ) ∧
    (Ω.Nonempty → (∀ x ∈ Ω, -x ∈ Ω ∧ f (-x) = f x) →
      IsGreatest ((fun x => |f x|) '' Ω) (-f 0) ∧ disk n (-f 0 / Real.tan θ) ⊆ Ω ∧
        (-f 0/(Real.tan θ * Real.sin θ)) • body (Real.tan θ) (model (Real.tan θ)) ⊆
          underGraph Ω f) := by
  refine ⟨fun _ hx => ⟨hf.grad hθ hx,hf.dist_bound hθ hn hx⟩,?_⟩
  rintro ⟨x,hx⟩ he
  have hz := (even_min hf.convex he hx).1
  have hn := hf.nonpos _ hz
  refine ⟨⟨⟨_,hz,abs_of_nonpos hn⟩,?_⟩,hf.disk_subset hθ hz,
    (model_in_cone n hθ (neg_nonneg.mpr hn)).trans (hf.cone_subset hθ hz)⟩
  rintro _ ⟨y,hy,rfl⟩
  change |f y| ≤ -f 0
  rw [abs_of_nonpos (hf.nonpos _ hy)]
  exact neg_le_neg (even_min hf.convex he hy).2


end CapillaryLp

