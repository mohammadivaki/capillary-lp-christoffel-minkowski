import CapillaryLp.RimNormals

/-! # The exposed bottom face and its outer parallel layer -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory Steiner
open scoped ENNReal

variable {K : Solid (n+1)} {z p : Space n} {S : Set (E n)} {k j : ℕ} {r : ℝ}

variable {f g : E n → ℝ} {e : E n → E (n+1)} {W : Set (E (n+1))}

variable {q d : E (n+1)} {a b : ℝ}

def footprint (R : ℝ) (u : E n → ℝ) := gradient u '' disk n R
def edge (R : ℝ) (u : E n → ℝ) := gradient u '' sphere 0 R

theorem footprint_compact (hu : Cap R u) : IsCompact (footprint R u) :=
  (disk_compact n R).image_of_continuousOn hu.reg.grad_cont

theorem edge_compact (hu : Cap R u) : IsCompact (edge R u) :=
  (isCompact_sphere _ _).image_of_continuousOn (hu.reg.grad_cont.mono sphere_subset_closedBall)

theorem edge_null (hn : 0 < n) (hu : Cap R u) : volume (edge R u) = 0 := by
  apply MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    _ (fun x hx => (grad_diff (hu.reg _ (sphere_subset_closedBall hx))).differentiableWithinAt)
    (sphere_null hn R)

theorem base_mem (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    ambient n (x,0) ∈ solid R u ↔ x ∈ footprint R u := by
  rw [mem_solid hn hR hu,hu.body_eq hn hR]
  constructor
  · rintro ⟨_,y,hy,he,_⟩
    exact ⟨y,hy,he⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨le_rfl,_,hy,rfl,hu.height_nn hn hy⟩

theorem bottom_face (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (ha : 0 < a) :
    a • (-vertical n) ∈ supportingNormals (solid R u) q ↔
      ∃ x ∈ footprint R u, q = ambient n (x,0) := by
  constructor
  · intro h
    obtain ⟨⟨x,t⟩,rfl⟩ := (ambient n).surjective q
    have ht := solid_upper hn hR hu h.1
    have he := h.2 _ ((base_mem hn hR hu).mpr
      (mem_image_of_mem (gradient u) (zero_mem_disk n hR.le)))
    rw [real_inner_smul_right,real_inner_smul_right,mul_le_mul_iff_right₀ ha,
      inner_neg_right,inner_neg_right,neg_le_neg_iff,vertical_component,vertical_component] at he
    rw [vertical_component] at ht
    have hz : t = 0 := le_antisymm he ht
    subst t
    exact ⟨x,(base_mem hn hR hu).mp h.1,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨(base_mem hn hR hu).mpr hx,fun y hy => ?_⟩
    rw [real_inner_smul_right,real_inner_smul_right,mul_le_mul_iff_right₀ ha,
      inner_neg_right,inner_neg_right,neg_le_neg_iff,vertical_component]
    exact solid_upper hn hR hu hy

theorem bottom_tube (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (r : ℝ) :
    gap (solid R u) ⁻¹' sector r {-vertical n} =
      ambient n '' (footprint R u ×ˢ Ioo (-r) 0) := by
  have he (x : E n) (t : ℝ) :
      ambient n (x,0) + t • (-vertical n) = ambient n (x,-t) := by
    rw [smul_neg,vertical,← map_smul,← map_neg,← map_add]
    simp
  ext q
  constructor
  · rintro ⟨ht,hr,hd⟩
    let d := gap (solid R u) q
    have hg : ‖d‖ • (-vertical n) = d := by
      change unit d = -vertical n at hd
      rw [← hd,norm_smul_unit]
    have hf := foot_support (solid R u) q
    change foot (solid R u) q ∈ Convex.supportFaceSet _ d at hf
    rw [← hg] at hf
    obtain ⟨x,hx,hf'⟩ := (bottom_face hn hR hu ht).mp hf
    refine ⟨(x,-‖d‖),⟨hx,neg_lt_neg hr,neg_lt_zero.mpr ht⟩,?_⟩
    rw [← he,← hf',hg]
    exact add_sub_cancel _ _
  · rintro ⟨⟨x,t⟩,⟨hx,hl,hr⟩,rfl⟩
    have ht : 0 < -t := neg_pos.mpr hr
    have hf := (bottom_face hn hR hu ht (q:=ambient n (x,0))).mpr ⟨x,hx,rfl⟩
    have hg := gap_add hf
    rw [he,neg_neg] at hg
    rw [mem_preimage,hg,sector_smul (by rw [norm_neg,vertical_unit]) ht]
    exact ⟨neg_lt.mp hl,rfl⟩

end CapillaryLp

