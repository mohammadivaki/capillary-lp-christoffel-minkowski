import CapillaryLp.Exposed
import CapillaryLp.Steiner
import CapillaryLp.Area

/-! # The nearest point in the ordinary parallel layer -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory Steiner
open scoped ENNReal

variable {K : Solid (n+1)} {z p : Space n} {S : Set (E n)} {k j : ℕ} {r : ℝ}

theorem ambient_sweep (u : E n → ℝ) (x : E n) (r : ℝ) :
    ambient n (sweep u w (x,r)) = ambient n (point u x) + r • direction x := by
  simp only [sweep,direction,normal_eq_point,map_add,map_smul]

theorem Patch.gap_sweep (h : Patch K R u) (hx : x ∈ disk n R) (hr : 0 < r) :
    gap K (ambient n (sweep u w (x,r))) = r • direction x := by
  rw [ambient_sweep]
  exact gap_add ((h.exposed hx hr).mpr rfl)

theorem Patch.sweep_injective (h : Patch K R u) :
    InjOn (sweep u w) (disk n R ×ˢ Ioi 0) := by
  rintro ⟨x,t⟩ ⟨hx,ht⟩ ⟨y,s⟩ ⟨hy,hs⟩ he
  have hh := congrArg (fun z => gap K (ambient n z)) he
  change gap K (ambient n (sweep u w (x,t))) = gap K (ambient n (sweep u w (y,s))) at hh
  rw [h.gap_sweep hx ht,h.gap_sweep hy hs] at hh
  have ht' := congrArg norm hh
  rw [norm_smul,norm_smul,direction_unit,direction_unit,Real.norm_of_nonneg (le_of_lt ht),
    Real.norm_of_nonneg (le_of_lt hs),mul_one,mul_one] at ht'
  subst s
  exact Prod.ext (direction_inj n (smul_right_injective _ (ne_of_gt ht) hh)) rfl

theorem Patch.layer_eq (h : Patch K R u) (hs : S ⊆ disk n R) (r : ℝ) :
    gap K ⁻¹' sector r (direction '' S) =
      ambient n '' (sweep u w '' (S ×ˢ Ioo 0 r)) := by
  ext q
  constructor
  · rintro ⟨ht,hr,x,hx,he⟩
    have hg : ‖gap K q‖ • direction x = gap K q := by rw [he,norm_smul_unit]
    have hf := foot_support K q
    rw [← hg] at hf
    have hf' := (h.exposed (hs hx) ht).mp hf
    refine ⟨_,⟨(x,‖gap K q‖),⟨hx,ht,hr⟩,rfl⟩,?_⟩
    rw [ambient_sweep,← hf',hg,gap,add_sub_cancel]
  · rintro ⟨_,⟨⟨x,t⟩,⟨hx,ht,hr⟩,rfl⟩,rfl⟩
    rw [mem_preimage,h.gap_sweep (hs hx) ht,sector_smul (direction_unit x) ht]
    exact ⟨hr,mem_image_of_mem _ hx⟩

theorem Patch.sweep_measure (h : Patch K R u) (hs : S ⊆ disk n R) (hm : MeasurableSet S)
    (r : ℝ) :
    tube K r (direction '' S) = volume (sweep u w '' (S ×ˢ Ioo 0 r)) := by
  rw [tube_apply _ _ ((direction_meas n).measurableSet_image' hm),h.layer_eq hs,ambient_volume]

end CapillaryLp

