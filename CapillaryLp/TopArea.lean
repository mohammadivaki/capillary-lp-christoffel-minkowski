import CapillaryLp.FirstCoefficient

/-! # The surface area measure of the closed body, Remark 2.8 -/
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

theorem prod_components {d r t : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (h : d^2 + t^2 < r^2) :
    d ≤ r ∧ t ∈ Ioo (-r) r := by
  exact ⟨by nlinarith [sq_nonneg t],by constructor <;> nlinarith [sq_nonneg d]⟩

theorem edge_layer (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (r : ℝ) :
    gap (solid R u) ⁻¹' sector r (otherNormals n R) ⊆
      ambient n '' (cthickening r (edge R u) ×ˢ Ioo (-r) r) := by
  rintro q ⟨hd,hr,hw⟩
  obtain ⟨x,hx,hf⟩ := foot_on_rim hn hR hu hd hw
  obtain ⟨⟨y,t⟩,rfl⟩ := (ambient n).surjective q
  have hr' := hd.trans hr
  rw [gap,← hf,position,← map_sub] at hr
  have hh := pow_lt_pow_left₀ hr (norm_nonneg _) (by decide : 2 ≠ 0)
  rw [ambient_norm_sq,Prod.fst_sub,Prod.snd_sub,point,
    height_boundary hu.robin (mem_sphere_zero_iff_norm.mp hx),sub_zero] at hh
  obtain ⟨ha,hb⟩ := prod_components (norm_nonneg _) hr' hh
  exact ⟨(y,t),⟨mem_cthickening_of_dist_le y (gradient u x) r (edge R u)
    (mem_image_of_mem (gradient u) hx) (by rw [dist_eq_norm]; exact ha),hb⟩,rfl⟩

theorem edge_bound (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hr : 0 < r) :
    (tube (solid R u) r).real (otherNormals n R) / r ≤
      2 * volume.real (cthickening r (edge R u)) := by
  have ht := measure_mono (μ:=volume) (edge_layer hn hR hu r)
  rw [ambient_volume] at ht
  change _ ≤ volume.prod volume (cthickening r (edge R u) ×ˢ Ioo (-r) r) at ht
  rw [Measure.prod_prod,Real.volume_Ioo,sub_neg_eq_add] at ht
  have hf : volume (cthickening r (edge R u)) ≠ ⊤ :=
    (edge_compact hu).isBounded.cthickening.measure_lt_top.ne
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top) ht
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at he
  rw [measureReal_def,tube_apply _ _ (otherNormals_meas _ _),div_le_iff₀ hr,
    measureReal_def]
  exact he.trans_eq (by ring)

theorem top_outside_zero (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    areaMeasure (solid R u) n (otherNormals n R) = 0 := by
  have hl := tendsto_measure_cthickening_of_isCompact (μ:=volume) (edge_compact hu)
  rw [edge_null hn hu] at hl
  have ht := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl).const_mul (2:ℝ)
  rw [ENNReal.toReal_zero,mul_zero] at ht
  have he := le_of_tendsto_of_tendsto (top_derivative (solid R u) (otherNormals n R))
    (ht.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
    (by filter_upwards [self_mem_nhdsWithin] with r hr; exact edge_bound hn hR hu hr)
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm he ENNReal.toReal_nonneg)
    |>.resolve_right (measure_ne_top _ _)

theorem top_area_measure (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    areaMeasure (solid R u) n =
      push R direction (areaDensity u) + volume (footprint R u) • Measure.dirac (-vertical n) := by
  have he : areaDensity u = fun x => w x * area n u x := by
    funext x
    rw [areaDensity,area,mixedHess,md_top]
  rw [he,push_classical (solid_patch hn hR hu) hu le_rfl,← bottom_area hn hR hu,
    ← Measure.restrict_singleton,← Measure.restrict_union
      (disjoint_singleton_right.mpr (minus_vertical_outside n R)) (measurableSet_singleton _)]
  exact (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (top_outside_zero hn hR hu))).symm

end CapillaryLp

