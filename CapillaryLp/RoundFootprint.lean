import CapillaryLp.GeometricHeight
import CapillaryLp.GraphDuality

/-! # The common inner and outer radius of a rotational cap -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory
namespace Rotation

variable {a b c t r p Q H l M : ℝ} {φ : E n → ℝ}

theorem horizontal_sphere (hs : RotationalSurface (sheet R u)) (hx : x ∈ footprint R u)
    (hy : ‖y‖ = ‖x‖) : y ∈ footprint R u := by
  obtain ⟨v,hv,rfl⟩ := hx
  have hh : ambient n (y,height u v) ∈ sheet R u := by
    refine hs (position u v) (mem_image_of_mem _ hv) _ ?_ ?_
    · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [position,ambient_norm_sq,ambient_norm_sq,point]
      simp only [hy]
    · rw [position,vertical_component,vertical_component]
      rfl
  obtain ⟨a,ha,he⟩ := hh
  exact ⟨a,ha,congrArg Prod.fst ((ambient n).injective he)⟩

theorem ball_footprint (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hs : RotationalSurface (sheet R u)) :
    ∃ r : ℝ, 0 ≤ r ∧ footprint R u = disk n r := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have he : (footprint R u).Nonempty :=
    ⟨_,mem_image_of_mem _ (zero_mem_disk n hR.le)⟩
  obtain ⟨x,hx,hm⟩ := (footprint_compact hu).exists_isMaxOn he continuous_norm.continuousOn
  refine ⟨‖x‖,norm_nonneg _,Subset.antisymm (fun y hy => mem_disk.mpr (hm hy)) ?_⟩
  rw [disk,← convexHull_sphere_eq_closedBall]
  exact convexHull_min (fun y hy => horizontal_sphere hs hx
    (mem_sphere_zero_iff_norm.mp hy)) (footprint_convex hn hR hu)

theorem grad_pole (hu : Cap R u) (hR : 0 < R) (he : EvenOn R u) : gradient u 0 = 0 := by
  have hm : IsMinOn u (disk n R) 0 := fun _ hx => hu.pole_min he hx
  rw [gradient,(hm.isLocalMin (closedBall_mem_nhds _ hR)).fderiv_eq_zero,map_zero]

theorem height_le_radius (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (he : EvenOn R u) (hf : footprint R u = disk n r) : u 0 ≤ R*r := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨y,hy⟩ := (NormedSpace.sphere_nonempty (x:=(0:E n))).mpr hR.le
  have hd := sphere_subset_closedBall hy
  have h := hu.pole_min he hd
  have hg : gradient u y ∈ disk n r := hf ▸ (show gradient u y ∈ footprint R u from
    mem_image_of_mem _ hd)
  have hy' := mem_sphere_zero_iff_norm.mp hy
  rw [← hu.robin _ hy',← inner_gradient_left] at h
  exact h.trans ((real_inner_le_norm _ _).trans (by
    rw [hy',mul_comm R]
    exact mul_le_mul_of_nonneg_right (mem_disk.mp hg) hR.le))

theorem support_le_radius (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (he : EvenOn R u) (hf : footprint R u = disk n r) (hx : x ∈ disk n R) :
    support u x ≤ (1+R)*r := by
  have hg : gradient u x ∈ disk n r := hf ▸ (show gradient u x ∈ footprint R u from
    mem_image_of_mem _ hx)
  have hp := hu.height_nn hn hx
  have hr := height_le_radius hn hR hu he hf
  have ha := hu.height_le hx
  have ht := real_inner_le_norm (gradient u x) x
  have hb : ‖x‖ ≤ w x := le_of_sq_le_sq (by rw [w_sq]; linarith) (w_pos x).le
  rw [support,div_le_iff₀ (w_pos x)]
  rw [height,← inner_gradient_left] at hp ha
  have hl := mul_le_mul (mem_disk.mp hg) hb (norm_nonneg _) ((norm_nonneg _).trans (mem_disk.mp hg))
  nlinarith only [ha,ht,hl,hr,mul_le_mul_of_nonneg_left (one_le_w x) ((hu.height_nn hn hx).trans
    ((hu.height_le hx).trans hr))]


end Rotation

end CapillaryLp

