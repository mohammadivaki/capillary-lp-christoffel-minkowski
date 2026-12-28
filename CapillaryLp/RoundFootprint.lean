import CapillaryLp.GeometricEquation
import CapillaryLp.GraphDuality
import CapillaryLp.Cone

/-! # The common inner and outer radius of a rotational cap -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {Γ : Set (E (n+1))}

/-- A surface invariant under rotation around the vertical axis. -/
def RotationalSurface (Γ : Set (E (n+1))) : Prop :=
  ∀ q ∈ Γ, ∀ z, ‖z‖ = ‖q‖ → ⟪z,vertical n⟫ = ⟪q,vertical n⟫ → z ∈ Γ

theorem RotationalSurface.even (h : RotationalSurface Γ) : EvenSurface Γ := by
  intro q hq
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  refine h _ hq _ ?_ ?_
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [reflection_ambient,ambient_norm_sq,ambient_norm_sq]
    simp [reflection]
  · rw [reflection_ambient,vertical_component,vertical_component]
    rfl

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

theorem height_le_radius (hn : 0 < n) (hθ : Acute θ) (hu : Cap (Real.tan θ) u)
    (hs : Smooth (Real.tan θ) u) (he : EvenOn (Real.tan θ) u)
    (hf : footprint (Real.tan θ) u = disk n r) : u 0 ≤ Real.tan θ*r := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have ht := hθ.tan_pos
  obtain ⟨G,hG⟩ := (hu.potential hs).inverse
  have hg := hu.graph_dual hn hθ hs hG
  have hz := zero_mem_disk n ht.le
  have hd := ((theorem_2_9 hg.graph hθ hn).1 _ (mem_image_of_mem (gradient u) hz)).2
  rw [hG.legendre_value hz,height_zero,abs_neg,grad_pole hu ht he] at hd
  obtain ⟨y,hy⟩ := (NormedSpace.sphere_nonempty (x:=(0:E n))).mpr ht.le
  have hy' := sphere_subset_closedBall hy
  have hb := (hu.grad_boundary hs ht hy').mpr (mem_sphere_zero_iff_norm.mp hy)
  have hr : gradient u y ∈ disk n r := hf ▸
    (show gradient u y ∈ footprint (Real.tan θ) u from mem_image_of_mem _ hy')
  have hi := infDist_le_dist_of_mem (x:=(0:E n)) hb
  rw [dist_zero_left] at hi
  rw [mul_comm]
  exact (le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_right
    (hi.trans (mem_disk.mp hr)) ht.le))

theorem support_le_radius (hn : 0 < n) (hu : Cap R u)
    (hf : footprint R u = disk n r) (hx : x ∈ disk n R) :
    support u x ≤ r + u 0 := by
  have hg : gradient u x ∈ disk n r := hf ▸ (show gradient u x ∈ footprint R u from
    mem_image_of_mem _ hx)
  have hp := hu.height_nn hn hx
  have ha := hu.height_le hx
  have ht := real_inner_le_norm (gradient u x) x
  have hb : ‖x‖ ≤ w x := le_of_sq_le_sq (by rw [w_sq]; linarith) (w_pos x).le
  have hh := mul_le_mul_of_nonneg_left (one_le_w x) (hp.trans ha)
  rw [support,div_le_iff₀ (w_pos x)]
  rw [height,← inner_gradient_left] at ha
  have hl := mul_le_mul (mem_disk.mp hg) hb (norm_nonneg _) ((norm_nonneg _).trans (mem_disk.mp hg))
  nlinarith only [ha,ht,hl,hh]

end Rotation

end CapillaryLp
