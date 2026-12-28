import CapillaryLp.ConvexSlope
import CapillaryLp.GraphNormals
import CapillaryLp.SolidBoundary

/-! # The convex body enclosed by a graph and its base -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

open scoped Pointwise

variable {Y : E n → E (n+1)} {a : E n} {H : ℝ}


theorem underGraph_convex (hf : ConvexOn ℝ Ω f) : Convex ℝ (underGraph Ω f) := by
  rintro ⟨x,u⟩ ⟨hx,hu,hu'⟩ ⟨y,v⟩ ⟨hy,hv,hv'⟩ s t hs ht he
  refine ⟨hf.1 hx hy hs ht he,add_nonneg (mul_nonneg hs hu) (mul_nonneg ht hv),?_⟩
  have hh := hf.2 hx hy hs ht he
  change u ≤ -f x at hu'
  change v ≤ -f y at hv'
  change s*u+t*v ≤ -f (s • x + t • y)
  simp only [smul_eq_mul] at hh
  linarith [mul_le_mul_of_nonneg_left hu' hs,mul_le_mul_of_nonneg_left hv' ht]

theorem graph_base_mem (hn : 0 < n) (hc : IsCompact Ω) (hx : x ∈ Ω)
    (hb : ∀ x ∈ frontier Ω, f x = 0)
    (hg : Γ = ambient n '' graphSurface Ω f) :
    ambient n (x,0) ∈ convexHull ℝ Γ := by
  have hm (p : E n) (hp : p ∈ frontier Ω) : ambient n (p,0) ∈ Γ := by
    rw [hg]
    exact ⟨_,⟨p,hc.isClosed.frontier_subset hp,rfl⟩,by simp [graphPoint,hb p hp]⟩
  let a := e (n:=n) ⟨0,hn⟩
  have ha : a ≠ 0 := by simp [a,e]
  obtain ⟨r,hr,hp⟩ := ray_frontier hc hx ha
  obtain ⟨s,hs,hq⟩ := ray_frontier hc hx (neg_ne_zero.mpr ha)
  rcases hr.eq_or_lt with he|hr
  · subst r
    simp only [zero_smul,add_zero] at hp
    exact subset_convexHull ℝ Γ (hm _ hp)
  have ht := add_pos_of_pos_of_nonneg hr hs
  have hh := convex_convexHull ℝ Γ
    (subset_convexHull ℝ Γ (hm _ hp)) (subset_convexHull ℝ Γ (hm _ hq))
    (div_nonneg hs ht.le) (div_nonneg hr.le ht.le)
    (by rw [← add_div,add_comm s,div_self ht.ne'])
  rw [← map_smul,← map_smul,← map_add] at hh
  convert hh using 2
  congr 1
  · change x = (s / (r+s)) • (x+r • a) + (r/(r+s)) • (x+s • -a)
    apply smul_right_injective (E n) ht.ne'
    dsimp only
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne']
    module
  · simp

theorem graph_hull (hn : 0 < n) (hc : IsCompact Ω) (hf : ConvexOn ℝ Ω f)
    (hu : ∀ x ∈ Ω, f x ≤ 0) (hb : ∀ x ∈ frontier Ω, f x = 0)
    (hg : Γ = ambient n '' graphSurface Ω f) :
    convexHull ℝ Γ = ambient n '' underGraph Ω f := by
  have hm (x : E n) (hx : x ∈ Ω) : ambient n (x,-f x) ∈ Γ := by
    rw [hg]; exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
  apply Subset.antisymm
  · refine convexHull_min ?_ ((underGraph_convex hf).linear_image (ambient n).toLinearEquiv.toLinearMap)
    rw [hg]
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨hx,neg_nonneg.mpr (hu x hx),le_rfl⟩,rfl⟩
  · rintro _ ⟨⟨x,t⟩,⟨hx,ht,ht'⟩,rfl⟩
    change 0 ≤ t at ht
    change t ≤ -f x at ht'
    rcases (ht.trans ht').eq_or_lt with he|he
    · have h0 := le_antisymm (ht'.trans he.ge) ht
      subst t
      exact graph_base_mem hn hc hx hb hg
    have hh := convex_convexHull ℝ Γ
      (graph_base_mem hn hc hx hb hg) (subset_convexHull ℝ Γ (hm x hx))
      (sub_nonneg.mpr ((div_le_one he).mpr ht')) (div_nonneg ht he.le) (sub_add_cancel _ _)
    rw [← map_smul,← map_smul,← map_add] at hh
    have heq : (1 - t / -f x) • (x,(0:ℝ)) + (t / -f x) • (x,-f x) = (x,t) := by
      apply Prod.ext
      · simp only [Prod.fst_add,Prod.smul_fst,← add_smul,sub_add_cancel,one_smul]
      · simp [div_mul_cancel₀ _ he.ne']
    rwa [heq] at hh


end CapillaryLp

