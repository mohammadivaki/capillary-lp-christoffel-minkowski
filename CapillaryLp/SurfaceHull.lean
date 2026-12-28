import CapillaryLp.GraphTheorem

/-! # The enclosed body and the outer normal are determined by the hypersurface -/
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


variable {K' : Solid (n+1)} {ν' : E (n+1) → E (n+1)}

def chords (Γ : Set (E (n+1))) :=
  (fun p : E (n+1) × E (n+1) × ℝ => (1-p.2.2) • p.1 + p.2.2 • p.2.1) ''
    (Γ ×ˢ Γ ×ˢ Icc (0:ℝ) 1)

theorem chords_compact (h : IsCompact Γ) : IsCompact (chords Γ) :=
  (h.prod (h.prod isCompact_Icc)).image (by fun_prop)

theorem chords_hull : chords Γ ⊆ convexHull ℝ Γ := by
  rintro _ ⟨⟨a,b,t⟩,⟨ha,hb,ht⟩,rfl⟩
  exact convex_convexHull ℝ Γ (subset_convexHull ℝ Γ ha) (subset_convexHull ℝ Γ hb)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

namespace CapillarySurface

theorem interior_chord (h : CapillarySurface θ Γ K ν) (hn : 0 < n)
    (hq : q ∈ _root_.interior (K : Set (E (n+1)))) : q ∈ chords Γ := by
  let d := horizontal (e (n:=n) ⟨0,hn⟩)
  have hd : d ≠ 0 := by
    intro he
    have hh : (e (n:=n) ⟨0,hn⟩,(0:ℝ)) = 0 := (ambient n).injective (he.trans (map_zero _).symm)
    simp [e] at hh
  have ho : ⟪d,vertical n⟫ = 0 := vertical_component (_,0)
  have ha (v : E (n+1)) (hv : v ≠ 0) (hh : ⟪v,vertical n⟫ = 0) :
      ∃ s : ℝ, 0 < s ∧ q + s • v ∈ Γ := by
    obtain ⟨s,hs,hb⟩ := ray_frontier K.isCompact (interior_subset hq) hv
    refine ⟨s,hs.lt_of_ne (by rintro rfl; rw [zero_smul,add_zero] at hb; exact hb.2 hq),?_⟩
    rw [h.boundary] at hb
    refine hb.resolve_right fun he => (h.inside_above hq).ne' ?_
    have he' : ⟪q + s • v,vertical n⟫ = 0 := he.2
    simpa only [inner_add_left,real_inner_smul_left,hh,mul_zero,add_zero] using he'
  obtain ⟨r,hr,hp⟩ := ha d hd ho
  obtain ⟨s,hs,hp'⟩ := ha (-d) (neg_ne_zero.mpr hd) (by rw [inner_neg_left,ho,neg_zero])
  have ht := add_pos hr hs
  refine ⟨(q+r • d,q+s • -d,r/(r+s)),⟨hp,hp',div_nonneg hr.le ht.le,
    (div_le_one ht).mpr (by linarith)⟩,?_⟩
  change (1-r/(r+s)) • (q+r • d) + (r/(r+s)) • (q+s • -d) = q
  rw [show 1-r/(r+s) = s/(r+s) by field_simp; ring]
  apply smul_right_injective (E (n+1)) ht.ne'
  dsimp only
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne']
  module

theorem hull (h : CapillarySurface θ Γ K ν) (hn : 0 < n) :
    (K : Set (E (n+1))) = convexHull ℝ Γ := by
  have hs := h.extend_closed (chords_compact h.compact).isClosed (fun _ hx => h.interior_chord hn hx)
  exact Subset.antisymm (hs.trans chords_hull) (convexHull_min (fun _ hp => h.mem hp) K.convex)

theorem enclosed_unique (h : CapillarySurface θ Γ K ν) (h' : CapillarySurface θ Γ K' ν')
    (hn : 0 < n) (hθ : Wide.Angle θ) :
    K = K' ∧ EqOn ν ν' Γ ∧ EqOn (Wide.capSupport θ Γ ν) (Wide.capSupport θ Γ ν')
      (Wide.unitCap n θ) := by
  have he := ConvexBody.ext ((h.hull hn).trans (h'.hull hn).symm)
  subst K'
  refine ⟨rfl,fun x hx => ?_,fun q hq => ?_⟩
  · exact (Wide.contact h' hθ (h.outward _ hx) (h.unit _ hx) (fun _ => h.normal_height hx)).2.symm
  · exact (Wide.support_max h hθ hq).1.unique (Wide.support_max h' hθ hq).1

end CapillarySurface


end CapillaryLp

