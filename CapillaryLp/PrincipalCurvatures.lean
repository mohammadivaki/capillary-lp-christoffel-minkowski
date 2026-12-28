import CapillaryLp.ShapeOperator
import CapillaryLp.SurfaceParallel
import CapillaryLp.FullRank

/-! # Principal curvatures counted with multiplicity -/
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

variable {j : ℕ} {L : Module.End ℝ (E n)}

/-- The principal curvatures are the roots of the characteristic polynomial
of the differential of the unit normal on the tangent space. -/
def principalCurvatures (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) (q : E (n+1)) :
    Multiset ℝ :=
  Classical.epsilon fun κ => ∃ C : SurfaceChart Γ ν q, ∃ L, C.IsShape L ∧ L.charpoly.roots = κ

theorem principal_position (hu : Cap R u) (hR : 0 < R) (hx : x ∈ disk n R)
    (hc : Nonempty (SurfaceChart Γ ν (position u x))) (hm : MapsTo (position u) (disk n R) Γ)
    (he : ∀ y ∈ disk n R, ν (position u y) = direction y) :
    principalCurvatures Γ ν (position u x) =
      Finset.univ.val.map (raised_symm (Hess u x) (Hess_w_pos x).isHermitian).eigenvalues := by
  have hh : ∃ κ, ∃ C : SurfaceChart Γ ν (position u x), ∃ L, C.IsShape L ∧ L.charpoly.roots = κ := by
    obtain ⟨C⟩ := hc
    obtain ⟨B,hB⟩ := C.shape_exists hR hu hx hm he
    exact ⟨_,C,_,hB,rfl⟩
  obtain ⟨C,L,hL,hκ⟩ := Classical.epsilon_spec hh
  rw [principalCurvatures,← hκ,SurfaceChart.shape_charpoly hL hR hu hx hm he,
    (raised_symm (Hess u x) (Hess_w_pos x).isHermitian).roots_charpoly_eq_eigenvalues]
  rfl

theorem principal_esymm (hu : Cap R u) (hR : 0 < R) (hx : x ∈ disk n R)
    (hc : Nonempty (SurfaceChart Γ ν (position u x))) (hm : MapsTo (position u) (disk n R) Γ)
    (he : ∀ y ∈ disk n R, ν (position u y) = direction y) (hj : j ≤ n) :
    (principalCurvatures Γ ν (position u x)).esymm j = curvature j u x := by
  rw [principal_position hu hR hx hc hm he]
  exact curvature_eigen hu hx hj

theorem CapillarySurface.principal_shape (h : CapillarySurface θ Γ K ν)
    (hθ : Acute θ) (hn : 0 < n) (hq : q ∈ Γ) (C : SurfaceChart Γ ν q) :
    ∃! L, C.IsShape L ∧ principalCurvatures Γ ν q = L.charpoly.roots := by
  obtain ⟨u,hu,_,rfl,_,he⟩ := h.parametrization hθ hn
  obtain ⟨x,hx,rfl⟩ := hq
  have hm : MapsTo (position u) (disk n (Real.tan θ)) (sheet (Real.tan θ) u) :=
    fun _ hy => mem_image_of_mem _ hy
  obtain ⟨B,hB⟩ := C.shape_exists hθ.tan_pos hu hx hm he
  refine ⟨_,⟨hB,?_⟩,fun L hL => hL.1.unique hB⟩
  rw [principal_position hu hθ.tan_pos hx ⟨C⟩ hm he,
    SurfaceChart.shape_charpoly hB hθ.tan_pos hu hx hm he,
    (raised_symm (Hess u x) (Hess_w_pos x).isHermitian).roots_charpoly_eq_eigenvalues]
  rfl

theorem CapillarySurface.principal_positive (h : CapillarySurface θ Γ K ν)
    (hθ : Acute θ) (hn : 0 < n) (hq : q ∈ Γ) :
    (principalCurvatures Γ ν q).card = n ∧ ∀ t ∈ principalCurvatures Γ ν q, 0 < t := by
  obtain ⟨u,hu,_,rfl,_,he⟩ := h.parametrization hθ hn
  obtain ⟨x,hx,rfl⟩ := hq
  have hm : MapsTo (position u) (disk n (Real.tan θ)) (sheet (Real.tan θ) u) :=
    fun _ hy => mem_image_of_mem _ hy
  rw [principal_position hu hθ.tan_pos hx (h.charts _ (hm hx)) hm he]
  refine ⟨by simp,fun t ht => ?_⟩
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ht
  exact (raised_pos (Hess_w_pos x) (hu.Hess_posDef hx)).eigenvalues_pos i


end CapillaryLp

