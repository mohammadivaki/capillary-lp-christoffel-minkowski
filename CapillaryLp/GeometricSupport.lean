import CapillaryLp.GraphDuality

/-! # The capillary support as a maximum of the scalar product -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

def horizontalReflection (q : E (n+1)) := ambient n (reflection ((ambient n).symm q))
def EvenSurface (Γ : Set (E (n+1))) := MapsTo horizontalReflection Γ Γ

def Supports (R : ℝ) (Γ : Set (E (n+1))) (s : E n → ℝ) :=
  ∀ x ∈ disk n R, IsGreatest ((fun q => ⟪q,direction x⟫) '' Γ) (s x)

theorem reflection_ambient (z : Space n) :
    horizontalReflection (ambient n z) = ambient n (reflection z) := by
  simp [horizontalReflection]

theorem reflection_inner (q : E (n+1)) (x : E n) :
    ⟪horizontalReflection q,direction x⟫ = ⟪q,direction (-x)⟫ := by
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  rw [reflection_ambient,inner_direction,inner_direction]
  simp [reflection,plane,inner_neg_right,inner_neg_left]

theorem sheet_image (R : ℝ) (u : E n → ℝ) : sheet R u = ambient n '' surface R u := by
  rw [surface,image_image]
  rfl

theorem Cap.supports (h : Cap R u) : Supports R (sheet R u) (CapillaryLp.support u) := by
  intro x hx
  refine ⟨⟨position u x,⟨x,hx,rfl⟩,?_⟩,?_⟩
  · simp only [position,inner_direction,plane_point_self,CapillaryLp.support]
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    simp only [position,inner_direction,CapillaryLp.support]
    exact div_le_div_of_nonneg_right (h.le hy hx) (w_pos x).le

theorem Supports.unique (h : Supports R Γ s) (h' : Supports R Γ f) : EqOn s f (disk n R) :=
  fun _ hx => (h _ hx).unique (h' _ hx)

theorem Supports.even (h : Supports R Γ s) (he : EvenSurface Γ) : EvenOn R s := by
  have hh (x : E n) (hx : x ∈ disk n R) : s (-x) ≤ s x := by
    obtain ⟨q,hq,hq'⟩ := (h (-x) (by simpa using hx)).1
    exact (h _ hx).2 ⟨_,he hq,(reflection_inner q x).trans hq'⟩
  intro x hx
  exact le_antisymm (hh _ hx) (by simpa using hh (-x) (by simpa using hx))

theorem Cap.even_iff (h : Cap R u) (hR : 0 < R) : EvenSurface (sheet R u) ↔ EvenOn R u := by
  constructor
  · intro he x hx
    have hh := h.supports.even he x hx
    rw [CapillaryLp.support,CapillaryLp.support,w_neg,div_left_inj₀ (w_pos x).ne'] at hh
    exact hh
  · rintro he _ ⟨x,hx,rfl⟩
    refine ⟨-x,by simpa using hx,?_⟩
    rw [position,position,even_point hR h.reg he hx,reflection_ambient]
    rfl

structure SphericalEquation (θ : ℝ) (k : ℕ) (p : ℝ) (φ s : E n → ℝ) : Prop where
  regular : C2 (Real.tan θ) s
  equation : ∀ (x : E n) (hx : x ∈ disk n (Real.tan θ)),
    Matrix.eigenEsymm (raised (gMat x) (tauMat s x))
      (raised_symm _ (tauMat_symm (regular x hx))) k = s x ^ (p-1) * φ x
  robin : ∀ x, ‖x‖ = Real.tan θ → fderiv ℝ s x (mu (Real.tan θ) x) = Real.cot θ * s x

theorem tauMat_eqOn (hR : 0 < R) (hf : C2 R f) (hg : C2 R g) (he : EqOn f g (disk n R)) :
    EqOn (tauMat f) (tauMat g) (disk n R) := by
  have hf' : C2 R (lift f) := fun x hx => (w_cd2 x).mul (hf _ hx)
  have hg' : C2 R (lift g) := fun x hx => (w_cd2 x).mul (hg _ hx)
  have he' : EqOn (lift f) (lift g) (disk n R) := fun x hx => congrArg (w x * ·) (he hx)
  intro x hx
  rw [tauMat_eq (hf _ hx),tauMat_eq (hg _ hx),disk_Hess_eq hR hf' hg' he' hx]

theorem SphericalEquation.congr (h : SphericalEquation θ k p φ s) (hθ : Acute θ)
    (hf : C2 (Real.tan θ) f) (he : EqOn s f (disk n (Real.tan θ))) :
    SphericalEquation θ k p φ f where
  regular := hf
  equation x hx := by
    have ht := tauMat_eqOn hθ.tan_pos h.regular hf he hx
    have hh := h.equation x hx
    rw [he hx] at hh
    simpa only [ht] using hh
  robin x hx := by
    have hm := mem_disk.mpr hx.le
    rw [← disk_deriv_eq hθ.tan_pos hm (h.regular.diff hm) (hf.diff hm) he,← he hm]
    exact h.robin x hx

end CapillaryLp

