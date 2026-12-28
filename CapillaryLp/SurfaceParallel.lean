import CapillaryLp.EuclideanParallel

/-! # Theorem 2.4 for locally parametrized capillary hypersurfaces -/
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

def translatedNormal (θ : ℝ) (ν : E (n+1) → E (n+1)) (q : E (n+1)) :=
  ν q - Real.cos θ • vertical n

def capillaryOffset (θ : ℝ) (ν : E (n+1) → E (n+1)) (t : ℝ) (q : E (n+1)) :=
  q + t • translatedNormal θ ν q

def modelSolid (n : ℕ) (θ : ℝ) := solid (Real.tan θ) (model (n:=n) (Real.tan θ))

theorem model_sheet (n : ℕ) (R : ℝ) :
    sheet R (model (n:=n) R) = translatedCap n R := by
  refine image_congr (fun x _ => ?_)
  rw [position,point_model,map_sub]
  rfl

theorem standardCap (hθ : Acute θ) (hn : 0 < n) :
    CapillarySurface θ (translatedCap n (Real.tan θ)) (modelSolid n θ)
      (outerNormal (Real.tan θ) (model (Real.tan θ))) := by
  rw [← model_sheet]
  exact (model_cap n _).capillary (fun _ _ => (model_smooth _).contDiffAt) hn hθ

theorem capillaryOffset_sheet (hθ : Acute θ) (hu : Cap (Real.tan θ) u)
    (he : ∀ x ∈ disk n (Real.tan θ), ν (position u x) = direction x) (t : ℝ) :
    capillaryOffset θ ν t '' sheet (Real.tan θ) u =
      sheet (Real.tan θ) (u + t • model (Real.tan θ)) := by
  rw [sheet,image_image]
  refine image_congr (fun x hx => ?_)
  rw [capillaryOffset,translatedNormal,he x hx,position,position,parallel_point hu hx,map_add,
    map_smul,map_sub,pole_angle n hθ]
  rfl

theorem theorem_2_4_surface (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    (ht : 0 < t) :
    ∃ L : Solid (n+1), ∃ N : E (n+1) → E (n+1),
      CapillarySurface θ (capillaryOffset θ ν t '' Γ) L N ∧
      (L : Set (E (n+1))) = shiftedParallel K θ t ∩ upperHalf n ∧
      L = K + t • modelSolid n θ ∧ ∀ q ∈ Γ, N (capillaryOffset θ ν t q) = ν q := by
  obtain ⟨u,hu,hs,rfl,rfl,he⟩ := h.parametrization hθ hn
  have hc := (model_cap n (Real.tan θ)).smul ht
  have hv := hu.add hc
  have hd : Smooth (Real.tan θ) (u + t • model (Real.tan θ)) :=
    fun x hx => (hs _ hx).add (contDiffAt_const.smul (model_smooth _).contDiffAt)
  rw [capillaryOffset_sheet hθ hu he]
  refine ⟨_,_,hv.capillary hd hn hθ,shifted_cut hθ hn hu ht,?_,?_⟩
  · rw [solid_add hn hθ.tan_pos hu hc,solid_smul hn hθ.tan_pos (model_cap n _) ht]
    rfl
  · rintro _ ⟨x,hx,rfl⟩
    have hh : capillaryOffset θ ν t (position u x) = position (u + t • model (Real.tan θ)) x := by
      rw [capillaryOffset,translatedNormal,he x hx,position,position,parallel_point hu hx,map_add,
        map_smul,map_sub,pole_angle n hθ]
      rfl
    rw [hh,outerNormal,normalIndex_position hv hx,he _ hx]


end CapillaryLp

