import CapillaryLp.EuclideanParallel

/-! # The cut ball and the Minkowski sum for all contact angles -/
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

namespace Wide

variable {a b z w₀ : E (n+1)} {c : ℝ} {D : Set (E (n+1))}

theorem half_closed (n : ℕ) : IsClosed (upperHalf n) :=
  isClosed_le continuous_const (continuous_id.inner continuous_const)

theorem half_convex (n : ℕ) : Convex ℝ (upperHalf n) := by
  intro p hp q hq a b ha hb _
  change 0 ≤ ⟪a • p + b • q,vertical n⟫
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

theorem zero_mem_cut (n : ℕ) (θ : ℝ) :
    (0 : E (n+1)) ∈ closedBall (-(Real.cos θ • vertical n)) 1 ∩ upperHalf n := by
  refine ⟨?_,by change 0 ≤ ⟪(0:E (n+1)),vertical n⟫; simp⟩
  rw [mem_closedBall,dist_zero_left,norm_neg,norm_smul,vertical_unit,mul_one,Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

def cutBall (n : ℕ) (θ : ℝ) : Solid (n+1) :=
  ⟨closedBall (-(Real.cos θ • vertical n)) 1 ∩ upperHalf n,
    (convex_closedBall _ _).inter (half_convex n),
    (isCompact_closedBall _ _).inter_right (half_closed n),⟨0,zero_mem_cut n θ⟩⟩

theorem mem_cutBall : q ∈ cutBall n θ ↔ q ∈ upperHalf n ∧ ‖q + Real.cos θ • vertical n‖ ≤ 1 := by
  change q ∈ closedBall _ _ ∩ upperHalf n ↔ _
  rw [mem_inter_iff,mem_closedBall,dist_eq_norm,sub_neg_eq_add,and_comm]

theorem cutBall_acute (hn : 0 < n) (hθ : Acute θ) : cutBall n θ = modelSolid n θ := by
  apply ConvexBody.ext
  rw [modelSolid,model_solid hθ hn]
  ext q
  exact mem_cutBall

def enlarged (K : Solid (n+1)) (θ t : ℝ) := K + t • cutBall n θ

theorem mem_enlarged :
    q ∈ enlarged K θ t ↔ ∃ z ∈ K, ∃ d ∈ cutBall n θ, q = z + t • d := by
  change q ∈ (enlarged K θ t : Set (E (n+1))) ↔ _
  rw [enlarged,ConvexBody.coe_add,ConvexBody.coe_smul]
  constructor
  · rintro ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨_,ha,_,hb,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨_,ha,_,⟨_,hb,rfl⟩,rfl⟩

theorem enlarged_subset (K : Solid (n+1)) (θ t : ℝ) :
    (K : Set (E (n+1))) ⊆ enlarged K θ t :=
  fun q hq => mem_enlarged.mpr ⟨_,hq,0,zero_mem_cut _ _,by simp⟩

theorem enlarged_upper (h : CapillarySurface θ Γ K ν) (ht : 0 ≤ t) :
    (enlarged K θ t : Set (E (n+1))) ⊆ upperHalf n := by
  intro q hq
  obtain ⟨z,hz,d,hd,rfl⟩ := mem_enlarged.mp hq
  change 0 ≤ ⟪z+t • d,vertical n⟫
  rw [inner_add_left,real_inner_smul_left]
  exact add_nonneg (h.upper hz) (mul_nonneg ht (mem_cutBall.mp hd).1)

theorem enlarged_shift (K : Solid (n+1)) (θ t : ℝ) :
    (enlarged K θ t : Set (E (n+1))) ⊆ shiftedParallel K θ t := by
  intro q hq
  obtain ⟨z,hz,d,hd,rfl⟩ := mem_enlarged.mp hq
  refine ⟨_,⟨z,hz,rfl⟩,_,⟨d + Real.cos θ • vertical n,?_,rfl⟩,by module⟩
  rw [mem_closedBall,dist_zero_right]
  exact (mem_cutBall.mp hd).2


end Wide

end CapillaryLp

