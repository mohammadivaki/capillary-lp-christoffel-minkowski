import CapillaryLp.ModelRegion

/-! # The cap as a strictly convex capillary hypersurface -/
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

namespace Wide

variable {a b z w₀ : E (n+1)} {c : ℝ} {D : Set (E (n+1))}

open Steiner

variable {Z : E n → E (n+1)}

variable {j : ℕ} {u₀ : Space n}


theorem stereo_orthogonal (x v : E n) : ⟪fderiv ℝ stereo x v,stereo x⟫ = 0 := by
  have hd := ((stereo_smooth n).differentiable (by simp) x).hasFDerivAt
  have he := hd.inner ℝ hd
  rw [show (fun y : E n => ⟪stereo y,stereo y⟫) = fun _ => 1 by
    funext y; rw [real_inner_self_eq_norm_sq,stereo_unit,one_pow]] at he
  have hh := DFunLike.congr_fun (he.unique (hasFDerivAt_const (1:ℝ) x)) v
  simp [fderivInnerCLM,real_inner_comm (stereo x)] at hh
  rwa [real_inner_comm]

theorem chart_model_point (hθ : Angle θ) (hq : q ∈ unitCap n θ) :
    Nonempty (SurfaceChart (unitCap n θ) (translate θ) q) := by
  have hr {d : E (n+1)} (hd : d ∈ unitCap n θ) :
      stereo (project (translate θ d)) = translate θ d :=
    stereo_project (translate_iff.mpr hd).1 (hθ.lower.trans_le (translate_iff.mpr hd).2)
  have he : fderiv ℝ (modelPoint θ) (project (translate θ q)) =
      fderiv ℝ stereo (project (translate θ q)) :=
    (((stereo_smooth n).differentiable (by simp) _).hasFDerivAt.sub_const _).fderiv
  refine ⟨{
    center := project (translate θ q)
    X := modelPoint θ
    Y := project ∘ translate θ
    N := stereo
    base := by rw [modelPoint,hr hq,translate,add_sub_cancel_right]
    coord := rfl
    normal := hr hq
    smoothX := (model_smooth n θ).contDiffAt
    smoothY := ?_
    smoothN := (stereo_smooth n).contDiffAt
    left := Eventually.of_forall fun z => by rw [Function.comp_apply,translate_model,project_stereo]
    right := ?_
    cut := ?_
    tangent := ?_
    tangentN := ?_
    second := ?_
  }⟩
  · have hh := project_smooth (project (translate θ q))
    rw [hr hq] at hh
    exact hh.comp q (contDiffAt_id.add contDiffAt_const)
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact ⟨by rw [Function.comp_apply,modelPoint,hr hp,translate,add_sub_cancel_right],hr hp⟩
  · exact Eventually.of_forall fun z hz => ⟨mem_unitCap.mpr ⟨hz,by rw [translate_model,stereo_unit]⟩,
      (translate_model θ z).symm⟩
  · intro v
    rw [he]
    simpa only [hr hq] using stereo_orthogonal (project (translate θ q)) v
  · intro v
    simpa only [hr hq] using stereo_orthogonal (project (translate θ q)) v
  · intro v hv
    rw [he,real_inner_self_pos]
    exact (map_ne_zero_iff _ (stereo_rank _)).mpr hv

theorem model_outward (hq : q ∈ unitCap n θ) :
    translate θ q ∈ supportingNormals (cutBall n θ) q := by
  obtain ⟨hu,hh⟩ := mem_unitCap.mp hq
  refine ⟨mem_cutBall.mpr ⟨hu,hh.le⟩,fun p hp => ?_⟩
  have ha := real_inner_le_norm (translate θ p) (translate θ q)
  rw [hh,mul_one] at ha
  have hb : ⟪translate θ p,translate θ q⟫ ≤ ⟪translate θ q,translate θ q⟫ := by
    rw [real_inner_self_eq_norm_sq,hh,one_pow]
    exact ha.trans (mem_cutBall.mp hp).2
  simp only [translate,inner_add_left,add_le_add_iff_right] at hb
  exact hb

theorem cut_interior (hp : 0 < ⟪q,vertical n⟫) (hs : ‖translate θ q‖ < 1) :
    q ∈ interior (cutBall n θ : Set (E (n+1))) := by
  have ho : IsOpen ({d : E (n+1) | 0 < ⟪d,vertical n⟫} ∩ {d | ‖translate θ d‖ < 1}) :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
      (isOpen_lt (continuous_id.add continuous_const).norm continuous_const)
  refine interior_maximal ?_ ho ⟨hp,hs⟩
  intro d hd
  rcases hd with ⟨hd,hs⟩
  change 0 < ⟪d,vertical n⟫ at hd
  change ‖translate θ d‖ < 1 at hs
  exact mem_cutBall.mpr ⟨hd.le,hs.le⟩

theorem cut_boundary (n : ℕ) (θ : ℝ) :
    frontier (cutBall n θ : Set (E (n+1))) =
      unitCap n θ ∪ ((cutBall n θ : Set (E (n+1))) ∩ ground n) := by
  ext q
  constructor
  · intro h
    have hm := (cutBall n θ).isClosed.frontier_subset h
    obtain ⟨hu,hh⟩ := mem_cutBall.mp hm
    rcases (show 0 ≤ ⟪q,vertical n⟫ from hu).eq_or_lt with he|he
    · exact Or.inr ⟨hm,he.symm⟩
    exact Or.inl (mem_unitCap.mpr ⟨hu,hh.eq_or_lt.resolve_right fun hl =>
      h.2 (cut_interior he hl)⟩)
  · rintro (hq|⟨hq,hg⟩)
    · exact supporting_frontier (mem_unitCap.mp hq).2 (model_outward hq)
    · refine supporting_frontier (d:=-vertical n) (by rw [norm_neg,vertical_unit]) ⟨hq,?_⟩
      intro p hp
      rw [inner_neg_right,inner_neg_right,neg_le_neg_iff,show ⟪q,vertical n⟫ = 0 from hg]
      exact (mem_cutBall.mp hp).1

theorem unit_surface (hn : 0 < n) (hθ : Angle θ) :
    CapillarySurface θ (unitCap n θ) (cutBall n θ) (translate θ) where
  compact := (model_bijective n hθ).image_eq ▸
    (disk_compact n _).image (model_smooth n θ).continuous
  connected := by
    rw [← (model_bijective n hθ).image_eq]
    exact ((disk_convex n _).isConnected ⟨0,zero_mem_disk n (radius_pos hθ).le⟩).image _
      (model_smooth n θ).continuous.continuousOn
  contact := model_contact hn hθ
  interior := by
    refine ⟨_,cut_interior (q:=((1-Real.cos θ)/2) • vertical n) ?_ ?_⟩
    · rw [real_inner_smul_left,real_inner_self_eq_norm_sq,vertical_unit,one_pow,mul_one]
      linarith [hθ.upper]
    · rw [translate,← add_smul,norm_smul,vertical_unit,mul_one,Real.norm_eq_abs,abs_lt]
      constructor <;> linarith [hθ.lower,hθ.upper]
  upper := fun _ h => (mem_cutBall.mp h).1
  boundary := cut_boundary _ _
  unit := fun _ h => (mem_unitCap.mp h).2
  outward := fun _ h => model_outward h
  angle := fun p h => by rw [translated_height,show ⟪p,vertical n⟫ = 0 from h.2,zero_add]
  charts := fun _ h => chart_model_point hθ h


end Wide

end CapillaryLp

