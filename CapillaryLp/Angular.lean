import CapillaryLp.Twist
import CapillaryLp.ShiftRotations

/-! # Spatial regularity of Hessian entries with one angular direction -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {s : Set (E n)}
  {U : X → Solution n R α} {O : X → End n} {u : E n → ℝ}

variable {b c : E n}

theorem mixed_tangent (hR : 0 < R) (hs : s ⊆ disk n R)
    {V : X × ℝ → Solution n R α}
    (ht : OrbitFamily u (twist O b c) V) (hg : Gradients s m R α u) :
    AllMixed s m (fun t x => fderiv ℝ (lift (tangent V t)) x) := by
  let L : X →L[ℝ] X × ℝ := ContinuousLinearMap.inl ℝ _ _
  have he := ((hg ht).diff (0,1)).pre L
  refine he.congr ?_
  intro x hx
  have hh : (fun t => fderiv ℝ (lift (V t)) x) = fun t => evalFirst x (V t) :=
    funext fun _ => (evalFirst_eq hR (hs hx) _).symm
  have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  filter_upwards [hl.eventually (pd_eval ht.regular (0,1) evalFirst x)] with t he'
  unfold pd at he' ⊢
  rw [hh,he',evalFirst_eq hR (hs hx)]
  rfl

theorem angular_deriv {f g : E n → ℝ} (hR : 0 < R) (hf : C2 R f) (hg : C2 R g)
    {B : End n} (he : ∀ x ∈ disk n R, g x = fderiv ℝ f x (B x)) (hx : x ∈ disk n R)
    (a : E n) :
    D2 f x a (B x) = fderiv ℝ g x a - fderiv ℝ f x (B a) := by
  have hh := hf.diffD hx
  have hc : EqOn g (fun y => fderiv ℝ f y (B y)) (disk n R) := fun _ hy => he _ hy
  rw [disk_deriv_eq hR hx (hg.diff hx) (hh.clm_apply B.differentiableAt) hc,
    fderiv_clm_apply hh B.differentiableAt,B.hasFDerivAt.fderiv]
  simp [D2]

theorem mixed_angular (hR : 0 < R) (hs : s ⊆ disk n R)
    (ho : SmoothRotations R α u) (h : OrbitFamily u O U)
    (hg : Gradients s m R α u) (hb : ‖b‖ = 1) (c a : E n) :
    AllMixed s m (fun t x => D2 (lift (U t)) x a (skew b c x)) := by
  obtain ⟨V,hv⟩ := ho (h.toMotion.twist hb c)
  have he := mixed_tangent hR hs hv hg
  have hi := he.linear (ContinuousLinearMap.apply ℝ ℝ a)
  have hj := (hg h).linear (ContinuousLinearMap.apply ℝ ℝ (skew b c a))
  refine (hi.sub hj).congr ?_
  intro x hx
  filter_upwards [h.tangent_value hR hb hv] with t ht
  exact angular_deriv hR (lift_c2 hR _) (lift_c2 hR _) ht (hs hx) a

end CapillaryLp.DiskSpace

