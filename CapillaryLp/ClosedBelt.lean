import CapillaryLp.OpenBelt

/-! # The closure of a belt near the north pole -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {L : Submodule ℝ V} {H : ConvexBody L} {ξ : L} {η : Lᗮ} {β : ℝ} {e m : ℕ}

open Real

variable {a b θ : ℝ} {U : Set L} {D : Set Lᗮ} {I : Set ℝ}

variable {z : Lᗮ} {δ : ℝ} {A : ℕ → ConvexBody V}


omit [FiniteDimensional ℝ V] in
theorem belt_unit (L : Submodule ℝ V) (z : Lᗮ) (δ a b : ℝ) :
    closure (capBelt L z δ a b) ⊆ sphere 0 1 := by
  apply closure_minimal _ isClosed_sphere
  rintro _ ⟨ξ,hξ,η,hη,β,_,rfl⟩
  exact mem_sphere_zero_iff_norm.mpr (blend_norm (mem_sphere_zero_iff_norm.mp hξ)
    (mem_sphere_zero_iff_norm.mp hη.1) β)

theorem belt_tilt (h : x ∈ closure (capBelt L z δ a b)) (hi : Ioo a b ⊆ angles) :
    tilt L x ∈ Icc a b := by
  have he : capBelt L z δ a b ⊆ tilt L ⁻¹' Icc a b := by
    intro y hy
    have hn := mem_sphere_zero_iff_norm.mp (belt_unit _ _ _ _ _ (subset_closure hy))
    exact Ioo_subset_Icc_self ((mem_capBelt hi hn).mp hy).1
  exact closure_minimal he (isClosed_Icc.preimage (tilt_cont L)) h

theorem belt_away (L : Submodule ℝ V) (z : Lᗮ) (δ : ℝ) (ha : 0 < a) (hb : b < π/2) :
    Disjoint (closure (capBelt L z δ a b)) (sphere 0 1 ∩ (Lᗮ : Set V)) := by
  apply disjoint_left.mpr
  intro x hx hx'
  have he := (belt_tilt hx (Ioo_subset_Ioo ha.le hb.le)).1
  rw [tilt,Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hx'.2,norm_zero,arcsin_zero] at he
  exact ha.not_ge he

omit [FiniteDimensional ℝ V] in
theorem belt_vertical (z : Lᗮ) (ha : 0 < a) (hb : b < π/2) (hδ : δ ∈ angles) :
    closure (capBelt L z δ a b) ⊆ {v | cos b * cos δ ≤ ⟪v,(z:V)⟫} := by
  apply closure_minimal _ (isClosed_le continuous_const (continuous_id.inner continuous_const))
  rintro _ ⟨ξ,_,η,hη,β,hβ,rfl⟩
  have hβ' := ha.trans hβ.1
  have he : ⟪(ξ:V),(z:V)⟫ = 0 := (L.mem_orthogonal _).mp z.2 _ ξ.2
  have hc : cos b ≤ cos β :=
    cos_le_cos_of_nonneg_of_le_pi hβ'.le (by linarith [pi_pos]) hβ.2.le
  change cos b * cos δ ≤ ⟪blend ξ η β,(z:V)⟫
  rw [blend,inner_add_left,real_inner_smul_left,real_inner_smul_left,he,mul_zero,zero_add]
  exact mul_le_mul hc hη.2.le (angles_cos hδ).le (angles_cos ⟨hβ',hβ.2.trans hb⟩).le

theorem narrow_cap (hab : 0 < b) (hbt : b < θ) (ht : θ < π/2) :
    ∃ δ ∈ angles, cos θ < cos b * cos δ := by
  have hc := cos_lt_cos_of_nonneg_of_le_pi hab.le (by linarith [pi_pos]) hbt
  have he : Continuous (fun t => cos b * cos t) := continuous_const.mul continuous_cos
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), cos θ < cos b * cos t :=
    (he.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by simpa using hc)))
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ angles := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pi_div_two_pos))
  exact (hi.and hh).exists

end CapillaryLp.Steiner
