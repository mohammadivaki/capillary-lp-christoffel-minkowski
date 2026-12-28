import CapillaryLp.Belt

/-! # Relative openness and separation of the belts -/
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


def roundCap (u : V) (δ : ℝ) := {v ∈ sphere (0:V) 1 | cos δ < ⟪v,u⟫}

def openSphere (S : Set V) := IsOpen ((Subtype.val : sphere (0:V) 1 → V) ⁻¹' S)

omit [FiniteDimensional ℝ V] in
theorem cap_open (u : V) (δ : ℝ) : openSphere (roundCap u δ) := by
  have he : (Subtype.val : sphere (0:V) 1 → V) ⁻¹' roundCap u δ =
      {v : sphere (0:V) 1 | cos δ < ⟪(v:V),u⟫} := by
    ext x
    exact and_iff_right x.2
  rw [openSphere,he]
  exact isOpen_lt continuous_const (continuous_subtypeVal.inner continuous_const)

omit [FiniteDimensional ℝ V] in
theorem cap_mem (hu : ‖u‖ = 1) (hδ : 0 < δ) (hδ' : δ ≤ π) : u ∈ roundCap u δ := by
  refine ⟨mem_sphere_zero_iff_norm.mpr hu,?_⟩
  rw [real_inner_self_eq_norm_sq,hu,one_pow]
  simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hδ' hδ

def capBelt (L : Submodule ℝ V) (z : Lᗮ) (δ a b : ℝ) :=
  belt L (sphere 0 1) (roundCap z δ) (Ioo a b)

theorem mem_capBelt (hi : Ioo a b ⊆ angles) (hx : ‖x‖ = 1) :
    x ∈ capBelt L z δ a b ↔ tilt L x ∈ Ioo a b ∧ cos δ < ⟪bearing Lᗮ x,z⟫ := by
  have hd : roundCap z δ ⊆ sphere 0 1 := fun _ h => h.1
  rw [capBelt,mem_belt (Subset.refl _) hd hi,and_iff_right hx]
  constructor
  · exact fun h => ⟨h.1,h.2.2.2⟩
  rintro ⟨hb,he⟩
  have h₁ := (angles_sin (hi hb)).trans_eq (tilt_sin L hx)
  have h₂ := (angles_cos (hi hb)).trans_eq (tilt_cos L hx)
  exact ⟨hb,mem_sphere_zero_iff_norm.mpr (norm_unit (norm_pos_iff.mp h₁)),
    mem_sphere_zero_iff_norm.mpr (norm_unit (norm_pos_iff.mp h₂)),he⟩

theorem capBelt_open (L : Submodule ℝ V) (z : Lᗮ) (δ : ℝ) (hi : Ioo a b ⊆ angles) :
    openSphere (capBelt L z δ a b) := by
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  have hn := mem_sphere_zero_iff_norm.mp v.2
  obtain ⟨hh,hz⟩ := (mem_capBelt hi hn).mp hv
  have he : 0 < ‖Lᗮ.orthogonalProjectionOnto v‖ := by rw [← tilt_cos L hn]; exact angles_cos (hi hh)
  have hc : ContinuousAt (bearing Lᗮ) (v:V) :=
    (unit_cont (norm_pos_iff.mp he)).comp Lᗮ.orthogonalProjectionOnto.continuous.continuousAt
  have hu := (tilt_cont L).continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hh)
  have hw := (hc.inner continuousAt_const).tendsto.eventually (lt_mem_nhds hz)
  filter_upwards [(continuous_subtypeVal.tendsto v).eventually (hu.and hw)] with y hy
  exact (mem_capBelt hi (mem_sphere_zero_iff_norm.mp y.2)).mpr hy

end CapillaryLp.Steiner
