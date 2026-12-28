import CapillaryLp.ClosedBelt
import CapillaryLp.SupportLimit

/-! # A support bound uniform in the opening angles of the belt -/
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

variable {c : ℝ}

omit [FiniteDimensional ℝ V] in
theorem belt_limit_support (hs : (K : Set V) ⊆ L)
    (hc : 0 < c) (hk : ∀ ξ : L, ‖ξ‖ = 1 → 2*c ≤ K.innerSupportFun ξ)
    (ha : 0 < a) (hb : b < π/2) (z : Lᗮ) (δ : ℝ) :
    closure (capBelt L z δ a b) ⊆ {v | 2*c * sin a ≤ K.innerSupportFun v} := by
  apply closure_minimal _ (isClosed_le continuous_const K.lipschitzWith_innerSupportFun.continuous)
  rintro _ ⟨ξ,hξ,η,_,β,hβ,rfl⟩
  have he := hk _ (mem_sphere_zero_iff_norm.mp hξ)
  obtain ⟨p,hp,he'⟩ := K.exists_mem_inner_eq_innerSupportFun ξ
  have ho : ⟪p,(η:V)⟫ = 0 := (L.mem_orthogonal _).mp η.2 _ (hs hp)
  have ht := sin_le_sin_of_le_of_le_pi_div_two (le_trans (by linarith [pi_pos]) ha.le)
    (hβ.2.trans hb).le hβ.1.le
  apply le_trans _ (ConvexBody.inner_le_innerSupportFun _ hp)
  rw [blend,inner_add_right,real_inner_smul_right,real_inner_smul_right,ho,mul_zero,
    add_zero,he',mul_comm (sin β)]
  exact mul_le_mul he ht (sin_pos_of_pos_of_lt_pi ha (by linarith [hβ.1,hβ.2,pi_pos])).le
    ((by positivity : 0 < 2*c).le.trans he)

omit [FiniteDimensional ℝ V] in
theorem support_near (hA : Tendsto A atTop (𝓝 K)) (hs : (K : Set V) ⊆ L)
    (hc : 0 < c) (hk : ∀ ξ : L, ‖ξ‖ = 1 → 2*c ≤ K.innerSupportFun ξ)
    (ha : 0 < a) (hab : a < b) (hb : b < π/2) (z : Lᗮ) (δ : ℝ) :
    ∃ i₀, ∀ i ≥ i₀, ∀ v ∈ closure (capBelt L z δ a b), c * sin a ≤ (A i).innerSupportFun v := by
  have hi := mul_pos hc (angles_sin (show a ∈ angles from ⟨ha,hab.trans hb⟩))
  obtain ⟨i₀,he⟩ := eventually_atTop.mp (hA.eventually (ball_mem_nhds K hi))
  refine ⟨i₀,fun i h v hv => ?_⟩
  have hu := mem_sphere_zero_iff_norm.mp (belt_unit _ _ _ _ _ hv)
  have hh := (abs_le.mp ((A i).abs_innerSupportFun_sub_le_dist K hu.le)).1
  have hl : 2*c*sin a ≤ K.innerSupportFun v := belt_limit_support hs hc hk ha hb z δ hv
  linarith only [hh,hl,he i h]

/-- Lemma 3.10 with an arbitrary unit north pole perpendicular to the limiting span. -/
theorem lemma_3_10 (hA : Tendsto A atTop (𝓝 K)) (ha' : ∀ i, symmetric (A i))
    (hl : L = Submodule.span ℝ (K : Set V)) (hz : ‖z‖ = 1) (ht : θ < π/2) :
    ∃ c > 0, ∀ a b, 0 < a → a < b → b < θ →
      ∃ δ ∈ angles, z ∈ roundCap z δ ∧ openSphere (roundCap z δ) ∧
        openSphere (capBelt L z δ a b) ∧ IsCompact (closure (capBelt L z δ a b)) ∧
        closure (capBelt L z δ a b) ⊆ roundCap (z:V) θ ∧
        Disjoint (closure (capBelt L z δ a b)) (sphere 0 1 ∩ (Lᗮ : Set V)) ∧
        ∃ i₀, ∀ i ≥ i₀, ∀ v ∈ closure (capBelt L z δ a b),
          c * sin a ≤ (A i).innerSupportFun v := by
  obtain ⟨c,hc,hk⟩ := positive_span (symmetric_limit hA ha') hl
  have hs : (K : Set V) ⊆ L := by rw [hl]; exact Submodule.subset_span
  refine ⟨c,hc,fun a b ha hab hbt => ?_⟩
  have hb := hbt.trans ht
  obtain ⟨δ,hδ,he⟩ := narrow_cap (ha.trans hab) hbt ht
  have hu := belt_unit L z δ a b
  refine ⟨δ,hδ,cap_mem hz hδ.1 (hδ.2.trans (by linarith [pi_pos])).le,cap_open _ _,
    capBelt_open L z δ (Ioo_subset_Ioo ha.le hb.le),
    (isCompact_sphere _ _).of_isClosed_subset isClosed_closure hu,?_,belt_away L z δ ha hb,
    support_near hA hs hc hk ha hab hb z δ⟩
  exact fun _ hx => ⟨hu hx,he.trans_le (belt_vertical z ha hb hδ hx)⟩

end CapillaryLp.Steiner
