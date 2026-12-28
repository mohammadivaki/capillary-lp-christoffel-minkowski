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

omit [FiniteDimensional ℝ V] in
theorem component_support_bounds (hA : Tendsto A atTop (𝓝 K)) (hs : (K : Set V) ⊆ L)
    (hc : 0 < c) (hk : ∀ ξ : L, ‖ξ‖ = 1 → 4*c ≤ K.innerSupportFun ξ)
    (ha : a ∈ angles) :
    ∃ i₀, ∀ i ≥ i₀, (∀ ξ : L, ‖ξ‖ = 1 → 2*c ≤ (A i).innerSupportFun ξ) ∧
      ∀ η : Lᗮ, ‖η‖ = 1 → (A i).innerSupportFun η ≤ c * tan a := by
  have ht : 0 < tan a := tan_pos_of_pos_of_lt_pi_div_two ha.1 ha.2
  obtain ⟨i₀,he⟩ := eventually_atTop.mp
    (hA.eventually (ball_mem_nhds K (lt_min (by positivity : 0 < 2*c) (mul_pos hc ht))))
  refine ⟨i₀,fun i hi => ?_⟩
  have hd := lt_min_iff.mp (he i hi)
  constructor
  · intro ξ hξ
    have hh := (abs_le.mp ((A i).abs_innerSupportFun_sub_le_dist K
      (show ‖(ξ:V)‖ ≤ 1 from hξ.le))).1
    linarith only [hk ξ hξ,hh,hd.1]
  · intro η hη
    obtain ⟨p,hp,he'⟩ := K.exists_mem_inner_eq_innerSupportFun η
    have hz : K.innerSupportFun η = 0 := he'.symm.trans ((L.mem_orthogonal _).mp η.2 _ (hs hp))
    have hh := (abs_le.mp ((A i).abs_innerSupportFun_sub_le_dist K
      (show ‖(η:V)‖ ≤ 1 from hη.le))).2
    rw [hz,sub_zero] at hh
    exact hh.trans hd.2.le

omit [FiniteDimensional ℝ V] in
theorem support_near_by_symmetry (hA : Tendsto A atTop (𝓝 K)) (ha' : ∀ i, symmetric (A i))
    (hs : (K : Set V) ⊆ L) (hc : 0 < c)
    (hk : ∀ ξ : L, ‖ξ‖ = 1 → 4*c ≤ K.innerSupportFun ξ)
    (ha : 0 < a) (hab : a < b) (hb : b < π/2) (z : Lᗮ) (δ : ℝ) :
    ∃ i₀, ∀ i ≥ i₀, ∀ v ∈ closure (capBelt L z δ a b), c * sin a ≤ (A i).innerSupportFun v := by
  have ha₀ : a ∈ angles := ⟨ha,hab.trans hb⟩
  obtain ⟨i₀,he⟩ := component_support_bounds hA hs hc hk ha₀
  refine ⟨i₀,fun i hi => ?_⟩
  obtain ⟨h₁,h₂⟩ := he i hi
  change closure (capBelt L z δ a b) ⊆ {v | c * sin a ≤ (A i).innerSupportFun v}
  apply closure_minimal _ (isClosed_le continuous_const (A i).lipschitzWith_innerSupportFun.continuous)
  rintro _ ⟨ξ,hξ,η,hη,β,hβ,rfl⟩
  obtain ⟨p,hp,he'⟩ := (A i).exists_mem_inner_eq_innerSupportFun ξ
  have hu := (ConvexBody.inner_le_innerSupportFun (η:V) (ha' i _ hp)).trans
    (h₂ _ (mem_sphere_zero_iff_norm.mp hη.1))
  rw [inner_neg_left] at hu
  have hs' := sin_le_sin_of_le_of_le_pi_div_two (le_trans (by linarith [pi_pos]) ha.le)
    (hβ.2.trans hb).le hβ.1.le
  have ht := cos_le_cos_of_nonneg_of_le_pi ha.le (by linarith [hβ.2,pi_pos]) hβ.1.le
  have hβ₀ : β ∈ angles := ⟨ha.trans hβ.1,hβ.2.trans hb⟩
  have hl := mul_le_mul hs' (h₁ ξ (mem_sphere_zero_iff_norm.mp hξ))
    (by positivity) (angles_sin hβ₀).le
  have hv := (mul_le_mul_of_nonneg_left hu (angles_cos hβ₀).le).trans
    (mul_le_mul_of_nonneg_right ht (mul_pos hc
      (tan_pos_of_pos_of_lt_pi_div_two ha ha₀.2)).le)
  have heq : cos a * (c * tan a) = c * sin a := by
    rw [tan_eq_sin_div_cos]
    field_simp [(angles_cos ha₀).ne']
  apply le_trans _ (ConvexBody.inner_le_innerSupportFun _ hp)
  rw [blend,inner_add_right,real_inner_smul_right,real_inner_smul_right,he']
  linarith only [hl,hv,heq]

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
  obtain ⟨d,hd,h₀⟩ := positive_span (symmetric_limit hA ha') hl
  let c := d/2
  have hc : 0 < c := half_pos hd
  have hk (ξ : L) (hξ : ‖ξ‖ = 1) : 4*c ≤ K.innerSupportFun ξ := by
    unfold c
    linarith only [h₀ ξ hξ]
  have hs : (K : Set V) ⊆ L := by rw [hl]; exact Submodule.subset_span
  refine ⟨c,hc,fun a b ha hab hbt => ?_⟩
  have hb := hbt.trans ht
  obtain ⟨δ,hδ,he⟩ := narrow_cap (ha.trans hab) hbt ht
  have hu := belt_unit L z δ a b
  refine ⟨δ,hδ,cap_mem hz hδ.1 (hδ.2.trans (by linarith [pi_pos])).le,cap_open _ _,
    capBelt_open L z δ (Ioo_subset_Ioo ha.le hb.le),
    (isCompact_sphere _ _).of_isClosed_subset isClosed_closure hu,?_,belt_away L z δ ha hb,
    support_near_by_symmetry hA ha' hs hc hk ha hab hb z δ⟩
  exact fun _ hx => ⟨hu hx,he.trans_le (belt_vertical z ha hb hδ hx)⟩

end CapillaryLp.Steiner
