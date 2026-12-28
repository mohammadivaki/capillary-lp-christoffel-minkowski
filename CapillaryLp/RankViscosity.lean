import CapillaryLp.RankQuotient

/-! # The viscosity inequality for the least principal radius -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u f : E n → ℝ} {x a : E n} {k : ℕ} {d : ℝ}

theorem quotient_lower {s : ℝ} (h : ∀ a : E n, ‖a‖ = 1 → s ≤ radiusQuotient u (x,a))
    (b : E n) : s * D2 w x b b ≤ D2 u x b b := by
  by_cases hb : b = 0
  · simp [hb]
  have hl := h (‖b‖⁻¹ • b) (by simp [hb])
  have he := (le_div_iff₀ (D2_w_pos x (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hb)) hb))).mp hl
  simp at he
  have hp := norm_pos_iff.mpr hb
  field_simp at he
  exact he

/-- The least principal radius, expressed by the Rayleigh minimum. -/
def leastRadius (u : E n → ℝ) (x : E n) :=
  sInf ((fun b => tau (support u) x b b) '' {b | metric x b b = 1})

namespace RankEquation

theorem leastRadius_le (h : RankEquation R k d f u) (hx : x ∈ disk n R)
    (ha : metric x a a = 1) : leastRadius u x ≤ tau (support u) x a a := by
  refine csInf_le ⟨0,?_⟩ ⟨a,ha,rfl⟩
  rintro _ ⟨b,_,rfl⟩
  dsimp only
  rw [tau_support (h.reg.c3.c2 _ hx)]
  exact div_nonneg (h.convex.nn _ hx b) (w_pos x).le

theorem unit_normalize (x : E n) (ha : a ≠ 0) :
    metric x ((Real.sqrt (metric x a a))⁻¹ • a) ((Real.sqrt (metric x a a))⁻¹ • a) = 1 := by
  have hp := metric_pos x ha
  have hn := (Real.sqrt_pos.mpr hp).ne'
  let r := Real.sqrt (metric x a a)
  change metric x (r⁻¹ • a) (r⁻¹ • a) = _
  rw [metric_eq]
  have hr : r ^ 2 = D2 w x a a / w x := (Real.sq_sqrt hp.le).trans (metric_eq _ _ _)
  have he : D2 w x a a = r^2*w x := ((eq_div_iff (w_pos x).ne').mp hr).symm
  have hw := w_pos x
  have h₀ : r ≠ 0 := hn
  simp [he]
  field_simp

theorem leastRadius_le_quotient (h : RankEquation R k d f u) (hx : x ∈ disk n R)
    (ha : a ≠ 0) : leastRadius u x ≤ radiusQuotient u (x,a) := by
  have hh := h.leastRadius_le hx (unit_normalize x ha)
  rw [tau_support (h.reg.c3.c2 _ hx)] at hh
  have h₀ := metric_pos x ha
  have hr := Real.sqrt_pos.mpr h₀
  have hw := w_pos x
  have hd := D2_w_pos x ha
  refine hh.trans_eq ?_
  simp [radiusQuotient]
  field_simp
  rw [Real.sq_sqrt h₀.le,metric_eq]
  field_simp

theorem leastRadius_lower (h : RankEquation R k d f u) (hx : x ∈ disk n R) {s : ℝ} :
    s ≤ leastRadius u x ↔ ∀ b : E n, s * D2 w x b b ≤ D2 u x b b := by
  constructor
  · intro hs b
    by_cases hb : b = 0
    · simp [hb]
    exact (le_div_iff₀ (D2_w_pos x hb)).mp (hs.trans (h.leastRadius_le_quotient hx hb))
  · intro hl
    have hn : 0 < n := (Nat.zero_le k).trans_lt h.dim
    have ha : e (n := n) ⟨0,hn⟩ ≠ 0 := by simp [e]
    refine le_csInf ⟨_,_,unit_normalize x ha,rfl⟩ ?_
    rintro _ ⟨a,ha',rfl⟩
    change metric x a a = 1 at ha'
    rw [metric_eq,div_eq_iff (w_pos _).ne',one_mul] at ha'
    dsimp only
    rw [tau_support (h.reg.c3.c2 _ hx),le_div_iff₀ (w_pos _)]
    simpa only [ha'] using hl a

theorem leastRadius_min (h : RankEquation R k d f u) (hx : x ∈ disk n R) :
    ∃ a : E n, ‖a‖ = 1 ∧ D2 u x a a = leastRadius u x * D2 w x a a := by
  have hn : 0 < n := (Nat.zero_le k).trans_lt h.dim
  let S := ({x} : Set (E n)) ×ˢ sphere (0:E n) 1
  have hs : IsCompact S := isCompact_singleton.prod (isCompact_sphere _ _)
  have he : S.Nonempty := ⟨(x,e ⟨0,hn⟩),rfl,mem_sphere_zero_iff_norm.mpr (by simp [e])⟩
  obtain ⟨⟨y,a⟩,⟨hy,ha⟩,hm⟩ := hs.exists_isMinOn he
    (h.reg.c3.c2.quotient_cont (singleton_subset_iff.mpr hx))
  change y = x at hy
  subst y
  have hu : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha
  have hq : radiusQuotient u (x,a) ≤ leastRadius u x :=
    (h.leastRadius_lower hx).mpr (quotient_lower fun b hb => @hm (x,b)
      ⟨rfl,mem_sphere_zero_iff_norm.mpr hb⟩)
  exact ⟨a,hu,(div_eq_iff (D2_w_pos x (unit_ne hu)).ne').mp
    (le_antisymm hq (h.leastRadius_le_quotient hx (unit_ne hu)))⟩

end RankEquation

/-- The viscosity inequality of Section 5 in affine coordinates. -/
def ViscosityInequality (R : ℝ) (k : ℕ) (u : E n → ℝ) (C : ℝ) :=
  ∀ x : E n, ‖x‖ < R → ∀ ψ, ContDiffAt ℝ 2 ψ x → ψ x = leastRadius u x →
    (∀ᶠ y in 𝓝 x, ψ y ≤ leastRadius u y) →
    lin k x (Hess u x) (Hess ψ x) ≤ C * (ψ x + ‖gradient ψ x‖)

theorem RankEquation.viscosity_inequality (h : RankEquation R k d f u) :
    ∃ C : ℝ, 0 ≤ C ∧ ViscosityInequality R k u C := by
  obtain ⟨C,hC,hb⟩ := h.test_bound
  refine ⟨C,hC,fun x hx ψ hc he hl => ?_⟩
  have hm := mem_disk.mpr hx.le
  obtain ⟨a,ha,h₀⟩ := h.leastRadius_min hm
  refine hb x hx ψ a ⟨hc,?_,ha,by rw [he,h₀],?_⟩
  · rw [he,h.leastRadius_lower hm]
    simpa only [zero_mul] using h.convex.nn x hm
  · filter_upwards [closedBall_mem_nhds_of_mem (show x ∈ ball (0:E n) R by simpa [mem_ball]),
      hl] with y hy hy'
    exact (h.leastRadius_lower hy).mp hy'

end CapillaryLp
