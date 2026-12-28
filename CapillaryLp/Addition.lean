import CapillaryLp.Body

/-! # Minkowski addition in the half-space -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open scoped Pointwise

variable {z : Space n}

theorem mem_body_add {a b : Space n} (ha : a ∈ body R u) (hb : b ∈ body R v) :
    a + b ∈ body R (u+v) := by
  refine ⟨add_nonneg ha.1 hb.1,fun x hx => ?_⟩
  rw [plane_add]
  exact add_le_add (ha.2 _ hx) (hb.2 _ hx)

theorem mem_body_smul {a : Space n} {t : ℝ} (ht : 0 ≤ t) (ha : a ∈ body R u) :
    t • a ∈ body R (t • u) := by
  refine ⟨mul_nonneg ht ha.1,fun x hx => ?_⟩
  rw [plane_smul]
  exact mul_le_mul_of_nonneg_left (ha.2 _ hx) ht

theorem body_smul (R : ℝ) (u : E n → ℝ) {t : ℝ} (ht : 0 < t) :
    body R (t • u) = t • body R u := by
  ext z
  constructor
  · intro hz
    refine ⟨t⁻¹ • z,?_,smul_inv_smul₀ ht.ne' _⟩
    simpa [inv_smul_smul₀ ht.ne'] using mem_body_smul (inv_pos.mpr ht).le hz
  · rintro ⟨a,ha,rfl⟩
    exact mem_body_smul ht.le ha

theorem decompose_vertical {a b z : Space n} (ha : a ∈ body R u) (hb : b ∈ body R v)
    (h0 : 0 ≤ z.2) (he : (a+b).1 = z.1) (hle : z.2 ≤ (a+b).2) :
    z ∈ body R u + body R v := by
  let c := min z.2 a.2
  have hc : 0 ≤ c := le_min h0 ha.1
  have hd : 0 ≤ z.2 - c := sub_nonneg.mpr (min_le_left _ _)
  have he' : z.2 - c ≤ b.2 := by
    rw [sub_le_comm]
    exact le_min (sub_le_self _ hb.1) (sub_le_iff_le_add.mpr hle)
  refine ⟨(a.1,c),mem_body_mono ha hc (min_le_right _ _),
    (b.1,z.2 - c),mem_body_mono hb hd he',?_⟩
  exact Prod.ext he (add_sub_cancel _ _)

theorem body_add (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hv : Cap R v) :
    body R (u+v) = body R u + body R v := by
  ext z
  constructor
  · intro hz
    have hc := hu.add hv
    obtain ⟨x,hx,hg,hh⟩ := graph_cover hR hc.reg hc.robin hz
    have he := point_add (hu.reg.diff hx) (hv.reg.diff hx)
    apply decompose_vertical (hu.point_mem hn hx) (hv.point_mem hn hx) hz.1
    · rw [← he]
      exact hg
    · rw [← he]
      exact hh
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact mem_body_add ha hb

theorem body_mono (h : ∀ x ∈ disk n R, u x ≤ v x) : body R u ⊆ body R v :=
  fun _ hz => ⟨hz.1,fun x hx => (hz.2 x hx).trans (h x hx)⟩

theorem surface_separated (hn : 0 < n) (hu : Cap R u)
    (hlt : ∀ x ∈ disk n R, u x < v x) : Disjoint (surface R u) (surface R v) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hl := (hu.point_mem hn hx).2 y hy
  rw [← he,plane_point_self] at hl
  exact (hlt _ hy).not_ge hl

theorem body_zero_subset (hR : 0 < R) (hz : z ∈ body R 0) : z = 0 := by
  have h := hz.2 0 (zero_mem_disk n hR.le)
  simp [plane] at h
  have h0 := le_antisymm h hz.1
  have hv : innerSL ℝ (-z.1) = 0 :=
    linear_nonneg_disk hR (by
      intro y hy
      have hh := hz.2 y hy
      simp only [plane,h0,add_zero,Pi.zero_apply] at hh
      change 0 ≤ ⟪-z.1,y⟫
      rwa [inner_neg_left,neg_nonneg])
  have hi : ⟪-z.1,z.1⟫ = 0 := congrArg (fun L : E n →L[ℝ] ℝ => L z.1) hv
  rw [inner_neg_left,neg_eq_zero,inner_self_eq_zero] at hi
  exact Prod.ext hi h0

theorem body_zero (n : ℕ) (hR : 0 < R) : body R (0 : E n → ℝ) = {0} := by
  ext z
  exact ⟨body_zero_subset hR, by rintro rfl; exact ⟨le_rfl,fun _ _ => by simp [plane]⟩⟩

end CapillaryLp

