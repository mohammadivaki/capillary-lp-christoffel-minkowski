import CapillaryLp.Parallel

/-! # The region between two caps -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {ρ : ℝ}

/-- The outer parallel map for the supports u and v. -/
def sweep (u v : E n → ℝ) (p : Space n) : Space n :=
  point u p.1 + p.2 • point v p.1

theorem sweep_apply (hu : C2 R u) (hv : C2 R v) (hx : x ∈ disk n R) (t : ℝ) :
    sweep u v (x,t) = point (u + t • v) x := by
  rw [point_add (hu.diff hx) ((hv.diff hx).const_smul t),point_smul (hv.diff hx)]
  rfl

theorem sweep_inj (hn : 0 < n) (hu : C2 R u) (hv : C2 R v)
    (hp : ∀ x ∈ disk n R, 0 < v x) (hc : ∀ t : ℝ, 0 < t → Cap R (u + t • v)) :
    InjOn (sweep u v) (disk n R ×ˢ Ioi 0) := by
  rintro ⟨x,t⟩ ⟨hx,ht⟩ ⟨y,s⟩ ⟨hy,hs⟩ he
  change x ∈ disk n R at hx
  change y ∈ disk n R at hy
  rw [sweep_apply hu hv hx,sweep_apply hu hv hy] at he
  have ht' := (hc t ht).point_mem hn hx
  have hs' := (hc s hs).point_mem hn hy
  have h1 := ht'.2 _ hy
  have h2 := hs'.2 _ hx
  rw [he,plane_point_self] at h1
  rw [← he,plane_point_self] at h2
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_le_add_iff_left] at h1 h2
  have hts := le_antisymm (le_of_mul_le_mul_right h2 (hp x hx))
    (le_of_mul_le_mul_right h1 (hp y hy))
  subst s
  exact Prod.ext ((hc t ht).point_inj hx hy he) rfl

theorem sweep_image (hn : 0 < n) (hR : 0 < R) (hu : C2 R u) (hv : C2 R v)
    (hp : ∀ x ∈ disk n R, 0 < v x) (hc : ∀ t : ℝ, 0 < t → Cap R (u + t • v)) (ρ : ℝ) :
    sweep u v '' (disk n R ×ˢ Ioc 0 ρ) = body R (u + ρ • v) \ body R u := by
  ext z
  constructor
  · rintro ⟨⟨x,t⟩,⟨hx,ht,ht'⟩,rfl⟩
    change x ∈ disk n R at hx
    rw [sweep_apply hu hv hx]
    have hm := (hc t ht).point_mem hn hx
    refine ⟨body_mono (fun y hy => ?_) hm,fun h => ?_⟩
    · exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right ht' (hp _ hy).le)
    · have h' := h.2 _ hx
      rw [plane_point_self] at h'
      exact (lt_add_of_pos_right _ (mul_pos ht (hp _ hx))).not_ge h'
  · rintro ⟨hz,hnm⟩
    let f (x : E n) := (plane z x - u x) / v x
    have hf : ContinuousOn f (disk n R) :=
      (((continuousOn_const.inner continuousOn_id).add continuousOn_const).sub hu.cont).div
        hv.cont (fun _ hx => (hp _ hx).ne')
    obtain ⟨x,hx,hm⟩ := (disk_compact n R).exists_isMaxOn ⟨0,zero_mem_disk n hR.le⟩ hf
    let t := f x
    have hle (y) (hy : y ∈ disk n R) : plane z y ≤ u y + t * v y :=
      sub_le_iff_le_add'.mp ((div_le_iff₀ (hp y hy)).mp (hm hy))
    have ht : 0 < t := by
      by_contra! h
      exact hnm ⟨hz.1,fun y hy => (hle y hy).trans
        (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h (hp y hy).le))⟩
    have ht' : t ≤ ρ := by
      apply (div_le_iff₀ (hp _ hx)).mpr
      exact sub_le_iff_le_add'.mpr (hz.2 x hx)
    refine ⟨(x,t),⟨hx,ht,ht'⟩,?_⟩
    rw [sweep_apply hu hv hx]
    apply (graph_contact hR (hc t ht).reg (hc t ht).robin (z := z) ⟨hz.1,hle⟩ hx ?_).symm
    change plane z x = u x + (plane z x - u x) / v x * v x
    rw [div_mul_cancel₀ _ (hp _ hx).ne']
    ring

end CapillaryLp

