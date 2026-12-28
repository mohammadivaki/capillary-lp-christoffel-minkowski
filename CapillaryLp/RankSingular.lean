import CapillaryLp.RankQuotient

/-! # The points at which the Hessian is singular -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {c a b : E n} {r A C : ℝ} {k : ℕ} {d : ℝ} {f ψ : E n → ℝ}

def singularSet (R : ℝ) (u : E n → ℝ) := {y ∈ disk n R | ¬ PosAt u y}

theorem ConvexRobin.null_of_not_pos (h : ConvexRobin R u) (hx : x ∈ disk n R)
    (hp : ¬ PosAt u x) : ∃ a : E n, ‖a‖ = 1 ∧ D2 u x a a = 0 := by
  unfold PosAt at hp
  push Not at hp
  obtain ⟨b,hb,hb'⟩ := hp
  have he := le_antisymm hb' (h.nn x hx b)
  exact ⟨‖b‖⁻¹ • b,by simp [hb],by simp [he]⟩

theorem ConvexRobin.singular_compact (h : ConvexRobin R u) : IsCompact (singularSet R u) := by
  let S := disk n R ×ˢ sphere (0:E n) 1
  let T := {p ∈ S | D2 u p.1 p.2 p.2 = 0}
  have hs : IsCompact S := (disk_compact n R).prod (isCompact_sphere _ _)
  have hc : IsClosed T := hs.isClosed.isClosed_eq h.reg.c2.contPair continuousOn_const
  have ht : IsCompact T := hs.of_isClosed_subset hc (fun _ hp => hp.1)
  have he : singularSet R u = Prod.fst '' T := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,ha'⟩ := h.null_of_not_pos hx.1 hx.2
      exact ⟨(x,a),⟨⟨hx.1,mem_sphere_zero_iff_norm.mpr ha⟩,ha'⟩,rfl⟩
    · rintro ⟨⟨y,a⟩,hy,rfl⟩
      exact ⟨hy.1.1,fun hp =>
        (hp a (unit_ne (mem_sphere_zero_iff_norm.mp hy.1.2))).ne' hy.2⟩
  rw [he]
  exact ht.image continuous_fst

theorem ConvexRobin.interior_null (h : ConvexRobin R u) (hx : ‖x‖ < R)
    (he : D2 u x a a = 0) (b : E n) : D3 u x b a a = 0 := by
  have hm : IsLocalMin (fun y => D2 u y a a) x := by
    filter_upwards [closedBall_mem_nhds_of_mem (show x ∈ ball (0:E n) R by simpa [mem_ball])]
      with y hy
    exact he.trans_le (h.nn y hy a)
  rw [← D_pair (h.reg _ (mem_disk.mpr hx.le)),hm.fderiv_eq_zero]
  rfl


end CapillaryLp

