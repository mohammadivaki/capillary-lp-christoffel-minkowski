import CapillaryLp.RankHopf
import CapillaryLp.RankSingular
import CapillaryLp.RankRim
import CapillaryLp.RankStart

/-! # Strict convexity on the closed ball -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {c a b : E n} {r A C : ℝ} {k : ℕ} {d : ℝ} {f ψ : E n → ℝ}

namespace RankEquation

theorem positive_near (h : RankEquation R k d f u) (hp : PosAt u c)
    (hy : ‖c‖ + ‖y-c‖ < R) : PosAt u y := by
  by_contra hn
  have hy' : y ∈ singularSet R u := ⟨mem_disk.mpr ((shift_norm y c).trans hy.le),hn⟩
  obtain ⟨x,hx,hm⟩ := h.convex.singular_compact.exists_isMinOn ⟨y,hy'⟩
    (show ContinuousOn (fun z => ‖z-c‖) _ from (continuous_id.sub continuous_const).norm.continuousOn)
  have he : x ≠ c := fun he => hx.2 (he.symm ▸ hp)
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hs : ‖c‖ + ‖x-c‖ < R := (add_le_add_right (hm hy') _).trans_lt hy
  have hball : ∀ z : E n, ‖z-c‖ < ‖x-c‖ → PosAt u z := by
    intro z hz
    by_contra hn'
    have hz' : z ∈ disk n R := mem_disk.mpr ((shift_norm z c).trans
      ((add_le_add_right hz.le _).trans hs.le))
    exact hz.not_ge (@hm z ⟨hz',hn'⟩)
  obtain ⟨a,ha,ha'⟩ := h.convex.null_of_not_pos hx.1 hx.2
  have hh := h.hopf hr hs.le hball rfl (unit_ne ha) ha'
  exact hh.ne (h.convex.interior_null ((shift_norm x c).trans_lt hs) ha' _)

theorem interior (h : RankEquation R k d f u) (hx : ‖x‖ < R) : PosAt u x := by
  let V := (singularSet R u)ᶜ
  have ho : IsOpen V := h.convex.singular_compact.isClosed.isOpen_compl
  have hn : (ball (0:E n) R ∩ V).Nonempty := by
    obtain ⟨y,hy,hp⟩ := positive_point h.radius h.reg.c3.c2 h.pos h.convex.robin
    exact ⟨y,by simpa [mem_ball],fun hh => hh.2 (posAt_of_pd
      (h.reg.c3.c2 _ (mem_disk.mpr hy.le)) hp)⟩
  have hc : closure V ∩ ball (0:E n) R ⊆ V := by
    intro y hy
    have hi : ‖y‖ < R := by simpa [mem_ball] using hy.2
    obtain ⟨z,hz,hzy⟩ := Metric.mem_closure_iff.mp hy.1 ((R-‖y‖)/2) (by linarith)
    rw [dist_eq_norm] at hzy
    have h1 := shift_norm z y
    rw [norm_sub_rev z y] at h1
    have h2 : z ∈ disk n R := mem_disk.mpr (by linarith [norm_nonneg (y-z)])
    have h3 : PosAt u z := Classical.byContradiction fun hp => hz ⟨h2,hp⟩
    exact fun hh => hh.2 (h.positive_near h3 (by linarith))
  have hm := (convex_ball (0:E n) R).isPreconnected.subset_of_closure_inter_subset ho hn hc
    (show x ∈ ball (0:E n) R by simpa [mem_ball])
  exact Classical.byContradiction fun hh => hm ⟨mem_disk.mpr hx.le,hh⟩

theorem cap (h : RankEquation R k d f u) : Cap R u where
  reg := h.reg.c3.c2
  robin := h.convex.robin
  pos := by
    intro x hx a ha
    rcases (mem_disk.mp hx).eq_or_lt with he|hl
    · by_contra! hf
      obtain ⟨hr,hd⟩ := h.boundary_null he ha (le_antisymm hf (h.convex.nn x hx a))
      have hn : x ≠ 0 := norm_pos_iff.mp (he.symm ▸ h.radius)
      have hh := h.hopf (c := 0) h.radius (by simp) (fun y hy => h.interior (by simpa using hy))
        (by simpa using he : ‖x-0‖ = R) hn hr
      rw [sub_zero,hd] at hh
      exact lt_irrefl _ hh
    · exact h.interior hl _ ha

end RankEquation


end CapillaryLp

