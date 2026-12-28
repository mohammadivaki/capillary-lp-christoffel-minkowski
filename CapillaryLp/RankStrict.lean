import CapillaryLp.RankGeodesic
import CapillaryLp.RankSingular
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

theorem leastRadius_zero_iff (h : RankEquation R k d f u) (hx : x ∈ disk n R) :
    leastRadius u x = 0 ↔ ¬ PosAt u x := by
  constructor
  · intro hz hp
    obtain ⟨B,hB,hb⟩ := compact_posAt h.reg.c3.c2 isCompact_singleton
      (singleton_subset_iff.mpr hx) (by rintro _ rfl; exact hp)
    have hl : B ≤ leastRadius u x := (h.leastRadius_lower hx).mpr (quotient_lower (hb x rfl))
    exact hB.not_ge (hl.trans_eq hz)
  · intro hn
    obtain ⟨a,ha,h₀⟩ := h.convex.null_of_not_pos hx hn
    have hl := h.leastRadius_le_quotient hx (unit_ne ha)
    have hu : 0 ≤ leastRadius u x := (h.leastRadius_lower hx).mpr (by
      simpa only [zero_mul] using h.convex.nn x hx)
    exact le_antisymm (by simpa [radiusQuotient,h₀] using hl) hu

/-- The strong minimum principle for the least principal radius. -/
theorem strong_minimum (h : RankEquation R k d f u) (hx : ‖x‖ < R)
    (hz : leastRadius u x = 0) (hy : ‖y‖ < R) : leastRadius u y = 0 := by
  have h₀ := (h.leastRadius_zero_iff (mem_disk.mpr hx.le)).mp hz
  apply (h.leastRadius_zero_iff (mem_disk.mpr hy.le)).mpr
  intro hp
  let V := (singularSet R u)ᶜ
  have ho : IsOpen V := h.convex.singular_compact.isClosed.isOpen_compl
  have hn : (ball (0:E n) R ∩ V).Nonempty := by
    exact ⟨y,by simpa [mem_ball],fun hh => hh.2 hp⟩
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
  exact hm ⟨mem_disk.mpr hx.le,h₀⟩

theorem interior (h : RankEquation R k d f u) (hx : ‖x‖ < R) : PosAt u x := by
  by_contra hn
  have hz := (h.leastRadius_zero_iff (mem_disk.mpr hx.le)).mpr hn
  obtain ⟨y,hy,hp⟩ := positive_point h.radius h.reg.c3.c2 h.pos h.convex.robin
  have hm := mem_disk.mpr hy.le
  exact (h.leastRadius_zero_iff hm).mp (h.strong_minimum hx hz hy)
    (posAt_of_pd (h.reg.c3.c2 _ hm) hp)

theorem cap_of_log (h : RankEquation R k d f u)
    (hb : ∀ x, ‖x‖ = R →
      -R⁻¹ ≤ fderiv ℝ (fun y => Real.log (sphericalRhs d f u y)) x (mu R x)) : Cap R u where
  reg := h.reg.c3.c2
  robin := h.convex.robin
  pos := by
    intro x hx a ha
    rcases (mem_disk.mp hx).eq_or_lt with he|hl
    · by_contra! hf
      obtain ⟨e,hp,hn,hd⟩ := h.parallel_null he (hb x he) ha (le_antisymm hf (h.convex.nn x hx a))
      exact h.hopf_contradiction he (fun _ hy => h.interior hy)
        (Meridian.geodesic h.radius he) hp hn hd
    · exact h.interior hl _ ha

theorem cap (h : RankEquation R k d f u) : Cap R u :=
  h.cap_of_log fun _ hx => h.log_rim hx

end RankEquation


end CapillaryLp

