import CapillaryLp.WideCut

/-! # Comparison of two defining functions across a transverse boundary -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

variable {Y : E n → E (n+1)}

open scoped Pointwise

variable {r t : ℝ} {W : Set (E (n+1))}

namespace Wide

variable {a b z w₀ : E (n+1)} {c : ℝ} {D : Set (E (n+1))}

theorem sign_segment {v : E n} (hr : 0 < r)
    (h₁ : f y < 0) (h₂ : 0 < f (y + r • v))
    (hf : ∀ s ∈ Icc (0:ℝ) r, ContinuousAt f (y+s • v))
    (hg : ∀ s ∈ Icc (0:ℝ) r, DifferentiableAt ℝ g (y+s • v) ∧
      0 < fderiv ℝ g (y+s • v) v)
    (hc : ∀ s ∈ Icc (0:ℝ) r, f (y+s • v) = 0 → g (y+s • v) = c) : g y < c := by
  let L (s : ℝ) := y + s • v
  have he : L 0 = y := by simp [L]
  have hl : Continuous L := by unfold L; fun_prop
  have hh : ContinuousOn (fun s => f (L s)) (Icc 0 r) :=
    fun s hs => ((hf s hs).comp (x:=s) hl.continuousAt).continuousWithinAt
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hr.le hh (show (0:ℝ) ∈ Icc (f (L 0)) (f (L r))
    from ⟨by rw [he]; exact h₁.le,h₂.le⟩)
  have hs₀ : 0 < s := hs.1.lt_of_ne (by rintro rfl; exact h₁.ne (by simpa only [he] using hs'))
  have hm : StrictMonoOn (fun s => g (y + s • v)) (Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hh => (along_deriv (hg _ hh).1).continuousAt.continuousWithinAt) ?_
    intro z hz
    rw [(along_deriv (hg z (interior_subset hz)).1).deriv]
    exact (hg _ (interior_subset hz)).2
  have hp := hm (left_mem_Icc.mpr hr.le) hs hs₀
  simpa only [zero_smul,add_zero,hc _ hs hs'] using hp

theorem sign_near {v : E n}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (hg : ContDiffAt ℝ 1 g x) (hd : 0 < fderiv ℝ g x v)
    (hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < f (x+t • v))
    (hc : ∀ᶠ y in 𝓝 x, f y = 0 → g y = c) :
    ∀ᶠ y in 𝓝 x, f y < 0 → g y < c := by
  have ht : Tendsto (fun p : E n × ℝ => p.1 + p.2 • v) (𝓝 (x,0)) (𝓝 x) := by
    have hh : Continuous (fun p : E n × ℝ => p.1 + p.2 • v) := by fun_prop
    simpa using hh.tendsto (x,0)
  have hd' : ContinuousAt (fun y => fderiv ℝ g y v) x :=
    (hg.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply continuousAt_const
  have hh := ht.eventually (hf.and (((hg.eventually (by simp)).and
    (hd'.eventually (lt_mem_nhds hd))).and hc))
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hh
  obtain ⟨r,hr,hr',hp⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and
    (((eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds).and hp)).exists
  change 0 < r at hr
  have ha (y : E n) (hy : y ∈ ball x ε) (s : ℝ) (hs : s ∈ Icc 0 r) :
      (y,s) ∈ ball (x,0) ε := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨mem_ball.mp hy,by simpa [Real.dist_eq,abs_of_nonneg hs.1] using hs.2.trans_lt hr'⟩
  have he : ContinuousAt (fun y => f (y+r • v)) x :=
    (hb (ha x (mem_ball_self hε) r (right_mem_Icc.mpr hr.le))).1.comp
      (x:=x) (continuousAt_id.add continuousAt_const)
  filter_upwards [ball_mem_nhds x hε,he.eventually (lt_mem_nhds hp)] with y hy hy'
  exact fun h => sign_segment hr h hy' (fun s hs => (hb (ha _ hy _ hs)).1)
    (fun s hs => ⟨(hb (ha _ hy _ hs)).2.1.1.differentiableAt one_ne_zero,
      (hb (ha _ hy _ hs)).2.1.2⟩) (fun s hs => (hb (ha _ hy _ hs)).2.2)


end Wide

end CapillaryLp

