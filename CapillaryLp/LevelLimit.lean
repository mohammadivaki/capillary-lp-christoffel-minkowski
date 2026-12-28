import CapillaryLp.Continuation

/-! # Closure of the equation on a positive level set -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}
variable {k : ℕ} {a p q δ t : ℝ} {S : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}
    {φ g f : E n → ℝ} {v w₀ : Solution n R α}

open scoped Matrix.Norms.Elementwise

variable {ι : Type*} {l : Filter ι} {U : ι → Solution n R α} {b : ι → ℝ} {G : ι → E n → ℝ}

theorem lift_limit (ht : Tendsto U l (𝓝 v)) (hx : x ∈ disk n R) :
    Tendsto (fun i => lift (U i) x) l (𝓝 (lift v x)) := by
  simp_rw [lift_in _ hx]
  exact (raw_limit ((value.continuous.tendsto _).comp ht)).tendsto_at hx

theorem D2_limit (hR : 0 < R) (ht : Tendsto U l (𝓝 v)) (hx : x ∈ disk n R) :
    Tendsto (fun i => D2 (lift (U i)) x) l (𝓝 (D2 (lift v) x)) := by
  simp_rw [second_in hR _ hx]
  exact (raw_limit ((hess.continuous.tendsto _).comp ht)).tendsto_at hx

theorem area_limit (hR : 0 < R) (ht : Tendsto U l (𝓝 v)) (hx : x ∈ disk n R) (k : ℕ) :
    Tendsto (fun i => area k (lift (U i)) x) l (𝓝 (area k (lift v) x)) := by
  let f (B : Bil n) := md k (matOf n B) (Hess w x)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun B =>
    (show ContDiffAt ℝ 1 f B from md_cd (matOf n).contDiff.contDiffAt contDiffAt_const k).continuousAt
  have he (u : E n → ℝ) : area k u x = f (D2 u x) := by
    unfold f
    rw [matOf_Hess]; rfl
  simp_rw [he]
  exact (hc.tendsto _).comp (D2_limit hR ht hx)

theorem level_limit [l.NeBot] (hR : 0 < R) (ht : Tendsto U l (𝓝 v)) (hb : Tendsto b l (𝓝 a))
    (hg : ∀ x ∈ disk n R, Tendsto (fun i => G i x) l (𝓝 (g x)))
    (hδ : 0 < δ) (hp : ∀ i, ∀ x ∈ disk n R, δ ≤ lift (U i) x) (hpos : Positive R g)
    (hu : ∀ i, Level k (b i) (G i) (U i)) : Level k a g v := by
  have hh : Pos v := fun _ hx => hδ.trans_le
    (ge_of_tendsto (lift_limit ht hx) (Eventually.of_forall fun i => hp _ _ hx))
  refine ⟨?_,hh,hpos,?_⟩
  · intro x hx c
    have hc : Tendsto (fun i => D2 (lift (U i)) x c c) l (𝓝 (D2 (lift v) x c c)) :=
      ((show Continuous (fun B : Bil n => B c c) by fun_prop).tendsto _).comp (D2_limit hR ht hx)
    exact ge_of_tendsto hc (Eventually.of_forall fun i => (hu i).convex _ hx c)
  · intro x hx
    have hf := (hg _ hx).mul ((lift_limit ht hx).rpow hb (Or.inl (hh _ hx).ne'))
    exact tendsto_nhds_unique (area_limit hR ht hx k)
      (hf.congr fun i => ((hu i).eq x hx).symm)

theorem jet_bound_transfer {D : ℝ≥0} (hR : 0 < R) (hf : C2 R f) (h : JetBound R D f)
    (he : EqOn (lift v) f (disk n R)) : JetBound R D (lift v) := by
  have hc := lift_c2 hR v
  refine ⟨fun _ hx => by rw [he hx]; exact h.val _ hx,fun _ hx => ?_,fun _ hx => ?_⟩
  · rw [disk_deriv_eq hR hx (hc.diff hx) (hf.diff hx) he]
    exact h.first _ hx
  · rw [EK.D2_eq hR hc hf he hx]
    exact h.second _ hx

end CapillaryLp.DiskSpace

