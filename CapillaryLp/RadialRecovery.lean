import CapillaryLp.Residual
import CapillaryLp.MixedData

/-! # The radial entry of the Hessian on the positive level set -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {s : Set (E n)}
  {U : X → Solution n R α} {O : X → End n} {u : E n → ℝ}

variable {k : ℕ} {a : ℝ} {g : E n → ℝ} {v : Solution n R α}

variable {b : E n}

def slope (k : ℕ) (u : E n → ℝ) (b x : E n) :=
  md k (residual u b x + CapillaryLp.outer x x) (Hess w x) -
    md k (residual u b x) (Hess w x)

theorem slope_eq (hk : k < n) (u : E n → ℝ) (b x : E n) :
    slope k u b x = (k:ℝ) * slot k (Hess u x) (Hess w x) (CapillaryLp.outer x x) := by
  have hn : 0 < n := by omega
  have hi := md_along_outer hk.le hn (residual u b x) (Hess w x) x x 1
  rw [one_smul,one_mul] at hi
  have he := slot_along_outer hn k (residual u b x) (Hess w x) x x (unknown u b x)
  rw [residual_add] at he
  rw [slope,hi,he]
  ring

theorem Level.hess_psd (h : Level k a g v) (hR : 0 < R) (hx : x ∈ disk n R) :
    (Hess (lift v) x).PosSemidef := by
  have hc := lift_c2 hR v _ hx
  refine psd_form (Matrix.isHermitian_hessianMatrix hc) fun y => ?_
  rw [form_Hess hc]
  exact h.convex _ hx _

theorem Level.slope_pos (h : Level k a g v) (hR : 0 < R) (hk : 1 ≤ k)
    (hkn : k < n) (hx : x ∈ disk n R) (hn : x ≠ 0) (b : E n) :
    0 < slope k (lift v) b x := by
  have hp : 0 < area k (lift v) x := by
    rw [h.eq _ hx]
    exact mul_pos (h.rhs _ hx) (Real.rpow_pos_of_pos (h.pos _ hx) _)
  rw [slope_eq hkn]
  exact mul_pos (by positivity)
    (slot_pos_weak hk hkn (h.hess_psd hR hx) (Hess_w_pos _) hp hn)

theorem recover (hkn : k < n) (h : slope k u b x ≠ 0) :
    unknown u b x =
      (area k u x - md k (residual u b x) (Hess w x)) / slope k u b x := by
  have hh := md_along_outer hkn.le (by omega) (residual u b x) (Hess w x) x x (unknown u b x)
  rw [residual_add] at hh
  have hi := md_along_outer hkn.le (by omega) (residual u b x) (Hess w x) x x 1
  rw [one_smul,one_mul] at hi
  rw [eq_div_iff h,area,mixedHess,hh,slope,hi]
  ring

theorem mixed_unknown (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hs : s ⊆ disk n R) (h : Level k a g v) (hg : ContDiffOn ℝ ∞ g (disk n R))
    (hf : OrbitFamily (lift v) O U) (hi : Gradients s m R α (lift v))
    (hne : ∀ x ∈ s, ⟪b,x⟫ ≠ 0)
    (hr : AllMixed s m (fun t x => residual (lift (U t)) b x)) :
    AllMixed s m (fun t x => unknown (lift (U t)) b x) := by
  have hp := mixed_md k hr (mixed_weight _ _)
  have hq : AllMixed s m (fun t x => slope k (lift (U t)) b x) :=
    (mixed_md k (hr.add (mixed_outer _ _)) (mixed_weight _ _)).sub hp
  have he : ∀ᶠ t in 𝓝 0, ∀ x ∈ s, slope k (lift (U t)) b x ≠ 0 := by
    filter_upwards [hf.value,hf.orthogonal] with t ht ht'
    intro x hx
    have hn : x ≠ 0 := fun h => hne x hx (by simp [h])
    exact ((h.rotate hR ht' ht).slope_pos hR hk hkn (hs hx) hn _).ne'
  have hn := (mixed_area hR hs h hg hf hi).sub hp
  refine (hn.div hq he.self_of_nhds).congr ?_
  exact fun x hx => he.mono fun _ ht => recover hkn (ht x hx)

end CapillaryLp.DiskSpace

