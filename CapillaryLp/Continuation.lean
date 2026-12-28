import CapillaryLp.DataBranch
import CapillaryLp.PathHolder

/-! # The set of parameters admitting smooth strictly convex solutions -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}
variable {k : ℕ} {a p q δ t : ℝ} {S : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}
    {φ g f : E n → ℝ} {v w₀ : Solution n R α}

def Attained (R : ℝ) (k : ℕ) (p : ℝ) (φ : E n → ℝ) :=
  ∃ u, ContDiff ℝ ∞ u ∧ EvenOn R u ∧ Solves R k p φ u

structure Continuation (R : ℝ) (k : ℕ) (p : ℝ) (Q : ℝ → ℝ) (Φ : ℝ → E n → ℝ)
    : Prop extends DataPath R p (Icc 0 1) Q Φ where
  smooth : ContDiff ℝ ∞ Q
  joint : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ disk n R, SmoothNear (Function.uncurry Φ) (t,x)
  even : ∀ t ∈ Icc (0:ℝ) 1, EvenOn R (Φ t)
  convex : ∀ t ∈ Icc (0:ℝ) 1, ConvexDatum R (CapillaryLp.lift (transform k (Q t) (Φ t)))
  start : Attained R k (Q 0) (Φ 0)

def solvable (R : ℝ) (k : ℕ) (Q : ℝ → ℝ) (Φ : ℝ → E n → ℝ) :=
  {t ∈ Icc (0:ℝ) 1 | Attained R k (Q t) (Φ t)}

theorem Strict.semidef (hv : Strict v) (hx : x ∈ disk n R) (b : E n) :
    0 ≤ D2 (lift v) x b b := by
  by_cases hb : b = 0
  · simp [hb]
  exact (hv.cap.pos _ hx b hb).le

theorem level_of_eq (hR : 0 < R) (hk : k ≤ n) (hp : Positive R φ)
    (hu : Solves R k p φ f) (he : EqOn (lift v) f (disk n R)) :
    Level k (p-1) (weight k (p-1) φ) v := by
  have hs := strict_of_eq hR hu.cap hu.pos he
  refine ⟨fun _ hx => hs.semidef hx,hs.pos,weight_pos hk hp _,fun x hx => ?_⟩
  have hh : area k (lift v) x = area k f x := by
    rw [area,area,mixedHess,mixedHess,disk_Hess_eq hR hs.cap.reg hu.cap.reg he hx]
  rw [hh,he hx]
  exact (div_eq_iff (Real.rpow_pos_of_pos (hu.pos x hx) _).ne').mp
    ((equation_iff hk (hu.pos _ hx)).mp (hu.eqn x hx))

theorem strict_level (hR : 0 < R) (hw : EqOn (lift w₀) (model R) (disk n R))
    (hv : Strict v) (hp : Positive R g)
    (he : ∀ p : disk n R, (curvature k ((a,w₀),v)).val p = g p) :
    Level k a g v := by
  refine ⟨fun _ hx => hv.semidef hx,hv.pos,hp,fun x hx => ?_⟩
  have h := he ⟨x,hx⟩
  rw [curvature_model hR hw hv.pos] at h
  exact (div_eq_iff (Real.rpow_pos_of_pos (hv.pos x hx) _).ne').mp h

theorem Continuation.attained (h : Continuation R k p Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k < n) (_hp : p < k+1) (hα : 0 < α) (ha : α ≤ 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hv : Level k (Q t-1) (pathWeight k Q Φ t) v) :
    Attained R k (Q t) (Φ t) := by
  have hd : Smooth R (Φ t) := fun x hx =>
    (h.joint _ ht _ hx).self_of_nhds.comp (g:=Function.uncurry Φ) x
      (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨u,hu,he,hs,_⟩ := hv.solution hR hk hkn hα ha (h.range _ ht).1 hd (h.pos _ ht) (h.convex _ ht)
  exact ⟨u,hu,he,hs⟩

theorem Continuation.family (h : Continuation R k p Q Φ) (hk : k ≤ n) (ha : α ≤ 1) :
    ∃ G : ℝ → Target n R α, (∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ G t) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ x : disk n R, (G t).val x = pathWeight k Q Φ t x :=
  data_family ha (fun _ ht _ hx => weight_near hk h.smooth (h.joint _ ht _ hx))
    (fun _ ht => weight_even (h.even _ ht) _ _)

end CapillaryLp.DiskSpace

