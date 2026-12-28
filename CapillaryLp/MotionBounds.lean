import CapillaryLp.Displacement
import CapillaryLp.UniformAlgebra

/-! # Difference quotients for a smooth change of variables -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

variable {F H : ι → E n → X} {G : ι → E n → Y}
    {r t : ℝ} {T : ι → ℝ} {Φ : ℝ → E n → E n}

variable {V : E n → E n}


def Joint (R r : ℝ) (P : ℝ → E n → X) : Prop :=
  ∀ t ∈ Icc 0 r, ∀ x ∈ disk n R, ContDiffAt ℝ ∞ (Function.uncurry P) (t,x)

def timeD (P : ℝ → E n → X) (t : ℝ) (x : E n) :=
  fderiv ℝ (Function.uncurry P) (t,x) (1,0)

variable {P : ℝ → E n → X}

theorem Joint.holder (h : Joint R r P) (ha : α ≤ 1) :
    Holds α (Function.uncurry P) (Icc 0 r ×ˢ disk n R) :=
  holds_c1 ha (isCompact_Icc.prod (disk_compact n R))
    (fun p hp => (h _ hp.1 _ hp.2).of_le (by simp))

theorem Joint.velocity (h : Joint R r P) : Joint R r (timeD P) :=
  fun _ ht _ hx => ((h _ ht _ hx).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem Joint.time (h : Joint R r P) (ht : t ∈ Icc 0 r) (hx : x ∈ disk n R) :
    HasDerivAt (fun s => P s x) (timeD P t x) t := by
  have hd : HasDerivAt (fun s => (s,x)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have he : HasFDerivAt (Function.uncurry P) (fderiv ℝ (Function.uncurry P) (t,x)) ((fun s => (s,x)) t) :=
    ((h t ht x hx).differentiableAt (by simp)).hasFDerivAt
  exact he.comp_hasDerivAt t hd

theorem Joint.spatial (h : Joint R r P) :
    Joint R r (fun t => fderiv ℝ (P t)) := by
  intro t ht x hx
  let G (p : ℝ × E n) := P p.1
  have hc : ContDiffAt ℝ ∞ (Function.uncurry G) ((t,x),x) :=
    (h t ht x hx).comp (g:=Function.uncurry P) ((t,x),x)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact hc.fderiv (g:=Prod.snd) contDiffAt_snd (by simp)

theorem Joint.delta (h : Joint R r P) (hr : RangeCondition R α)
    (ht : ∀ i, T i ∈ Ioc 0 r) :
    Uniform α (quotient T (fun _ => P)) (disk n R) :=
  uniform_quotient (Q:=fun _ => timeD P) ht
    (fun _ _ hx _ hs => h.time hs hx)
    (uniform_slice (T:=fun p : ι × Icc 0 r => p.2) hr.low (fun p => p.2.2)
      (h.velocity.holder hr.high.le))

namespace Moves

variable (h : Moves R r Φ V)
include h

theorem smooth (ht : t ∈ Icc 0 r) : Smooth R (Φ t) :=
  fun x hx => (h.joint _ ht _ hx).comp (g:=Function.uncurry Φ) x
    (contDiffAt_const.prodMk contDiffAt_id)

theorem isJoint : Joint R r Φ := h.joint

omit [NormedSpace ℝ X] in
theorem pre (hh : Holds α f (disk n R)) :
    Holds α (Function.uncurry (fun t => f ∘ Φ t)) (Icc 0 r ×ˢ disk n R) := by
  obtain ⟨K,hK⟩ := compact_lipschitz (isCompact_Icc.prod (disk_compact n R))
    (f:=Function.uncurry Φ) (fun p hp => (h.joint _ hp.1 _ hp.2).of_le (by simp))
  exact hh.pre hK (fun _ hp => h.maps _ hp.1 hp.2)

theorem delta (hr : RangeCondition R α) (ht : ∀ i, T i ∈ Ioc 0 r)
    (hd : ∀ x ∈ disk n R, DifferentiableAt ℝ f x)
    (hh : Holds α (fderiv ℝ f) (disk n R)) :
    Uniform α (quotient T (fun _ t => f ∘ Φ t)) (disk n R) := by
  let L (s : ℝ) (x : E n) := fderiv ℝ f (Φ s x) (timeD Φ s x)
  have he : Holds α (Function.uncurry L) (Icc 0 r ×ˢ disk n R) :=
    ((h.pre hh).prod (h.isJoint.velocity.holder hr.high.le)).comp
      (g:=fun p => p.1 p.2) hr.low (isCompact_Icc.prod (disk_compact _ _))
        (fun _ _ => contDiffAt_fst.clm_apply contDiffAt_snd)
  refine uniform_quotient (Q:=fun _ => L) ht ?_
    (uniform_slice (T:=fun p : ι × Icc 0 r => p.2) hr.low (fun p => p.2.2) he)
  intro i x hx s hs
  exact (hd _ (h.maps s hs hx)).hasFDerivAt.comp_hasDerivAt s (h.isJoint.time hs hx)

end Moves


end CapillaryLp.DiskSpace

