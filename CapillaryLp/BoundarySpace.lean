import CapillaryLp.ClosedSpaces
import Mathlib.Analysis.Normed.Group.Quotient

/-! # The trace space on the boundary sphere -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

namespace HolderModel

variable (M : HolderModel n R α m ℝ)


def atPoint (x : disk n R) : M.Even →L[ℝ] ℝ :=
  HolderSpace.evalCLM x ∘L M.store ∘L M.evenSpace.subtypeL

def gradAt (x : disk n R) : M.Even →L[ℝ] Form n :=
  HolderSpace.evalCLM x ∘L M.fst ∘L M.evenSpace.subtypeL

def secondAt (x : disk n R) : M.Even →L[ℝ] Bil n :=
  HolderSpace.evalCLM x ∘L M.snd ∘L M.evenSpace.subtypeL

theorem atPoint_apply (x : disk n R) (u : M.Even) : M.atPoint x u = M.function u x := by
  simp [atPoint,function]

theorem gradAt_apply (x : disk n R) (u : M.Even) : M.gradAt x u = M.gradient u x := by
  simp [gradAt,gradient]

theorem secondAt_apply (x : disk n R) (u : M.Even) : M.secondAt x u = M.second u x := by
  simp [secondAt,second]

abbrev Rim (n : ℕ) (R : ℝ) := {x : E n // ‖x‖ = R}

def atRim (x : Rim n R) : M.Even →L[ℝ] ℝ :=
  M.atPoint ⟨x,mem_disk.mpr x.2.le⟩

theorem atRim_apply (x : Rim n R) (u : M.Even) : M.atRim x u = M.function u x :=
  M.atPoint_apply _ _

def vanish : Submodule ℝ M.Even :=
  ⨅ x : Rim n R, LinearMap.ker (M.atRim x).toLinearMap

theorem mem_vanish (u : M.Even) : u ∈ M.vanish ↔ ∀ x : Rim n R, M.atRim x u = 0 := by
  simp [vanish,Submodule.mem_iInf]

instance vanish_closed : IsClosed (M.vanish : Set M.Even) := by
  rw [show (M.vanish : Set M.Even) = ⋂ x : Rim n R, {u | M.atRim x u = 0} by
    ext; simp [mem_vanish]]
  exact isClosed_iInter fun _ => isClosed_eq (M.atRim _).continuous continuous_const

/-- Traces of even functions, equipped with the quotient norm. -/
abbrev Boundary := M.Even ⧸ M.vanish

def trace : M.Even →L[ℝ] M.Boundary := M.vanish.mkQL

def boundaryAt (x : Rim n R) : M.Boundary →L[ℝ] ℝ :=
  M.vanish.liftQL (M.atRim x) (fun u hu => (M.mem_vanish u).mp hu x)

theorem boundaryAt_trace (x : Rim n R) (u : M.Even) :
    M.boundaryAt x (M.trace u) = M.atRim x u := rfl

theorem trace_onto : Function.Surjective M.trace := Submodule.Quotient.mk_surjective _

theorem boundary_ext {f g : M.Boundary}
    (h : ∀ x, M.boundaryAt x f = M.boundaryAt x g) : f = g := by
  obtain ⟨u,rfl⟩ := M.trace_onto f
  obtain ⟨v,rfl⟩ := M.trace_onto g
  apply (Submodule.Quotient.eq M.vanish).mpr
  rw [M.mem_vanish]
  intro x
  rw [map_sub,sub_eq_zero]
  exact h x

theorem boundary_rep (f : M.Boundary) :
    ∃ u : E n → ℝ, Regular R α m u ∧ EvenOn R u ∧ ∀ x : Rim n R, M.boundaryAt x f = u x := by
  obtain ⟨u,rfl⟩ := M.trace_onto f
  exact ⟨M.function u,M.function_reg u,M.parity u,fun x => M.atRim_apply x u⟩

end HolderModel


end CapillaryLp.DiskSpace

