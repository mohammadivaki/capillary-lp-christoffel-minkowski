import CapillaryLp.LLNOperators
import CapillaryLp.LLNFormulaMaximum
import CapillaryLp.LLNCoefficient

/-! # The classical boundary problems used in the degree construction

The data in the following statements have no parity restriction. Boundary
data are restrictions of functions on the closed ball.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel
open scoped Matrix.Norms.Elementwise

namespace LLN

variable {B : HolderModel n R α m ℝ} {M : HolderModel n R α 4 ℝ}
    {N : HolderModel n R α 2 ℝ} {H : HolderModel n R α 3 ℝ}
    {G : HolderModel n R α 0 ℝ} {L : HolderModel n R α 1 ℝ}
    {d t : ℝ} {A : E n → DualMat n} {β : E n → E n}

def RobinSolvable (n : ℕ) (R : ℝ) (α : ℝ≥0) : Prop :=
  ∀ f g : E n → ℝ, Regular R α 0 f → Regular R α 1 g →
    ∃ u, Regular R α 2 u ∧ C2 R u ∧ EqOn (S₁ u) f (disk n R) ∧
      ∀ z, ‖z‖ = R → S₂ R u z = g z

def SurfaceSolvable (n : ℕ) (R : ℝ) (α : ℝ≥0) : Prop :=
  ∀ f : E n → ℝ, Regular R α 1 f →
    ∃ u : E n → ℝ, Regular R α 3 u ∧ C3 R u ∧ ∀ z, ‖z‖ = R → T R u z = f z

def SameData (R : ℝ) (F G : E n → ℝ × ℝ × ℝ) : Prop :=
  (∀ x ∈ disk n R, (F x).1 = (G x).1) ∧ ∀ x, ‖x‖ = R → (F x).2 = (G x).2

structure FourthSolvable (R : ℝ) (α : ℝ≥0) (A : E n → DualMat n) (β : E n → E n)
    (t : ℝ) : Prop where
  onto : ∀ f g h : E n → ℝ, Regular R α 0 f → Regular R α 1 g → Regular R α 1 h →
    ∃ u, Regular R α 4 u ∧ C4 R u ∧ SameData R (P R A β t u) (fun x => (f x,g x,h x))
  unique : ∀ u v, Regular R α 4 u → Regular R α 4 v → C4 R u → C4 R v →
    SameData R (P R A β t u) (P R A β t v) → EqOn u v (disk n R)

/-- LLN17, Theorem 2, restricted to balls and a smooth radial oblique field.
The threshold is uniform on bounded sets of coefficients in C¹˒ᵅ. -/
def ShiftTheorem (n : ℕ) (R : ℝ) (α : ℝ≥0) : Prop :=
  ∀ d : ℝ, let β : E n → E n := fun x => d • x
    Smooth R β → ∀ b : ℝ, 0 < b →
    (∀ x, ‖x‖ = R → b ≤ ⟪β x,outward R x⟫) →
    ∀ l L B : ℝ, 0 < l → l ≤ L → ∃ t₀ > (0:ℝ), ∀ t ≥ t₀, ∀ a : Coeff n R α,
    ‖a‖ ≤ B → (∀ z ∈ disk n R, EllipticBounds l L (coeff a z)) →
    FourthSolvable R α (coeff a) β t

theorem rep_regular (hr : RangeCondition R α) (s : B.Even) :
    Regular R α m (rep B hr s) := (B.function_reg s).congr (rep_eq hr s)

theorem reflect_c4 (hu : C4 R u) : C4 R (reflect u) :=
  fun x hx => (hu (-x) (by simpa using hx)).comp x contDiffAt_id.neg

theorem reflect_regular (hr : RangeCondition R α) (hu : Regular R α m u) :
    Regular R α m (reflect u) :=
  ((UniformRegular.fixed (ι:=Unit) hu hr.low).negative).regular ()

theorem J_inj (hr : RangeCondition R α) (hn : 0 < n)
    {D : Input N H →L[ℝ] Output G L} (hD : IsJ D) : Function.Injective D := by
  rintro ⟨y,h⟩ ⟨y',h'⟩ e
  obtain ⟨v,rfl⟩ := H.trace_onto h
  obtain ⟨v',rfl⟩ := H.trace_onto h'
  have he := J_injective hn hr.pos (rep2 hr y) (rep2 hr y') (rep3 hr v).c2 (rep3 hr v').c2
  obtain ⟨hf,hg⟩ := he (fun z hz => ((hD.first y (H.trace v) _ (rep2 hr y)
    (rep_eq hr y) hz).symm.trans (by rw [e]; exact hD.first _ _ _ (rep2 hr y') (rep_eq hr y') hz)))
    (fun z hz => Prod.ext
      ((hD.second y (H.trace v) _ (rep2 hr y) (rep_eq hr y) ⟨z,hz⟩).symm.trans
        (by rw [e]; exact hD.second _ _ _ (rep2 hr y') (rep_eq hr y') _))
      ((hD.third y (H.trace v) _ (rep3 hr v).c2 (trace_rep hr v) ⟨z,hz⟩).symm.trans
        (by rw [e]; exact hD.third _ _ _ (rep3 hr v').c2 (trace_rep hr v') _)))
  exact Prod.ext (N.ext_even hr.pos ((rep_eq hr y).trans (hf.trans (rep_eq hr y').symm)))
    (H.boundary_ext fun z => (trace_rep hr v z).trans ((hg _ z.2).trans (trace_rep hr v' z).symm))

end LLN

end CapillaryLp.DiskSpace
