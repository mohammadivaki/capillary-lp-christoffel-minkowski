import CapillaryLp.SigmaIso
import CapillaryLp.SigmaVariation

/-! # The linearized problem with both right-hand sides prescribed -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open Matrix HolderModel
open scoped Matrix.Norms.Elementwise

variable {A : E n → DualMat n} {B : E n → ℝ} {k : ℕ}


def diskModel (n : ℕ) (R : ℝ) (α : ℝ≥0) (m : ℕ) := HolderModel.build n R α m ℝ
abbrev EvenHolder (n : ℕ) (R : ℝ) (α : ℝ≥0) (m : ℕ) := (diskModel n R α m).Even
abbrev EvenTrace (n : ℕ) (R : ℝ) (α : ℝ≥0) (m : ℕ) := (diskModel n R α m).Boundary

/-- The order of the interior data is `m` and the domain has order `m+2`. -/
def LinearizedIso (R : ℝ) (k : ℕ) (α : ℝ≥0) (m : ℕ) (u : E n → ℝ) : Prop :=
  ∃ L : EvenHolder n R α (m+2) ≃L[ℝ] EvenHolder n R α m × EvenTrace n R α (m+1),
    ∀ z v, C2 R v → EqOn ((diskModel n R α (m+2)).function z) v (disk n R) →
      (∀ x ∈ disk n R, HasDerivAt
        (fun t : ℝ => sigma k (CapillaryLp.lift (support u + t • v)) x)
        ((diskModel n R α m).function (L z).1 x) 0) ∧
      ∀ x : Rim n R, HasDerivAt
        (fun t : ℝ => fderiv ℝ (support u + t • v) x (mu R x) - R⁻¹ * (support u + t • v) x)
        ((diskModel n R α (m+1)).boundaryAt x (L z).2) 0

theorem Background.isomorphism (h : Background R k u) (hr : RangeCondition R α)
    (hi : HomogeneousIso R α m (sigmaOperator k u)) : LinearizedIso R k α m u := by
  have hh := hi.full hr (sigmaOperator_data hr.pos h.smooth h.even k)
  obtain ⟨L,hL⟩ := hh.spherical (diskModel n R α (m+2)) (diskModel n R α m)
    (diskModel n R α (m+1)) hr
  refine ⟨L,fun z v hv he => ?_⟩
  obtain ⟨hf,hg⟩ := hL z v hv he
  constructor
  · intro x hx
    have hc := spherical_variation h.high.le (support_cd2 (h.cap.reg _ hx)) (hv _ hx)
    rwa [lift_support,hf hx] at hc
  intro x
  have hx := mem_disk.mpr x.2.le
  have hc := conormal_variation hr.pos (cd2_diff (support_cd2 (h.cap.reg _ hx))) (hv.diff hx)
  rwa [hg x] at hc

theorem lemma_6_1_second (h : Background R k u) (hr : RangeCondition R α) :
    LinearizedIso R k α 0 u := h.isomorphism hr (h.hom_second hr)


end CapillaryLp.DiskSpace

