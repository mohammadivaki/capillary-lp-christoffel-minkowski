import CapillaryLp.LLNFormulaLinear
import CapillaryLp.LLNFormulaBoundary
import CapillaryLp.LLNChartDerivative
import CapillaryLp.FrozenOperator

/-! # Uniform bounds for the remainder on the stereographic boundary -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

open CapillaryLp.Wide

variable {ι : Type} {α : ℝ≥0} {θ : ℝ} {U : ι → E n → ℝ}

def boundaryRemainder (R d c N : ℝ) (u : E n → ℝ) (x : E n) :=
  (2*d-c) * tangentialLap R u x +
    d * (((n:ℝ)-1)/R + (N-1)*R) * fderiv ℝ u x (outward R x) + (N+c) * u x

theorem uniform_boundaryRemainder (hR : 0 < R) (hu : ∀ i, C2 R (U i))
    (H : UniformRegular R α 4 U) (d c N : ℝ) :
    UniformRegular R 1 1 (fun i => boundaryRemainder R d c N (U i)) := by
  have H₀ : UniformRegular R 1 3 U := H.lip
  have H₁ : UniformRegular R 1 2 (fun i => fderiv ℝ (U i)) :=
    H₀.diff hR (fun i _ hx => (hu i).diff hx)
  have H₂ : UniformRegular R 1 1 (fun i => D2 (U i)) :=
    H₁.diff hR (fun i _ hx => (hu i).diffD hx)
  have Hν : UniformRegular R 1 1 (fun _ : ι => outward (n:=n) R) :=
    UniformRegular.smooth (fun _ _ => contDiffAt_id.const_smul _) _
  have H₃ : UniformRegular R 1 1 (fun i => lap (U i)) := H₂.linear (traceForm n)
  have Hd := (H₁.down.prod Hν).post
    (P:=fun z : Form n × E n => z.1 z.2) (by fun_prop)
  have Hn := (H₂.prod Hν).post
    (P:=fun z : Bil n × E n => z.1 z.2 z.2) (by fun_prop)
  exact (H₃.prod (Hn.prod (Hd.prod H₀.down.down))).post
    (P:=fun z : ℝ × ℝ × ℝ × ℝ =>
      (2*d-c) * (z.1 - z.2.1 - ((n:ℝ)-1)/R * z.2.2.1) +
        d * (((n:ℝ)-1)/R + (N-1)*R) * z.2.2.1 + (N+c) * z.2.2.2) (by fun_prop)

theorem uniform_boundary_cancellation (hθ : Acute θ) (hu : ∀ i, C4 (radius θ) (U i))
    (H : UniformRegular (radius θ) α 4 U) (N : ℝ) :
    ∃ V : ι → E n → ℝ, UniformRegular (radius θ) 1 1 V ∧
      ∀ i z, ‖z‖ = radius θ → V i z =
        T (radius θ) (fun x => fderiv ℝ (U i) x (stereoOblique θ x) - Real.cot θ * U i x) z -
          P₃ (radius θ) (stereoOblique θ) N (U i) z := by
  have hr := radius_pos (of_acute hθ)
  exact ⟨_,uniform_boundaryRemainder hr (fun i => (hu i).c3.c2) H
    (Real.sin θ)⁻¹ (Real.cot θ) N,
    fun i _ hz => (cap_boundary_cancellation hr (hu i).c3 hz θ N).symm⟩

end CapillaryLp.DiskSpace.LLN
