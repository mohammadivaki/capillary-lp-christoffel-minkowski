import CapillaryLp.AdaptedFrame
import CapillaryLp.RankTensor
import CapillaryLp.MixedCross

/-! # An adapted orthonormal frame for the tensor of radii on the boundary -/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.RankEquation

variable {n k : ℕ} {R d : ℝ} {u f : E n → ℝ} {x : E n}

theorem adapted_frame (h : RankEquation R k d f u) (hx : ‖x‖ = R) :
    Nonempty (RimFrame u x) :=
  robin_frame h.radius h.reg.c3.c2 h.convex.robin hx

theorem RimFrame.principal (B : RimFrame u x) (h : RankEquation R k d f u)
    (hx : ‖x‖ = R) (i : Option (TangentIndex x)) :
    ∃ r : ℝ, act (Hess u x) (B.dir R i) = r • act (Hess w x) (B.dir R i) :=
  B.robin_principal h.radius h.reg.c3.c2 h.convex.robin hx i

end CapillaryLp.RankEquation
