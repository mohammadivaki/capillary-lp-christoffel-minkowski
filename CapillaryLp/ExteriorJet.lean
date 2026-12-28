import CapillaryLp.Inversion
import TauCeti.Analysis.Calculus.Bilinear

/-! # The first and second derivatives after inversion -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

def gap (u : E n → ℝ) (G : E n → Form n) (x : E n) := u x - G x x
def vOut (R : ℝ) (u : E n → ℝ) (x : E n) := q R x * u (invPt R x)
def gOut (R : ℝ) (u : E n → ℝ) (G : E n → Form n) (x : E n) :=
  G (invPt R x) + gap u G (invPt R x) • J n R x
def bOut (R : ℝ) (u : E n → ℝ) (G : E n → Form n) (B : E n → Bil n) (x : E n) :=
  (q R x)⁻¹ • (B (invPt R x)).bilinearComp (mirror x) (mirror x) +
    gap u G (invPt R x) • J n R

variable {u : E n → ℝ} {G : E n → Form n} {B : E n → Bil n}

theorem JetOn.gap_deriv (h : JetOn R u G B) (hx : x ∈ disk n R) :
    HasFDerivWithinAt (gap u G) (-(B x).flip x) (disk n R) x := by
  have hd := (h.first _ hx).sub ((h.second _ hx).clm_apply
    (hasFDerivWithinAt_id (𝕜:=ℝ) x (disk n R)))
  convert! hd using 1
  ext a
  simp

theorem JetOn.first_out (h : JetOn R u G B) (hR : 0 < R) (hx : x ∈ outer n R) :
    HasFDerivWithinAt (vOut R u) (gOut R u G x) (outer n R) x := by
  have hn := outer_ne hR hx
  have hi := (invPt_deriv hR hn).hasFDerivWithinAt (s:=outer n R)
  have hd := (h.first _ (invPt_mem hR hx)).comp x hi (invPt_mem hR)
  have he := ((q_deriv R x).hasFDerivWithinAt).mul hd
  convert! he using 1
  ext a
  simp [gOut,mirror_eq hR,gap]
  have hp := q_pos hR hn
  field_simp
  ring

theorem JetOn.second_out (h : JetOn R u G B) (hR : 0 < R) (hx : x ∈ outer n R) :
    HasFDerivWithinAt (gOut R u G) (bOut R u G B x) (outer n R) x := by
  have hn := outer_ne hR hx
  have hi := (invPt_deriv hR hn).hasFDerivWithinAt (s:=outer n R)
  have hd := (h.second _ (invPt_mem hR hx)).comp x hi (invPt_mem hR)
  have hg := (h.gap_deriv (invPt_mem hR hx)).comp x hi (invPt_mem hR)
  have he := hd.add (hg.smul (J n R).hasFDerivAt.hasFDerivWithinAt)
  convert! he using 1
  ext a b
  simp [bOut,mirror_eq hR]
  ring

theorem JetOn.cont_out (h : JetOn R u G B) (hR : 0 < R) :
    ContinuousOn (bOut R u G B) (outer n R) := by
  have hi : ContinuousOn (invPt R) (outer n R) := fun _ hx =>
    (invPt_deriv hR (outer_ne hR hx)).continuousAt.continuousWithinAt
  have hg : ContinuousOn (gap u G) (disk n R) :=
    fun _ hx => (h.gap_deriv hx).continuousWithinAt
  have hm : ContinuousOn mirror (outer n R) :=
    fun _ hx => (mirror_cd (m:=1) (outer_ne hR hx)).continuousAt.continuousWithinAt
  have hq := (q_cd (m:=1) R n).continuous.continuousOn.inv₀
    (s:=outer n R) (fun _ hx => (q_pos hR (outer_ne hR hx)).ne')
  have hb := ContinuousLinearMap.continuous_bilinearComp.comp_continuousOn
    ((h.cont.comp hi (invPt_mem hR)).prodMk (hm.prodMk hm))
  exact (hq.smul hb).add ((hg.comp hi (invPt_mem hR)).smul continuousOn_const)

end CapillaryLp.DiskSpace

