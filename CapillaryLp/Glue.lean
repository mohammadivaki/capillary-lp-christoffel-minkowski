import CapillaryLp.ExteriorJet

/-! # Gluing along the sphere -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {Y : Type*}

def glue (R : ℝ) (f g : E n → Y) (x : E n) := if ‖x‖ ≤ R then f x else g x

theorem glue_in {f g : E n → Y} : EqOn (glue R f g) f (disk n R) :=
  fun _ hx => ite_eq_left (mem_disk.mp hx)

theorem glue_out {f g : E n → Y} (he : ∀ x, ‖x‖ = R → g x = f x) :
    EqOn (glue R f g) g (outer n R) := by
  intro x hx
  rcases eq_or_lt_of_le (show R ≤ ‖x‖ from hx) with h|h
  · rw [glue_in (mem_disk.mpr h.ge),he x h.symm]
  · exact ite_eq_right h.not_ge

theorem cover (n : ℕ) (R : ℝ) : disk n R ∪ outer n R = univ := by
  ext x
  simp only [mem_union,mem_disk,outer,mem_ofPred,mem_univ,iff_true]
  exact le_total _ _

variable [NormedAddCommGroup Y]

theorem glue_cont {f g : E n → Y} (hf : ContinuousOn f (disk n R))
    (hg : ContinuousOn g (outer n R)) (he : ∀ x, ‖x‖ = R → g x = f x) :
    Continuous (glue R f g) := by
  rw [← continuousOn_univ,← cover n R]
  exact (hf.congr glue_in).union_of_isClosed (hg.congr (glue_out he))
    (disk_compact n R).isClosed (outer_closed n R)

theorem glue_deriv [NormedSpace ℝ Y] {f g : E n → Y} {F G : E n → E n →L[ℝ] Y}
    (hf : ∀ x ∈ disk n R, HasFDerivWithinAt f (F x) (disk n R) x)
    (hg : ∀ x ∈ outer n R, HasFDerivWithinAt g (G x) (outer n R) x)
    (he : ∀ x, ‖x‖ = R → g x = f x) (hd : ∀ x, ‖x‖ = R → G x = F x) (x : E n) :
    HasFDerivAt (glue R f g) (glue R F G x) x := by
  have ha (hx : x ∈ disk n R) :
      HasFDerivWithinAt (glue R f g) (glue R F G x) (disk n R) x := by
    rw [glue_in hx]
    exact (hf _ hx).congr glue_in (glue_in hx)
  have hb (hx : x ∈ outer n R) :
      HasFDerivWithinAt (glue R f g) (glue R F G x) (outer n R) x := by
    rw [glue_out hd hx]
    exact (hg _ hx).congr (glue_out he) (glue_out he hx)
  rcases lt_trichotomy ‖x‖ R with h|h|h
  · exact (ha (mem_disk.mpr h.le)).hasFDerivAt
      (closedBall_mem_nhds_of_mem (by simpa using h))
  · exact ((ha (mem_disk.mpr h.le)).union (hb h.ge)).hasFDerivAt (by rw [cover]; exact univ_mem)
  · exact (hb h.le).hasFDerivAt
      ((continuous_norm.continuousAt (x:=x)).eventually (lt_mem_nhds h) |>.mono fun _ hz => le_of_lt hz)

variable {u : E n → ℝ} {G : E n → Form n} {B : E n → Bil n}

theorem JetOn.radial (h : JetOn R u G B) (hR : 0 < R) (hx : ‖x‖ = R) (a : E n) :
    B x a x = (⟪x,a⟫ / ‖x‖^2) * B x x x := by
  have hn := norm_pos_iff.mpr (outer_ne hR (show x ∈ outer n R from hx.ge))
  have ha : ⟪x,a - (⟪x,a⟫ / ‖x‖^2) • x⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (by positivity),sub_self]
  simpa [sub_eq_zero] using h.cross hR hx ha

theorem JetOn.mirror (h : JetOn R u G B) (hR : 0 < R) (hx : ‖x‖ = R) (a b : E n) :
    B x (mirror x a) (mirror x b) = B x a b := by
  simp [mirror_apply]
  rw [h.symm hR (mem_disk.mpr hx.le) x b,h.radial hR hx a,h.radial hR hx b]
  ring

theorem vOut_rim (u : E n → ℝ) (hR : 0 < R) (x : E n) (hx : ‖x‖ = R) :
    vOut R u x = u x := by simp [vOut,q_one hR hx,invPt_rim hR hx]

theorem JetOn.gOut_rim (h : JetOn R u G B) (hR : 0 < R) (x : E n) (hx : ‖x‖ = R) :
    gOut R u G x = G x := by simp [gOut,invPt_rim hR hx,gap,h.robin x hx]

theorem JetOn.bOut_rim (h : JetOn R u G B) (hR : 0 < R) (x : E n) (hx : ‖x‖ = R) :
    bOut R u G B x = B x := by
  ext a b
  simp [bOut,q_one hR hx,invPt_rim hR hx,gap,h.robin x hx,h.mirror hR hx]

end CapillaryLp.DiskSpace

