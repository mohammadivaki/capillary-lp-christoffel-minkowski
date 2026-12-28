import CapillaryLp.Parity
import CapillaryLp.MdDeriv
import CapillaryLp.Area

/-! # The mixed curvature operator on the Hölder space -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

abbrev Parameters (n : ℕ) (R : ℝ) (α : ℝ≥0) := ℝ × Solution n R α
abbrev Argument (n : ℕ) (R : ℝ) (α : ℝ≥0) := Parameters n R α × Solution n R α
abbrev Entries (n : ℕ) := (ℝ × Bil n) × Fields n

def collectL : Argument n R α →L[ℝ] H n R α (Entries n) :=
  HolderSpace.prodMkL ∘L
    (((HolderSpace.prodMkL ∘L ((HolderSpace.constL ∘L ContinuousLinearMap.fst ℝ _ _).prod
      (hess ∘L ContinuousLinearMap.snd ℝ _ _))) ∘L ContinuousLinearMap.fst ℝ _ _).prod
      ((space n R α).subtypeL ∘L ContinuousLinearMap.snd ℝ _ _))

def densityF (k : ℕ) (d : Entries n) :=
  d.2.1 ^ (-d.1.1) * md k (matOf n d.2.2.2) (matOf n d.1.2)

def curvature (k : ℕ) (z : Argument n R α) : Target n R α :=
  project (post (densityF k) (collectL z))

def density (k : ℕ) (z : Argument n R α) (x : E n) :=
  lift z.2 x ^ (-z.1.1) * mixedHess k (lift z.2) (lift z.1.2) x

def Pos (u : Solution n R α) := Positive R (lift u)

variable {k : ℕ} {a : ℝ} {w₀ u v : Solution n R α} {z : Argument n R α}

theorem collectL_apply (z : Argument n R α) (p : disk n R) :
    collectL z p = ((z.1.1,(z.1.2.val p).2.2),z.2.val p) := by
  simp [collectL]

theorem densityF_apply (hR : 0 < R) (k : ℕ) (z : Argument n R α) (p : disk n R) :
    densityF k (collectL z p) = density k z p := by
  have hm (u : E n → ℝ) (x : E n) : matOf n (D2 u x) = Hess u x := by
    ext i j
    rw [Hess_apply]
    rfl
  simp [densityF,collectL_apply,jet_at hR,density,mixedHess,hm]

theorem density_even (hR : 0 < R) (k : ℕ) (z : Argument n R α) : EvenOn R (density k z) := by
  intro x hx
  simp only [density,mixedHess,lift_even z.2 x hx,
    hess_even hR (lift_c2 hR z.2) (lift_even z.2) hx,
    hess_even hR (lift_c2 hR z.1.2) (lift_even z.1.2) hx]

theorem densityF_cd (k : ℕ) {z : Entries n} (hz : 0 < z.2.1) :
    ContDiffAt ℝ ∞ (densityF k) z :=
  (contDiffAt_snd.fst.rpow contDiffAt_fst.fst.neg hz.ne').mul
    (md_cd ((matOf n).contDiff.contDiffAt.comp z contDiffAt_snd.snd.snd)
      ((matOf n).contDiff.contDiffAt.comp z contDiffAt_fst.snd) k)

theorem densityF_near (k : ℕ) (h : Pos z.2) (p : disk n R) :
    SmoothNear (densityF k) (collectL z p) := by
  have hp : 0 < (collectL z p).2.1 := by
    rw [collectL_apply]
    have he := h p p.2
    rw [lift_in _ p.2,raw_coe] at he
    exact he
  exact ((continuous_snd.fst.continuousAt).eventually (lt_mem_nhds hp)).mono fun _ hz =>
    densityF_cd k hz

theorem curvature_cd (k : ℕ) (h : Pos z.2) : ContDiffAt ℝ ∞ (curvature k) z :=
  project.contDiff.contDiffAt.comp z
    ((post_smooth (densityF_near (z:=z) k h)).1.comp z collectL.contDiff.contDiffAt)

theorem curvature_near (hR : 0 < R) (k : ℕ) (h : Pos z.2) :
    ∀ᶠ y in 𝓝 z, ∀ p : disk n R, (curvature k y).val p = density k y p := by
  have he := collectL.continuous.continuousAt.eventually (post_smooth (densityF_near (z:=z) k h)).2
  filter_upwards [he] with y hy
  exact project_eq (fun p => (hy p).trans (densityF_apply hR k y p)) (density_even hR k y)

theorem curvature_apply (hR : 0 < R) (k : ℕ) (h : Pos z.2) (p : disk n R) :
    (curvature k z).val p = density k z p :=
  (curvature_near hR k h).self_of_nhds p

end CapillaryLp.DiskSpace

