import CapillaryLp.Oscillation
import CapillaryLp.Encode

/-! # Second differences on a segment -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.EK

variable {n N : ℕ} {R r S ρ h l L B M K J δ γ θ : ℝ} {α : ℝ≥0} {x y z a b : E n}
    {u : E n → ℝ} {A : E n → Mat n} {f g : Fin N → E n → ℝ}

def diff (u : E n → ℝ) (a : E n) (h : ℝ) (x : E n) :=
  (u (x + h • a) + u (x + h • (-a)) - 2 * u x) / h^2

theorem diff_cd (hu : ContDiff ℝ 2 u) (a : E n) (h : ℝ) : ContDiff ℝ 2 (diff u a h) := by
  unfold diff
  fun_prop

theorem diff_mean (hu : ContDiff ℝ 2 u) (x a : E n) (hh : 0 < h) :
    ∃ t ∈ Ioo (0:ℝ) h, 2 * diff u a h x =
      D2 u (x + t • a) a a + D2 u (x + t • (-a)) a a := by
  let q := diff u a h x
  let F (t : ℝ) := u (x + t • a) + u (x + t • (-a)) - 2 * u x - t^2 * q
  let G (t : ℝ) := fderiv ℝ u (x+t • a) a + fderiv ℝ u (x+t • (-a)) (-a) - 2*t*q
  let H (t : ℝ) := D2 u (x+t • a) a a + D2 u (x+t • (-a)) (-a) (-a) - 2*q
  have hc (b : E n) (t : ℝ) : HasDerivAt (fun s => u (x+s • b))
      (fderiv ℝ u (x+t • b) b) t :=
    (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (line_deriv x b t)
  have hd (b : E n) (t : ℝ) : HasDerivAt (fun s => fderiv ℝ u (x+s • b) b)
      (D2 u (x+t • b) b b) t :=
    (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp_hasDerivAt t
      ((cd2_diffD hu.contDiffAt).hasFDerivAt.comp_hasDerivAt t (line_deriv x b t))
  have hF (t : ℝ) : HasDerivAt F (G t) t := by
    refine ((((hc a t).add (hc (-a) t)).sub_const (2*u x)).sub
      (((hasDerivAt_id' t).pow 2).mul_const q)).congr_deriv ?_
    simp [G]
  have hG (t : ℝ) : HasDerivAt G (H t) t := by
    refine (((hd a t).add (hd (-a) t)).sub
      (((hasDerivAt_id' t).const_mul 2).mul_const q)).congr_deriv ?_
    simp [H]
  have he : F 0 = F h := by
    simp only [F,q,diff,zero_smul,add_zero]
    field_simp
    ring
  obtain ⟨s,hs,hg⟩ := exists_hasDerivAt_eq_zero (f':=G) hh
    (fun t _ => (hF t).continuousAt.continuousWithinAt) he (fun t _ => hF t)
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_zero (f:=G) (f':=H) hs.1
    (fun t _ => (hG t).continuousAt.continuousWithinAt) (by rw [hg]; simp [G])
    (fun t _ => hG t)
  refine ⟨t,⟨ht.1,ht.2.trans hs.2⟩,?_⟩
  simpa [H,q] using
    (sub_eq_zero.mp ht').symm

theorem diff_D2 (hu : ContDiff ℝ 2 u) (a : E n) (h : ℝ) (x : E n) :
    D2 (diff u a h) x = (h^2)⁻¹ • (D2 u (x+h • a) + D2 u (x+h • (-a)) - (2:ℝ) • D2 u x) := by
  let F (b : E n) := fun z => u (z + h • b)
  have hf (b : E n) : ContDiff ℝ 2 (F b) := hu.comp (contDiff_id.add contDiff_const)
  have hc : ContDiff ℝ 2 ((2:ℝ) • u) := contDiff_const.smul hu
  have he : diff u a h = (h^2)⁻¹ • (F a + F (-a) - (2:ℝ) • u) := by
    ext z
    simp [diff,F,div_eq_inv_mul]
  have hd (b : E n) : D2 (F b) x = D2 u (x + h • b) :=
    DiskSpace.Interior.translated_D2 hu _ _
  have hs : ContDiff ℝ 2 (F a + F (-a)) := (hf a).add (hf (-a))
  have hi : ContDiff ℝ 2 (F a + F (-a) - (2:ℝ) • u) := hs.sub hc
  rw [he,D2_smul hi.contDiffAt,
    DiskSpace.Interior.D2_sub hs.contDiffAt hc.contDiffAt,
    D2_add (hf a).contDiffAt (hf (-a)).contDiffAt,hd,hd,D2_smul hu.contDiffAt]

end CapillaryLp.EK

