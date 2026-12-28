import CapillaryLp.LLNKernelGain
import CapillaryLp.LLNSphereUniform

/-! # The shifted equation for the oblique derivative on the sphere -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open HolderModel

variable {ι : Type} {n m : ℕ} {R : ℝ} {α : ℝ≥0}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Kernel

variable {s p : ℕ → ℝ} {d : ℝ} {U Y G : ℕ → E n → ℝ} {A : ℕ → E n → DualMat n}

def robin (d : ℝ) (u : E n → ℝ) (x : E n) := fderiv ℝ u x (d • x) + u x

def source (R d : ℝ) (u : E n → ℝ) (x : E n) :=
  (2*d+1) * tangentialLap R u x + d * (((n:ℝ)-1)/R) * fderiv ℝ u x (outward R x)

theorem robin_c3 {u : E n → ℝ} (hu : C4 R u) (d : ℝ) : C3 R (robin d u) :=
  fun x hx => (((hu _ hx).fderiv_right (m:=3) (by norm_num)).clm_apply
    (contDiffAt_id.const_smul d)).add ((hu _ hx).of_le (by norm_num))

theorem robin_equation {u : E n → ℝ} {x : E n} {t : ℝ}
    (hR : 0 < R) (hu : C4 R u) (hx : ‖x‖ = R)
    (he : P₃ R (fun y => d • y) t u x = 0) :
    tangentialLap R (robin d u) x - t * robin d u x = source R d u x := by
  have ha := boundary_cancellation hR hu.c3 hx d (-1) 1
  have hb : (fun y => fderiv ℝ u y (d • y) - -1 * u y) = robin d u := by
    funext y
    simp [robin]
  rw [hb,T,P₃] at ha
  unfold P₃ at he
  unfold source
  unfold robin at *
  linarith

theorem uniform_source (hr : RangeCondition R α)
    (hu : ∀ i, C2 R (U i)) (hU : UniformRegular R α 2 U) (d : ℝ) :
    UniformRegular R α 0 (fun i => source R d (U i)) := by
  have Hν := uniform_outward (n:=n) (ι:=ℕ) hr 0
  have Hd := ((uniform_D hr hu hU).down.prod Hν).post
    (P:=fun z : Form n × E n => z.1 z.2) (by fun_prop)
  have Hn := ((uniform_D2 hr hu hU).prod Hν).post
    (P:=fun z : Bil n × E n => z.1 z.2 z.2) (by fun_prop)
  exact ((uniform_lap hr hu hU).prod (Hn.prod Hd)).post (P:=fun z : ℝ × ℝ × ℝ =>
    (2*d+1) * (z.1 - z.2.1 - ((n:ℝ)-1)/R * z.2.2) + d * (((n:ℝ)-1)/R) * z.2.2) (by fun_prop)

theorem robin_bound (hr : RangeCondition R α) (hs : ∀ i, 1 ≤ s i)
    (hu : ∀ i, C4 R (U i)) (hU : UniformRegular R α 2 U)
    (he : ∀ i x, ‖x‖ = R → P₃ R (fun y => d • y) (s i ^ 2) (U i) x = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ i x, ‖x‖ = R → s i * ‖fderiv ℝ (U i) x (d • x) + U i x‖ ≤ B := by
  obtain ⟨_,K,hK⟩ := uniform_resolvent hr (fun i => (robin_c3 (hu i) d).c2)
    (uniform_source hr (fun i => (hu i).c3.c2) hU d).uniform
    (fun i x hx => robin_equation hr.pos (hu i) hx (he i x hx))
  refine ⟨K+1,by positivity,fun i x hx => ?_⟩
  have hh := (hK i).2 x (mem_sphere_zero_iff_norm.mpr hx)
  dsimp only at hh
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)] at hh
  exact (mul_le_mul_of_nonneg_right (show s i ≤ s i^2 by nlinarith [hs i]) (norm_nonneg _)).trans
    (hh.trans (by linarith))

theorem power_down (h : ∀ i, 1 ≤ p i)
    (hU : UniformRegular R α 2 (fun i => p i ^ 5 • U i)) :
    UniformRegular R α 2 (fun i => p i • U i) := by
  have hh (i : ℕ) : |(p i ^ 4)⁻¹| ≤ 1 := by
    have := one_pos.trans_le (h i)
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (h i))
  refine (reg_scale hU hh).congr fun i x _ => ?_
  have := one_pos.trans_le (h i)
  simp only [Pi.smul_apply,smul_smul]
  rw [show (p i ^ 4)⁻¹ * p i ^ 5 = p i by field_simp]

theorem P_smul {u : E n → ℝ} {x : E n} (hu : ContDiffAt ℝ 4 u x)
    (R : ℝ) (A : E n → DualMat n) (β : E n → E n) (t c : ℝ) :
    P R A β t (c • u) x = c • P R A β t u x := by
  have hz : P R A β t 0 x = 0 := by
    simpa only [neg_one_smul,add_neg_cancel] using P_linear hu hu R A β t (-1)
  simpa only [zero_add,hz] using P_linear
    (show ContDiffAt ℝ 4 (0:E n → ℝ) x from contDiffAt_const) hu R A β t c

theorem robin_gain (hn : 0 < n) (hr : RangeCondition R α)
    (hs : ∀ i, 1 ≤ s i) (hu : ∀ i, C4 R (U i))
    (hU : UniformRegular R α 2 (fun i => p i • U i))
    (he : ∀ i x, ‖x‖ = R → P₃ R (fun y => d • y) (s i ^ 2) (U i) x = 0) :
    ∃ G, UniformRegular R α 2 G ∧
      ∀ i x, ‖x‖ = R → fderiv ℝ (p i • U i) x (d • x) + (p i • U i) x = G i x := by
  let V := fun i => p i • U i
  have hv (i : ℕ) : C4 R (V i) := fun x hx => contDiffAt_const.smul (hu i x hx)
  have he' (i : ℕ) (x : E n) (hx : ‖x‖ = R) :
      tangentialLap R (robin d (V i)) x - s i ^ 2 * robin d (V i) x =
        source R d (V i) x := by
    apply robin_equation hr.pos (hv i) hx
    have hh := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2)
      (P_smul (hu i _ (mem_disk.mpr hx.le)) R 0 (fun y => d • y) (s i ^ 2) (p i))
    simpa only [P,Prod.smul_mk,he i x hx,smul_zero] using hh
  obtain ⟨G,hG,hg⟩ := sphere_resolvent_estimate hn hr hs (fun i => robin_c3 (hv i) d)
    (uniform_source hr (fun i => (hv i).c3.c2) hU d) he'
  exact ⟨G,hG,fun i x hx => (hg i x hx).symm⟩

end Kernel

end CapillaryLp.DiskSpace.LLN
