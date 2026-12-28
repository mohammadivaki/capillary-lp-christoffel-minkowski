import CapillaryLp.LLNKernelScale
import CapillaryLp.LLNFormulaMaximum

/-! # A comparison function for the Neumann problem with a parameter -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open HolderModel

variable {ι : Type} {n m : ℕ} {R : ℝ} {α : ℝ≥0}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Kernel

variable {F : ι → E n → X} {s a b c : ι → ℝ}
    {U Y G : ι → E n → ℝ} {A : ι → E n → DualMat n}


variable {x : E n}

private def barrier (R a : ℝ) (x : E n) := Real.exp (a * (quad x - R^2 / 2))

private theorem barrier_c2 (n : ℕ) (R a : ℝ) : ContDiff ℝ 2 (barrier (n:=n) R a) :=
  (contDiff_const.mul (((quad_smooth n).of_le (by simp)).sub contDiff_const)).exp

private theorem barrier_D (R a : ℝ) (x : E n) :
    fderiv ℝ (barrier R a) x = barrier R a x • (a • fderiv ℝ quad x) := by
  have hd := ((cd2_diff (quad_cd2 x)).hasFDerivAt.sub_const (R^2 / 2)).const_mul a
  exact hd.exp.fderiv

private theorem barrier_lap (R a : ℝ) (x : E n) :
    lap (barrier R a) x = barrier R a x * (a^2 * ‖x‖^2 + a * n) := by
  have hd := (barrier_c2 n R a).differentiable (by simp) x
  have hq := (quad_cd2 x).fderiv_right (m:=1) (by norm_num) |>.differentiableAt one_ne_zero
  have hh (i : Fin n) : D2 (barrier R a) x (e i) (e i) =
      barrier R a x * (a^2 * (x i)^2 + a) := by
    have he := (hd.hasFDerivAt.smul (hq.hasFDerivAt.const_smul a)).fderiv
    have hi : fderiv ℝ (barrier (n:=n) R a) =
        (barrier (n:=n) R a) • (fun y : E n => a • fderiv ℝ quad y) :=
      funext fun y => barrier_D R a y
    unfold D2
    erw [hi,he]
    change barrier R a x * (a * D2 quad x (e i) (e i)) +
      fderiv ℝ (barrier R a) x (e i) * (a * fderiv ℝ quad x (e i)) = _
    rw [barrier_D,quad_D2]
    have hv : fderiv ℝ quad x (e i) = x i := by
      rw [← inner_gradient_left,quad_grad]
      simp [e]
    have hu : ⟪e i,e i⟫ = (1:ℝ) := by simp [e]
    rw [hu]
    change barrier R a x * (a * 1) + (barrier R a x * (a * fderiv ℝ quad x (e i))) * _ = _
    rw [hv]
    ring
  simp only [lap,hh,← Finset.mul_sum,Finset.sum_add_distrib,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

private theorem barrier_le {a : ℝ} (ha : 0 < a) (hx : x ∈ disk n R) :
    barrier R a x ≤ 1 := by
  rw [barrier,Real.exp_le_one_iff]
  apply mul_nonpos_of_nonneg_of_nonpos ha.le
  rw [quad,real_inner_self_eq_norm_sq]
  nlinarith [mem_disk.mp hx,norm_nonneg x]

private theorem barrier_normal (a : ℝ) (hR : 0 < R) (hx : ‖x‖ = R) :
    fderiv ℝ (barrier R a) x (outward R x) = a * R := by
  have he : barrier R a x = 1 := by
    rw [barrier,quad,real_inner_self_eq_norm_sq,hx,show (1/2:ℝ) * R ^ 2 - R ^ 2 / 2 = 0 by ring,
      mul_zero,Real.exp_zero]
  rw [barrier_D,he,one_smul,outward,map_smul]
  change R⁻¹ * (a * fderiv ℝ quad x x) = _
  rw [← inner_gradient_left,quad_grad,id_eq,real_inner_self_eq_norm_sq,hx]
  field_simp

private theorem barrier_shift {c s : ℝ} (hc : 0 < c) (hle : c ≤ 1) (hs : 1 ≤ s)
    (ht : c * (R^2 + n) ≤ 1) (hx : x ∈ disk n R) :
    lap (barrier R (c*s)) x ≤ s^2 * barrier R (c*s) x := by
  rw [barrier_lap,mul_comm (s^2)]
  have hs' := one_pos.trans_le hs
  have hc' : c^2 ≤ c := by nlinarith
  have hr : ‖x‖^2 ≤ R^2 := by gcongr; exact mem_disk.mp hx
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  calc
    _ = c^2 * ‖x‖^2 * s^2 + c * n * s := by ring
    _ ≤ c * R^2 * s^2 + c * n * s^2 := by gcongr; nlinarith
    _ = c * (R^2 + n) * s^2 := by ring
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) ht

private theorem neumann_lower {u : E n → ℝ} {a s Q B : ℝ}
    (hR : 0 < R) (hu : C2 R u) (ha : 0 < a) (hs : 0 < s) (hB : 0 < B)
    (hbar : ∀ x ∈ disk n R, lap (barrier R a) x ≤ s^2 * barrier R a x)
    (hi : ∀ x ∈ disk n R, lap u x - s^2 * u x ≤ Q)
    (hb : ∀ x, ‖x‖ = R → -B * (a*R) < fderiv ℝ u x (outward R x))
    (hx : x ∈ disk n R) : -(Q / s^2 + B) ≤ u x := by
  let v : E n → ℝ := u + B • barrier R a
  have hv : C2 R v := fun z hz => (hu _ hz).add
    (contDiffAt_const.smul (barrier_c2 n R a).contDiffAt)
  obtain ⟨z,hz,hmin⟩ := (disk_compact n R).exists_isMinOn ⟨x,hx⟩ hv.cont
  have he : ‖z‖ ≠ R := by
    intro he
    have hh := min_radial_nonpos (hv.diff hz) hz (fun _ hw => hmin hw)
    have hd : fderiv ℝ v z (outward R z) ≤ 0 := by
      rw [outward,map_smul,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hh
    unfold v at hd
    rw [D_linear_comb (hu _ hz) (barrier_c2 n R a).contDiffAt] at hd
    change fderiv ℝ u z (outward R z) + B * fderiv ℝ (barrier R a) z (outward R z) ≤ 0 at hd
    rw [barrier_normal _ hR he] at hd
    linarith only [hd,hb z he]
  have hd := min_stationary hR (hv.diff hz) hz (fun _ hw => hmin hw) (fun h => (he h).elim)
  have hl : 0 ≤ lap v z := Finset.sum_nonneg fun i _ =>
    min_second hR (hv _ hz) hz hd (fun _ hw => hmin hw) (e i)
  have h₀ : -(Q/s^2) ≤ v z := by
    rw [neg_le,le_div_iff₀ (by positivity : 0 < s^2)]
    unfold v at hl ⊢
    rw [lap_linear_comb (hu _ hz) (barrier_c2 n R a).contDiffAt] at hl
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [hl,hi z hz,mul_le_mul_of_nonneg_left (hbar z hz) hB.le]
  have h₁ : -(Q/s^2) ≤ v x := h₀.trans (hmin hx)
  change -(Q/s^2) ≤ u x + B * barrier R a x at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left (barrier_le ha hx) hB.le]

theorem neumann_bound (hR : 0 < R) (hs : ∀ i, 1 ≤ s i)
    (ha : ∀ i, 0 < a i) (hle : ∀ i, a i ≤ s i)
    (hu : ∀ i, C2 R (U i))
    (hf : Bound R (fun _ => 1) (fun i x => lap (U i) x - s i ^ 2 * U i x))
    (hg : Bound R a G)
    (he : ∀ i x, ‖x‖ = R → fderiv ℝ (U i) x (outward R x) = G i x) :
    Bound R (fun i => s i * a i) U := by
  obtain ⟨Q,hQ,hf⟩ := hf
  obtain ⟨K,hK,hg⟩ := hg
  let c := (R^2 + n + 1)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hc' : c * (R^2+n+1) = 1 := inv_mul_cancel₀ (by positivity)
  have hc₁ : c ≤ 1 := by nlinarith [mul_nonneg hc.le (show 0 ≤ R^2+n by positivity)]
  have hc₂ : c * (R^2+n) ≤ 1 := by linarith
  refine ⟨Q + 2*K/(c*R),by positivity,fun i x hx => ?_⟩
  have hi := one_pos.trans_le (hs i)
  have ha' := ha i
  let B := 2*K/(c*R)/(s i * a i)
  have hB : 0 < B := by unfold B; positivity
  have hm := fun (y : E n) hy => barrier_shift hc hc₁ (hs i) hc₂ (x:=y) hy
  have hfr (z : E n) (hz : z ∈ disk n R) : |lap (U i) z - s i^2 * U i z| ≤ Q := by
    simpa only [one_mul,Real.norm_eq_abs] using hf i z hz
  have hgr (z : E n) (hz : ‖z‖ = R) :
      |fderiv ℝ (U i) z (outward R z)| < B * (c*s i*R) := by
    rw [he i z hz,show B * (c*s i*R) = 2*K/a i by unfold B; field_simp,lt_div_iff₀' ha']
    have hh := hg i z (mem_disk.mpr hz.le)
    rw [Real.norm_eq_abs] at hh
    linarith
  have hh : ‖U i x‖ ≤ Q / s i^2 + B := by
    rw [Real.norm_eq_abs,abs_le]
    refine ⟨neumann_lower hR (hu i) (mul_pos hc hi) hi hB hm
      (fun z hz => (abs_le.mp (hfr z hz)).2) (fun z hz => by
        rw [neg_mul]; exact (abs_lt.mp (hgr z hz)).1) hx,?_⟩
    have hu' : C2 R (-(U i)) := fun z hz => (hu i z hz).neg
    have hl := neumann_lower hR hu' (mul_pos hc hi) hi hB hm (Q:=Q) ?_ ?_ hx
    · exact neg_le_neg_iff.mp hl
    · intro z hz
      have hh := (abs_le.mp (hfr z hz)).1
      have he' : lap (-U i) z = -lap (U i) z := by
        have hx' : D2 (-U i) z = -D2 (U i) z := by
          rw [D2,show fderiv ℝ (-U i) = -fderiv ℝ (U i) from funext fun _ => fderiv_neg,fderiv_neg]
        simp [lap,hx']
      rw [he',Pi.neg_apply]
      linarith
    · intro z hz
      rw [fderiv_neg,neg_mul]
      exact neg_lt_neg (abs_lt.mp (hgr z hz)).2
  refine (mul_le_mul_of_nonneg_left hh (mul_pos hi ha').le).trans ?_
  rw [mul_add,show s i * a i * B = 2*K/(c*R) by unfold B; field_simp]
  apply add_le_add_left
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle i) hi.le) hQ.le]

end Kernel

end CapillaryLp.DiskSpace.LLN
