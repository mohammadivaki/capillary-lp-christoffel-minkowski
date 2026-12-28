import CapillaryLp.Secants
import CapillaryLp.BoundaryAverage

/-! # A variation which fixes the rim as a set -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

variable {F H : ι → E n → X} {G : ι → E n → Y}
    {r t : ℝ} {T : ι → ℝ} {Φ : ℝ → E n → E n}

variable {V : E n → E n}


structure Moves (R r : ℝ) (Φ : ℝ → E n → E n) (V : E n → E n) : Prop where
  pos : 0 < r
  joint : ∀ t ∈ Icc 0 r, ∀ x ∈ disk n R, ContDiffAt ℝ ∞ (Function.uncurry Φ) (t,x)
  maps : ∀ t ∈ Icc 0 r, MapsTo (Φ t) (disk n R) (disk n R)
  sphere : ∀ t ∈ Icc 0 r, ∀ x, ‖x‖ = R → ‖Φ t x‖ = R
  radial : ∀ t ∈ Icc 0 r, ∀ x, ‖x‖ = R → fderiv ℝ (Φ t) x x = Φ t x
  zero : Φ 0 = id
  speed : ∀ x ∈ disk n R, HasDerivAt (fun t => Φ t x) (V x) 0

def deformScale (R : ℝ) (V : E n → E n) (x : E n) := ⟪V x,V x⟫ * (2-q R x)
def displace (R : ℝ) (V : E n → E n) (t : ℝ) (x : E n) :=
  (R / Real.sqrt (R^2 + t^2 * deformScale R V x)) • (x + t • V x)

theorem scale_ge (hR : 0 < R) (hx : x ∈ disk n R) (V : E n → E n) :
    ‖V x‖^2 ≤ deformScale R V x := by
  rw [deformScale,real_inner_self_eq_norm_sq]
  have hq : q R x ≤ 1 :=
    (div_le_one (by positivity : 0 < R^2)).mpr (pow_le_pow_left₀ (norm_nonneg _) (mem_disk.mp hx) _)
  exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)

theorem scale_positive (hR : 0 < R) (hx : x ∈ disk n R) (V : E n → E n) (t : ℝ) :
    0 < R^2 + t^2 * deformScale R V x :=
  add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
    ((sq_nonneg _).trans (scale_ge hR hx V)))

theorem displace_cd (hR : 0 < R) (hV : Smooth R V) (t : ℝ) (hx : x ∈ disk n R) :
    ContDiffAt ℝ ∞ (Function.uncurry (displace R V)) (t,x) := by
  have hh : ContDiffAt ℝ ∞ (deformScale R V) x :=
    ((hV _ hx).inner ℝ (hV _ hx)).mul (contDiffAt_const.sub (q_cd _ _).contDiffAt)
  have hc : ContDiffAt ℝ ∞ (fun z : ℝ × E n => R^2 + z.1^2 * deformScale R V z.2) (t,x) :=
    contDiffAt_const.add ((contDiffAt_fst.pow 2).mul (hh.comp (g:=deformScale R V) (f:=Prod.snd) (t,x) contDiffAt_snd))
  have hs := Real.sqrt_pos.mpr (scale_positive hR hx V t)
  exact (contDiffAt_const.div (hc.sqrt (scale_positive hR hx V t).ne') hs.ne').smul
    (contDiffAt_snd.add (contDiffAt_fst.smul ((hV _ hx).comp (g:=V) (f:=Prod.snd) (t,x) contDiffAt_snd)))

theorem displace_sq (hR : 0 < R) (hx : x ∈ disk n R) (V : E n → E n) (t : ℝ) :
    ‖displace R V t x‖ ^ 2 = R^2 / (R^2 + t^2 * deformScale R V x) *
      (‖x‖^2 + 2*t*⟪x,V x⟫ + t^2*‖V x‖^2) := by
  rw [displace,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,
    Real.sq_sqrt (scale_positive hR hx V t).le,norm_add_sq_real,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem displace_sphere (hR : 0 < R) (hV : Tangent R V) (t : ℝ) (hx : ‖x‖ = R) :
    ‖displace R V t x‖ = R := by
  have hs := displace_sq hR (mem_disk.mpr hx.le) V t
  rw [hV.tangent _ hx,hx,deformScale,real_inner_self_eq_norm_sq,q_one hR hx,mul_zero,
    add_zero,show (2:ℝ)-1=1 by norm_num,mul_one,div_mul_cancel₀ _ (by positivity)] at hs
  exact (sq_eq_sq₀ (norm_nonneg _) hR.le).mp hs

theorem dir_interval (hR : 0 < R) (a : E n) :
    ∃ r > 0, ∀ t ∈ Icc 0 r, MapsTo (displace R (dir R a) t) (disk n R) (disk n R) := by
  let g (x : E n) := 2 * (R^2 - ⟪x,x⟫) * ⟪x,a⟫
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨B,hB⟩ := (disk_compact n R).exists_bound_of_continuousOn hg.continuousOn
  have hb : 0 < max 1 B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨(max 1 B)⁻¹,by positivity,fun t ht x hx => ?_⟩
  have hm := mem_disk.mp hx
  have hh : 0 ≤ R^2 - ‖x‖^2 := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hm _)
  have hl : t * g x ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hB x hx).trans (le_max_right _ _))) ht.1).trans
      ((mul_le_mul_of_nonneg_right ht.2 hb.le).trans (inv_mul_cancel₀ hb.ne').le)
  have he : 2*t*⟪x,dir R a x⟫ = (R^2 - ‖x‖^2)*(t*g x) := by
    rw [dir,inner_sub_right,real_inner_smul_right,real_inner_smul_right,stretch,trim]
    simp only [g,real_inner_self_eq_norm_sq]
    ring
  rw [mem_disk,← sq_le_sq₀ (norm_nonneg _) hR.le,displace_sq hR hx,he]
  have hs := mul_le_mul_of_nonneg_left (scale_ge hR hx (dir R a)) (sq_nonneg t)
  have hp := scale_positive hR hx (dir R a) t
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (by linarith [mul_le_of_le_one_right hh hl]) (sq_nonneg _)


end CapillaryLp.DiskSpace

