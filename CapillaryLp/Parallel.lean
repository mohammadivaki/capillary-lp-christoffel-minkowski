import CapillaryLp.Addition

/-! # Theorem 2.4. The capillary and Euclidean parallel bodies -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open scoped Pointwise

/-- The Euclidean unit ball, in horizontal and vertical components. -/
def unitBody (n : ℕ) : Set (Space n) := {z | ‖z.1‖^2 + z.2^2 ≤ 1}

def pole (n : ℕ) (R : ℝ) : Space n := (0,(Real.sqrt (1 + R^2))⁻¹)

theorem plane_unit_le {z : Space n} (hz : z ∈ unitBody n) (x : E n) :
    plane z x ≤ w x := by
  have ha := sq_nonneg ‖w x • z.1 - x‖
  rw [norm_sub_sq_real, norm_smul,Real.norm_eq_abs,abs_of_pos (w_pos x),
    real_inner_smul_left] at ha
  have hb := mul_le_mul_of_nonneg_left (show ‖z.1‖^2 + z.2^2 ≤ 1 from hz)
    (sq_nonneg (w x))
  apply le_of_mul_le_mul_left _ (w_pos x)
  unfold plane
  nlinarith only [ha,hb,w_sq x,sq_nonneg (w x*z.2-1)]

theorem model_body (hR : 0 < R) :
    body R (model (n := n) R) = {z | 0 ≤ z.2 ∧ z + pole n R ∈ unitBody n} := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,_,hg,hh⟩ := graph_cover hR (model_cap n R).reg (model_cap n R).robin hz
    refine ⟨hz.1,?_⟩
    change ‖(z + pole n R).1‖ ^ 2 + (z + pole n R).2 ^ 2 ≤ 1
    rw [height_model] at hh
    rw [grad_model] at hg
    simp only [pole,Prod.fst_add,Prod.snd_add,add_zero,← hg]
    refine le_trans (add_le_add (le_refl _) (pow_le_pow_left₀
      (add_nonneg hz.1 (by positivity)) (le_sub_iff_add_le.mp hh) 2)) ?_
    exact (normal_unit x).le
  · rintro ⟨hz,hm⟩
    refine ⟨hz,fun x _ => ?_⟩
    have h := plane_unit_le hm x
    rw [plane_add,show plane (pole n R) x = (Real.sqrt (1+R^2))⁻¹ by simp [plane,pole]] at h
    exact le_sub_iff_add_le.mpr h

/-- Translation down the axis by t cos θ, followed by addition of the Euclidean ball. -/
def parallelBody (R : ℝ) (u : E n → ℝ) (t : ℝ) : Set (Space n) :=
  (fun z => z - t • pole n R) '' body R u + t • unitBody n

theorem parallel_cut (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) {t : ℝ} (ht : 0 < t) :
    body R (u + t • model R) = parallelBody R u t ∩ {z | 0 ≤ z.2} := by
  ext z
  constructor
  · intro hz
    refine ⟨?_,hz.1⟩
    rw [body_add hn hR hu ((model_cap n R).smul ht), body_smul _ _ ht,
      model_body hR] at hz
    rcases hz with ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,_,⟨b+pole n R,hb.2,rfl⟩,by module⟩
  · rintro ⟨⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩,hz⟩
    refine ⟨hz,fun x hx => ?_⟩
    have h := add_le_add (ha.2 _ hx) (mul_le_mul_of_nonneg_left (plane_unit_le hb x) ht.le)
    simp only [plane,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,pole,smul_zero,sub_zero,inner_add_left,real_inner_smul_left,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,model] at *
    linarith only [h]

theorem parallel_point (hu : Cap R u) (hx : x ∈ disk n R) (t : ℝ) :
    point (u + t • model R) x = point u x + t • (normal x - pole n R) := by
  have hm := (model_cap n R).reg.diff hx
  rw [point_add (hu.reg.diff hx) (hm.const_smul t), point_smul hm,point_model]
  rfl

/-- Theorem 2.4 in the Gauss parametrization, with R = tan θ. -/
theorem theorem_2_4 (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) {t : ℝ} (ht : 0 < t) :
    Cap R (u + t • model R) ∧
    surface R (u + t • model R) =
      (fun x => point u x + t • (normal x - pole n R)) '' disk n R ∧
    body R (u + t • model R) = parallelBody R u t ∩ {z | 0 ≤ z.2} ∧
    body R (u + t • model R) = body R u + t • body R (model R) := by
  have hc := (model_cap n R).smul ht
  exact ⟨hu.add hc, Set.image_congr (fun _ hx => parallel_point hu hx t),
    parallel_cut hn hR hu ht, (body_add hn hR hu hc).trans (by rw [body_smul _ _ ht])⟩

end CapillaryLp

