import CapillaryLp.LLNObliqueLift

/-! # Reduction of the positive Robin problem to the homogeneous estimate -/
noncomputable section
open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN.Oblique

variable {ι : Type} {n m : ℕ} {R d : ℝ} {α : ℝ≥0} {x : E n}
    {A : ι → E n → DualMat n} {U G : ι → E n → ℝ} {q : E n → ℝ}

def weight (R d : ℝ) (x : E n) := Real.exp (((1+d⁻¹) / R^2) * quad x)

theorem weight_smooth (n : ℕ) (R d : ℝ) : ContDiff ℝ ∞ (weight (n:=n) R d) :=
  (contDiff_const.mul (quad_smooth n)).exp

theorem weight_nonzero (R d : ℝ) (x : E n) : weight R d x ≠ 0 := (Real.exp_pos _).ne'

theorem weight_radial (hR : 0 < R) (d : ℝ) (hx : ‖x‖ = R) :
    fderiv ℝ (weight R d) x x = weight R d x * (1+d⁻¹) := by
  have hd := cd2_diff (quad_cd2 x)
  unfold weight
  rw [fderiv_exp (hd.const_mul _),fderiv_const_mul hd]
  change weight R d x * (((1+d⁻¹) / R^2) * fderiv ℝ quad x x) = weight R d x * (1+d⁻¹)
  rw [← inner_gradient_left,quad_grad,id_eq,real_inner_self_eq_norm_sq,hx]
  field_simp

theorem weight_boundary {u : E n → ℝ} (hR : 0 < R) (hd : 0 < d) (hu : C2 R u)
    (hx : ‖x‖ = R) : fderiv ℝ (weight (n:=n) R d * u) x x - (weight (n:=n) R d * u) x =
      (weight R d x * d⁻¹) * (fderiv ℝ u x (d • x) + u x) := by
  rw [fderiv_mul ((weight_smooth n R d).differentiable (by simp) _) (hu.diff (mem_disk.mpr hx.le))]
  change weight R d x * fderiv ℝ u x x + u x * fderiv ℝ (weight R d) x x -
    weight R d x * u x = _
  rw [weight_radial hR d hx,map_smul,smul_eq_mul]
  field_simp
  ring

theorem product_trace (hr : RangeCondition R α) (hq : Smooth R q)
    (hA : UniformRegular R α m A) (hu : ∀ i, C2 R (U i))
    (hU : UniformRegular R α (m+1) U) (hf : UniformRegular R α m (principalTrace A U)) :
    UniformRegular R α m (principalTrace A (fun i => q * U i)) := by
  let W (i : ι) (x : E n) := D2 (q * U i) x - q x • D2 (U i) x
  have hQ := UniformRegular.of_smooth (ι:=ι) hr hq m
  have hg := uniform_D hr hu hU
  have hd := UniformRegular.of_smooth (ι:=ι) hr (smooth_d hq) m
  have hh := UniformRegular.of_smooth (ι:=ι) hr (smooth_d (smooth_d hq)) m
  have hw : UniformRegular R α m W := by
    apply UniformRegular.clm hr
    intro a
    apply UniformRegular.clm hr
    intro b
    refine (((hd.eval a).mul (hg.eval b)).add
      (((hd.eval b).mul (hg.eval a)).add (((hh.eval a).eval b).mul hU.down))).congr ?_
    intro i x hx
    change _ = D2 (fun y => q y * U i y) x a b - q x * D2 (U i) x a b
    rw [D2_mul ((hq x hx).of_le (by simp)) (hu i _ hx)]
    simp only [D2]
    ring
  have hp := UniformRegular.ap (X:=Mat n) (Y:=ℝ) hA (hw.linear (matOf n))
  refine ((hQ.mul hf).add hp).congr ?_
  intro i x hx
  change q x * A i x (Hess (U i) x) + A i x (matOf n
    (D2 (q * U i) x - q x • D2 (U i) x)) = A i x (Hess (q * U i) x)
  rw [map_sub,map_smul,matOf_Hess,matOf_Hess,map_sub,map_smul,smul_eq_mul]
  ring

theorem weight_estimate (hr : RangeCondition R α) (hd : 0 < d) (hA : UniformRegular R α m A)
    (hu : ∀ i x, x ∈ disk n R → ContDiffAt ℝ (m+2:ℕ) (U i) x)
    (hur : ∀ i, Regular R α (m+2) (U i)) (hU : UniformRegular R α (m+1) U)
    (hf : UniformRegular R α m (principalTrace A U)) (hg : UniformRegular R α (m+1) G)
    (hb : ∀ i x, ‖x‖ = R → fderiv ℝ (U i) x (d • x) + U i x = G i x)
    (hs : ∀ W : ι → E n → ℝ, (∀ i x, x ∈ disk n R → ContDiffAt ℝ (m+2:ℕ) (W i) x) →
      (∀ i, Regular R α (m+2) (W i)) → (∀ i, Robin R (W i)) →
      UniformRegular R α (m+1) W → UniformRegular R α m (principalTrace A W) →
      UniformRegular R α (m+2) W) : UniformRegular R α (m+2) U := by
  have hc : ∀ i, C2 R (U i) := fun i x hx => (hu i x hx).of_le (by norm_cast; omega)
  let q := weight (n:=n) R d
  have hq : Smooth R q := fun _ _ => (weight_smooth n R d).contDiffAt
  have hQ := UniformRegular.of_smooth (ι:=ι) hr hq (m+2)
  have hG := (UniformRegular.of_smooth (ι:=ι) (f:=fun x => q x * d⁻¹) hr
    (fun x hx => (hq x hx).mul contDiffAt_const) (m+1)).mul hg
  obtain ⟨V,hV,hv,hb'⟩ := lift hr hG
  let W (i : ι) := q * U i - V i
  have hw (i : ι) (x : E n) (hx : x ∈ disk n R) : ContDiffAt ℝ (m+2:ℕ) (W i) x :=
    (((hq x hx).of_le (by simp)).mul (hu i x hx)).sub (hv i).contDiffAt
  have hrw (i : ι) : Regular R α (m+2) (W i) :=
    (((hQ.regular i).mul (hur i) hr.low).sub (hV.regular i))
  have hc' (i : ι) : C2 R (V i) := fun _ _ => (hv i).contDiffAt.of_le (by norm_cast; omega)
  have hc'' (i : ι) : C2 R (q * U i) := fun x hx =>
    ((hq x hx).of_le (by simp)).mul (hc i x hx)
  have hrb (i : ι) : Robin R (W i) := by
    intro x hx
    have hm := mem_disk.mpr hx.le
    have he := hb' i x hx
    rw [← hb i x hx] at he
    have hh := weight_boundary hr.pos hd (hc i) hx
    change fderiv ℝ (q * U i - V i) x x = (q * U i) x - V i x
    rw [fderiv_sub ((hc'' i).diff hm) ((hc' i).diff hm)]
    change fderiv ℝ (q * U i) x x - fderiv ℝ (V i) x x = _
    have ht : fderiv ℝ (q * U i) x x - (q * U i) x = fderiv ℝ (V i) x x - V i x :=
      hh.trans he.symm
    linarith only [ht]
  have hW : UniformRegular R α (m+1) W := (hQ.down.mul hU).sub hV.down
  have hT := uniform_subtrace hc'' hc' (product_trace hr hq hA hc hU hf)
    (uniform_trace hr hA hc' hV)
  have hq' := UniformRegular.of_smooth (ι:=ι) (f:=fun x => (q x)⁻¹) hr
    (fun x hx => (hq x hx).inv (weight_nonzero R d x)) (m+2)
  refine (hq'.mul ((hs W hw hrw hrb hW hT).add hV)).congr ?_
  intro i x _
  simp only [W,Pi.sub_apply,Pi.mul_apply,sub_add_cancel]
  exact inv_mul_cancel_left₀ (weight_nonzero R d x) _

end CapillaryLp.DiskSpace.LLN.Oblique
