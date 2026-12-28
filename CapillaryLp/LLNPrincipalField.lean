import CapillaryLp.JetIdentities
import CapillaryLp.ChangeCapChart
import CapillaryLp.Conjugate

/-! # The principal part in stereographic coordinates

The Hessian of the support in the new coordinates enters the affine
Hessian by congruence with the derivative of the change of chart.
The factor `w` from the affine lift is included in `jetSymbol`.
-/
noncomputable section

open Set Metric Filter Topology TauCeti Matrix
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open Wide

variable {n k : ℕ} {R θ c C δ : ℝ} {α : ℝ≥0} {x : E n}
    {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}

def chartSymbol (k : ℕ) (p : E n × Mat n) : DualMat n :=
  (jetSymbol k p.1 p.2).comp (conjugate (fderiv ℝ changeChart p.1))

theorem chartSymbol_apply (k : ℕ) (x : E n) (B H : Mat n) :
    chartSymbol k (x,B) H = jetSymbol k x B ((changeMatrix x)ᵀ * H * changeMatrix x) := rfl

theorem chartSymbol_smooth (n k : ℕ) :
    ContDiff ℝ ∞ (chartSymbol (n:=n) k) := by
  have hc : ContDiff ℝ ∞ (changeChart (n:=n)) := contDiff_iff_contDiffAt.mpr changeChart_smooth
  have hd := (hc.fderiv_right (m:=∞) (by simp)).comp
    (contDiff_fst (F:=Mat n) (n:=∞))
  have hs : ContDiff ℝ ∞ (fun z : E n × Mat n => jetSymbol k z.1 z.2) :=
    Frozen.scale_smooth (Y:=DualMat n) (w_smooth.comp contDiff_fst)
      (Frozen.scale_smooth (Y:=DualMat n) ((sigmaFactor_cd n k).comp contDiff_fst)
        ((principalMD_cd k n).comp
          (contDiff_snd.prodMk ((Frozen.hessian_smooth w_smooth).comp contDiff_fst))))
  exact hs.clm_comp ((conjugate_cd n).comp hd)

theorem chartSymbol_pos (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    {B : Mat n} (hb : B.PosSemidef) (hv : 0 < jetValue k x B) {b : E n} (hn : b ≠ 0) :
    0 < chartSymbol k (x,B) (CapillaryLp.outer b b) := by
  rw [chartSymbol_apply]
  have he : (changeMatrix x)ᵀ * CapillaryLp.outer b b * changeMatrix x =
      CapillaryLp.outer (act (changeMatrix x)ᵀ b) (act (changeMatrix x)ᵀ b) := by
    simp only [CapillaryLp.outer,mul_vecMulVec,vecMulVec_mul,act,WithLp.ofLp_toLp,
      mulVec_transpose]
  rw [he]
  refine jetSymbol_pos hk hkn hb hv ?_
  intro h
  have hd : (changeMatrix x)ᵀ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨b.ofLp,by simpa using hn,congrArg WithLp.ofLp h⟩
  exact changeMatrix_det hθ x ((det_transpose _).symm.trans hd)

/-- The coefficient indexed by a point of the affine disk. -/
def affineA (O : Operators M N k) (s : M.Even) (x : E n) : DualMat n :=
  chartSymbol k (x,matrixField M (O.W s) x)

theorem affineA_continuous (O : Operators M N k) :
    Continuous (fun p : M.Even × disk n R => affineA O p.1 p.2) := by
  have hh := (M.joint_second O.range.low).comp
    ((O.W.continuous.comp (continuous_fst (Y:=↥(disk n R)))).prodMk continuous_snd)
  exact (chartSymbol_smooth n k).continuous.comp
    ((continuous_subtypeVal.comp continuous_snd).prodMk ((matOf n).continuous.comp hh))

theorem chartSymbol_elliptic (hθ : Acute θ)
    (hk : 1 ≤ k) (hkn : k < n) (hδ : 0 < δ) (R B : ℝ) :
    ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ z ∈ jetSet n R k B δ,
      EllipticBounds l L (chartSymbol k (z.1.val,z.2)) := by
  let f (z : disk n R × Mat n) := chartSymbol k (z.1.val,z.2)
  have h : Continuous f :=
    (chartSymbol_smooth n k).continuous.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨l,L,hl,hL,hb⟩ := compact_elliptic
    ((jetSet_compact n R k B δ).image h) (by
      rintro _ ⟨z,hz,rfl⟩ b hn
      exact chartSymbol_pos hθ hk hkn hz.2.1 (hδ.trans_le hz.2.2) hn)
  exact ⟨l,L,hl,hL,fun z hz => hb (f z) (mem_image_of_mem f hz)⟩

set_option maxHeartbeats 600000 in
theorem affineA_elliptic (O : Operators M N k) (hθ : Acute θ)
    (hk : 1 ≤ k) (hkn : k < n) (hδ : 0 < δ) (C c : ℝ) :
    ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ s ∈ closure (O.domain C c δ),
      ∀ x ∈ disk n R, EllipticBounds l L (affineA O s x) := by
  obtain ⟨l,L,hl,hL,hb⟩ := chartSymbol_elliptic hθ hk hkn hδ R (O.hessianBound C)
  refine ⟨l,L,hl,hL,fun s hs x hx => ?_⟩
  have hj := Operators.closed_jet hs ⟨x,hx⟩
  have hu := hb _ hj
  exact hu

theorem affineA_regular (O : Operators M N k) (C c δ : ℝ) :
    UniformRegular R α 2 (fun s : closure (O.domain C c δ) => affineA O s.val) := by
  let S := closure (O.domain C c δ)
  choose V hV _ _ he using fun i : S => M.representative O.range (by decide) (O.W i.val)
  have hb (i : S) : ‖O.W i.val‖ ≤ ‖O.W.toContinuousLinearMap‖ * C :=
    (O.W.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (Operators.closed_bounds i.property).1 (norm_nonneg _))
  have hv : UniformRegular R α 4 V :=
    (UniformRegular.even_bound M O.range (z:=fun i : S => O.W i.val) hb).congr he
  have hf : UniformRegular R α 2 (fun i : S => matrixField M (O.W i.val)) :=
    (Frozen.uniform_hess O.range.pos hv hV).congr fun i =>
      (matrixField_eq M O.range.pos (he i) (hV i)).symm
  have hi : UniformRegular R α 2 (fun _ : S => (id : E n → E n)) :=
    UniformRegular.fixed (regular_smooth O.range.high.le (fun _ _ => contDiffAt_id) 2) O.range.low
  exact @UniformRegular.post S n R α _ (DualMat n) _ _ _ _ 2 _ _
    (inferInstanceAs (FiniteDimensional ℝ (DualMat n))) (hi.prod hf) _ (chartSymbol_smooth n k)

end CapillaryLp.DiskSpace.LLN
