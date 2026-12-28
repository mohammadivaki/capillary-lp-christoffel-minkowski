import CapillaryLp.AdmissibleDomain
import CapillaryLp.FrozenOperator
import CapillaryLp.MixedNormal

/-! ## The chain rule for a function of position and Hessian -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {k : ℕ} {φ : E n → ℝ} {p q θ c δ C : ℝ}


open Matrix
open scoped Matrix.Norms.Elementwise

namespace Frozen

abbrev Pair (n : ℕ) := E n × Mat n
abbrev Inputs (n : ℕ) := Pair n × (E n →L[ℝ] Mat n)

variable {P Q : Pair n → ℝ} {F : E n → Pair n} {L : Mat n →L[ℝ] ℝ}

theorem chain (hp : ContDiff ℝ ∞ P) (hF : ContDiffAt ℝ 2 F x) (a b : E n) :
    D2 (P ∘ F) x a b =
      DD P (F x) (fderiv ℝ F x a) (fderiv ℝ F x b) +
        fderiv ℝ P (F x) (D2V F x a b) := by
  let T : (E n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ b
  have hc : ContDiffAt ℝ 2 P (F x) := (hp.of_le (by simp)).contDiffAt
  have hi := hp.differentiable (by simp)
  have hj := (hp.fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  have he : (fun y => T (fderiv ℝ (P ∘ F) y)) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ P ∘ F) y (fderiv ℝ F y b) := by
    filter_upwards [hF.eventually (by simp)] with y hy
    rw [fderiv_comp _ (hi _) (cd2_diff hy)]
    rfl
  have hd := D_linear T (cd2_diffD (hc.comp x hF)) a
  rw [he.fderiv_eq] at hd
  erw [fderiv_clm_apply ((hj (F x)).comp x (cd2_diff hF))
    ((cd2_diffD hF).clm_apply (differentiableAt_const b)),fderiv_comp _ (hj (F x)) (cd2_diff hF),
    fderiv_clm_apply (cd2_diffD hF) (differentiableAt_const b)] at hd
  simp [T,D2,D2V,DD,add_comm] at hd ⊢
  exact hd.symm

def field (u : E n → ℝ) (x : E n) : Pair n := (x,Hess u x)
def inputs (u : E n → ℝ) (x : E n) : Inputs n := (field u x,fderiv ℝ (Hess u) x)

theorem field_reg (hu : ContDiffAt ℝ 4 u x) : ContDiffAt ℝ 2 (field u) x :=
  contDiffAt_id.prodMk (cd4_Hess hu)

theorem field_first (hu : ContDiffAt ℝ 4 u x) (a : E n) :
    fderiv ℝ (field u) x a = (a,fderiv ℝ (Hess u) x a) := by
  rw [show fderiv ℝ (field u) x = _ from
    ((hasFDerivAt_id x).prodMk (cd2_diff (cd4_Hess hu)).hasFDerivAt).fderiv]
  rfl

theorem field_second (hu : ContDiffAt ℝ 4 u x) (a b : E n) :
    D2V (field u) x a b = (0,matOf n (D4 u x a b)) := by
  have hf := field_reg hu
  have hl := CapillaryLp.D2_linear (ContinuousLinearMap.fst ℝ (E n) (Mat n)) hf a b
  have hr := CapillaryLp.D2_linear (ContinuousLinearMap.snd ℝ (E n) (Mat n)) hf a b
  refine Prod.ext ?_ ?_
  · change (D2V (field u) x a b).1 = (0:E n)
    rw [show (D2V (field u) x a b).1 = D2V (fun x : E n => x) x a b from hl.symm]
    have hid : fderiv ℝ (fun y : E n => y) = fun _ => ContinuousLinearMap.id ℝ (E n) :=
      funext fun _ => (hasFDerivAt_id _).fderiv
    rw [D2V,hid,fderiv_fun_const]
    rfl
  · exact hr.symm.trans (CapillaryLp.D2_linear (matOf n) (cd4_D2 hu) a b)

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## Cancellation of the fourth derivatives in the interior -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {k : ℕ} {φ : E n → ℝ} {p q θ c δ C : ℝ}


open Matrix
open scoped Matrix.Norms.Elementwise

namespace Frozen


variable {P Q : Pair n → ℝ} {F : E n → Pair n} {L : Mat n →L[ℝ] ℝ}

def vertical (P : Pair n → ℝ) (z : Pair n) : DualMat n :=
  fderiv ℝ P z ∘L ContinuousLinearMap.inr ℝ (E n) (Mat n)

def lower (P : Pair n → ℝ) (z : Inputs n) : Mat n :=
  Matrix.of fun i j => DD P z.1 (e i,z.2 (e i)) (e j,z.2 (e j))

def principalTerm (L : DualMat n) (u : E n → ℝ) (x : E n) : Mat n :=
  Matrix.of fun i j => L (matOf n (D4 u x (e i) (e j)))

theorem hess_field (hp : ContDiff ℝ ∞ P) (hu : ContDiffAt ℝ 4 u x) :
    Hess (P ∘ field u) x =
      lower P (inputs u x) + principalTerm (vertical P (field u x)) u x := by
  ext i j
  rw [Hess_apply,chain hp (field_reg hu),field_first hu,field_first hu,field_second hu]
  rfl

theorem principal_commute (hu : ContDiffAt ℝ 4 u x) (A B : DualMat n) :
    A (principalTerm B u x) = B (principalTerm A u x) := by
  have he (A B : DualMat n) :
      A (principalTerm B u x) = ∑ i, ∑ j, ∑ l, ∑ m,
        principal n A i j * (principal n B l m * D4 u x (e i) (e j) (e l) (e m)) := by
    rw [← contract]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change _ * B (matOf n (D4 u x (e i) (e j))) = _
    rw [← contract,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]; rfl
  rw [he,he]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [D4_pairs hu (e i) (e j) (e l) (e m),mul_left_comm]

def commutator (P Q : Pair n → ℝ) (z : Inputs n) :=
  vertical P z.1 (lower Q z) - vertical Q z.1 (lower P z)

theorem commute (hp : ContDiff ℝ ∞ P) (hq : ContDiff ℝ ∞ Q) (hu : ContDiffAt ℝ 4 u x) :
    vertical P (field u x) (Hess (Q ∘ field u) x) -
      vertical Q (field u x) (Hess (P ∘ field u) x) = commutator P Q (inputs u x) := by
  rw [hess_field hq hu,hess_field hp hu,map_add,map_add,principal_commute hu,
    add_sub_add_right_eq_sub]
  rfl

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## Smoothness of the lower-order terms -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {k : ℕ} {φ : E n → ℝ} {p q θ c δ C : ℝ}


open Matrix
open scoped Matrix.Norms.Elementwise

namespace Frozen

variable {P Q : Pair n → ℝ} {F : E n → Pair n} {L : Mat n →L[ℝ] ℝ}

theorem matrix_smooth {A : X → Mat n} (h : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j)) :
    ContDiff ℝ ∞ A := by
  let T (i j : Fin n) (z : X) := A z i j • Matrix.single i j (1:ℝ)
  have hc (i j) : ContDiff ℝ ∞ (T i j) := (h i j).smul contDiff_const
  have he : A = fun z => ∑ i, ∑ j, T i j z := by
    funext z
    simpa [T,smul_single] using matrix_eq_sum_single (A z)
  rw [he]
  exact ContDiff.sum (fun i _ => ContDiff.sum (fun j _ => hc i j))

theorem vertical_smooth (hp : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (vertical P) :=
  (hp.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const

scoped instance matJacGroup : NormedAddCommGroup (E n →L[ℝ] Mat n) :=
  ContinuousLinearMap.toNormedAddCommGroup (E:=E n) (F:=Mat n) (σ₁₂:=RingHom.id ℝ)

scoped instance matJacSpace : NormedSpace ℝ (E n →L[ℝ] Mat n) :=
  ContinuousLinearMap.toNormedSpace (E:=E n) (F:=Mat n) (σ₁₂:=RingHom.id ℝ)

theorem lower_smooth (hp : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (lower P) := by
  have hh : ContDiff ℝ ∞ (DD P) :=
    (hp.fderiv_right (m:=∞) (by simp)).fderiv_right (by simp)
  have hd (i : Fin n) : ContDiff ℝ ∞ (fun z : Inputs n => (e i,z.2 (e i))) :=
    contDiff_const.prodMk (contDiff_snd.clm_apply contDiff_const)
  exact matrix_smooth (fun i j => ((hh.comp contDiff_fst).clm_apply (hd i)).clm_apply (hd j))

theorem commutator_smooth (hp : ContDiff ℝ ∞ P) (hq : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (commutator P Q) :=
  (((vertical_smooth hp).comp contDiff_fst).clm_apply (lower_smooth hq)).sub
    (((vertical_smooth hq).comp contDiff_fst).clm_apply (lower_smooth hp))

def equationJet (n k : ℕ) (z : Pair n) := jetValue k z.1 z.2
def linearJet (k : ℕ) (v : E n → ℝ) (z : Pair n) := sigmaOperator k v z.1 z.2

theorem hessian_smooth (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (Hess u) :=
  (matOf n).contDiff.comp ((hu.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp))

theorem equationJet_smooth (n k : ℕ) : ContDiff ℝ ∞ (equationJet n k) := by
  have hm : ContDiff ℝ ∞ (fun z : Pair n => md k z.2 (Hess w z.1)) :=
    contDiff_iff_contDiffAt.mpr fun _ => md_cd contDiffAt_snd
      ((hessian_smooth w_smooth).comp contDiff_fst).contDiffAt k
  exact ((sigmaFactor_cd n k).comp contDiff_fst).mul hm

theorem scale_smooth {f : X → ℝ} {g : X → Y} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => f x • g x) := hf.smul hg

theorem sigmaOperator_smooth (hv : ContDiff ℝ ∞ v) (k : ℕ) :
    ContDiff ℝ ∞ (sigmaOperator k v) :=
  scale_smooth (Y:=DualMat n) (sigmaFactor_cd n k) ((principalMD_cd k n).comp
    ((hessian_smooth hv).prodMk (hessian_smooth w_smooth)))

theorem linearJet_smooth (hv : ContDiff ℝ ∞ v) (k : ℕ) : ContDiff ℝ ∞ (linearJet k v) :=
  ((sigmaOperator_smooth hv k).comp contDiff_fst).clm_apply contDiff_snd

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## The two symbols in the interior calculation -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {k : ℕ} {φ : E n → ℝ} {p q θ c δ C : ℝ}


open Matrix
open scoped Matrix.Norms.Elementwise

namespace Frozen

variable {P Q : Pair n → ℝ} {F : E n → Pair n} {L : Mat n →L[ℝ] ℝ}

theorem vertical_eq (hp : ContDiff ℝ ∞ P) (x : E n) (A : Mat n) :
    vertical P (x,A) = fderiv ℝ (fun M => P (x,M)) A := by
  have hh : HasFDerivAt (fun M : Mat n => (x,M)) (ContinuousLinearMap.inr ℝ (E n) (Mat n)) A :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact (((hp.differentiable (by simp)) _).hasFDerivAt.comp A hh).fderiv.symm

theorem vertical_eqn (u : E n → ℝ) (x : E n) (k : ℕ) :
    vertical (equationJet n k) (field u x) = sigmaOperator k u x := by
  rw [field,vertical_eq (equationJet_smooth n k)]
  have hc : ContDiffAt ℝ ∞ (fun A => md k A (Hess w x)) (Hess u x) :=
    md_cd contDiffAt_id contDiffAt_const k
  exact (((hc.differentiableAt (by simp)).hasFDerivAt).const_smul (sigmaFactor k x)).fderiv

theorem vertical_linear (hv : ContDiff ℝ ∞ v) (u : E n → ℝ) (x : E n) (k : ℕ) :
    vertical (linearJet k v) (field u x) = sigmaOperator k v x := by
  rw [field,vertical_eq (linearJet_smooth hv k)]
  exact (sigmaOperator k v x).hasFDerivAt.fderiv

theorem equationJet_eval (k : ℕ) (u : E n → ℝ) :
    equationJet n k ∘ field u = sigma k u := funext (jetValue_hess k u)

theorem linearJet_eval (k : ℕ) (u v : E n → ℝ) :
    linearJet k v ∘ field u = linearOp (sigmaOperator k v) u := rfl

theorem interior_identity (hu : ContDiffAt ℝ 4 u x) (hv : ContDiff ℝ ∞ v) (k : ℕ) :
    linearOp (sigmaOperator k u) (linearOp (sigmaOperator k v) u) x -
      linearOp (sigmaOperator k v) (sigma k u) x =
    commutator (equationJet n k) (linearJet k v) (inputs u x) := by
  have hh := commute (equationJet_smooth n k) (linearJet_smooth hv k) hu
  rw [vertical_eqn,vertical_linear hv,equationJet_eval,linearJet_eval] at hh
  exact hh

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## Common bounds for the reciprocal of the positive support -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {k : ℕ} {φ : E n → ℝ} {p q θ c δ C : ℝ}


open Matrix
open scoped Matrix.Norms.Elementwise

namespace Frozen

variable {V W : ι → E n → ℝ}

theorem inv_uniform (h : Uniform α V (disk n R)) (hc : 0 < c)
    (hl : ∀ i, ∀ x ∈ disk n R, c ≤ V i x) :
    Uniform α (fun i x => (V i x)⁻¹) (disk n R) := by
  obtain ⟨K,M,h⟩ := h
  have ha := isCompact_Icc (a:=c) (b:=(M:ℝ))
  obtain ⟨L,hL⟩ := compact_lipschitz ha (f:=fun t : ℝ => t⁻¹)
    (fun x hx => contDiffAt_id.inv (hc.trans_le hx.1).ne')
  obtain ⟨B,hB⟩ := ha.exists_bound_of_continuousOn hL.continuousOn
  have hm (i : ι) : MapsTo (V i) (disk n R) (Icc c (M:ℝ)) :=
    fun x hx => ⟨hl _ _ hx,(le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (h i).2 _ hx)⟩
  exact ⟨L*K,B.toNNReal,fun i => ⟨holds_comp (h i).1 hL (hm i),
    fun _ hx => (hB _ (hm i hx)).trans (Real.le_coe_toNNReal _)⟩⟩

theorem fixed_uniform (hu : Smooth R u) :
    Uniform 1 (fun _ : ι => u) (disk n R) :=
  (UniformRegular.smooth hu 0).uniform

theorem uniform_hess (hR : 0 < R) (h : UniformRegular R α (m+2) V)
    (hv : ∀ i, C2 R (V i)) : UniformRegular R α m (fun i => Hess (V i)) := by
  have h₁ := h.diff hR (fun i _ hx => (hv i).diff hx)
  have h₂ := h₁.diff hR (fun i _ hx => (hv i).diffD hx)
  exact (h₂.linear (matOf n)).congr (fun i x _ => matOf_Hess _ _)

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## Common Lipschitz bounds for the interior remainder -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {k : ℕ} {φ : E n → ℝ} {p q θ c δ C : ℝ}


open Matrix
open scoped Matrix.Norms.Elementwise

namespace Frozen

variable {V W : ι → E n → ℝ}

variable {d : ℝ}

theorem uniform_field (hR : 0 < R) (h : UniformRegular R α 4 V)
    (hv : ∀ i, C4 R (V i)) : UniformRegular R 1 1 (fun i => field (V i)) := by
  have hh := (uniform_hess hR h (fun i => (hv i).c3.c2)).lip
  exact (UniformRegular.smooth (f:=id) (ι:=ι) (fun _ _ => contDiffAt_id) 1).prod hh

theorem uniform_inputs (hR : 0 < R) (h : UniformRegular R α 4 V)
    (hv : ∀ i, C4 R (V i)) : Uniform 1 (fun i => inputs (V i)) (disk n R) := by
  have hh := uniform_hess hR h (fun i => (hv i).c3.c2)
  have he := hh.diff hR (fun i x hx => cd2_diff (cd4_Hess (hv i _ hx)))
  exact (uniform_field hR h hv).uniform.prod he.lip_base

def interiorError (d : ℝ) (k : ℕ) (v u : E n → ℝ) (x : E n) :=
  shiftedSigma k d u (linearOp (sigmaOperator k v) u) x -
    shiftedSigma k d v (sigma k u) x

theorem interior_error (hu : ContDiffAt ℝ 4 u x) (hv : ContDiff ℝ ∞ v) (d : ℝ) (k : ℕ) :
    interiorError d k v u x =
      commutator (equationJet n k) (linearJet k v) (inputs u x) -
        d * (sigma k u x * (u x)⁻¹) * linearOp (sigmaOperator k v) u x +
        d * (sigma k v x / v x) * sigma k u x := by
  rw [interiorError,shiftedSigma,shiftedSigma,← interior_identity hu hv,div_eq_mul_inv (sigma k u x)]
  ring

private theorem proper_inputs (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (n : ℕ) : ProperSpace ((E n × X) × (E n →L[ℝ] X)) :=
  FiniteDimensional.proper ℝ _

theorem interior_uniform (hR : 0 < R) (h : UniformRegular R α 4 V) (hu : ∀ i, C4 R (V i))
    (hc : 0 < c) (hl : ∀ i, ∀ x ∈ disk n R, c ≤ V i x)
    (hv : ContDiff ℝ ∞ v) (hp : Positive R v) (d : ℝ) (k : ℕ) :
    Uniform 1 (fun i => interiorError d k v (V i)) (disk n R) := by
  have he := equationJet_smooth n k
  have hg := linearJet_smooth hv k
  let _ : ProperSpace (Inputs n) := proper_inputs (Mat n) n
  have hm := (uniform_inputs hR h hu).post ((commutator_smooth he hg).of_le (by simp))
  have hs : Uniform 1 (fun i => sigma k (V i)) (disk n R) := by
    exact ((uniform_field hR h hu).post he).uniform.congr fun i x _ => jetValue_hess k _ x
  have ht := ((uniform_field hR h hu).post hg).uniform
  have hi := inv_uniform h.lip_base hc hl
  have hd := fixed_uniform (ι:=ι) (R:=R) (n:=n) (u:=fun _ => d) (fun _ _ => contDiffAt_const)
  have hσ : ContDiff ℝ ∞ (sigma k v) := by
    rw [← equationJet_eval]
    exact he.comp (contDiff_id.prodMk (hessian_smooth hv))
  have hf := fixed_uniform (ι:=ι) (R:=R) (u:=fun x => d * (sigma k v x / v x))
    (fun x hx => contDiffAt_const.mul (hσ.contDiffAt.div hv.contDiffAt (hp _ hx).ne'))
  exact ((hm.sub ((hd.mul (hs.mul hi)).mul ht)).add (hf.mul hs)).congr fun i x hx =>
    (interior_error (hu i _ hx) hv d k).symm

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## The radial derivative of the Hessian on the rim -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {k : ℕ} {φ : E n → ℝ} {p q θ c δ C : ℝ}


open Matrix
open scoped Matrix.Norms.Elementwise

namespace Frozen

variable {A : Mat n}

def tangentialTerm (R : ℝ) (x : E n) (A : Mat n) :=
  (form A x x / R^2) • (1 : Mat n) - A

def thirdNormal (R : ℝ) (u : E n → ℝ) (x : E n) := D3 u x x x x / R^4

theorem symbol_mirror (hR : 0 < R) (hu : C2 R u) (hr : Robin R u) (hkn : k ≤ n)
    (hx : ‖x‖ = R) (B : Mat n) :
    sigmaOperator k u x (conjugate (mirror x) B) = sigmaOperator k u x B := by
  have hn := outer_ne hR (show x ∈ outer n R from hx.ge)
  have ht := slot_mirror hn k (Hess u x) (Hess (model R) x) B
  have hm := model_cap n R
  rw [Hess_mirror hR hu hr hx,Hess_mirror hR hm.reg hm.robin hx,Hess_model R] at ht
  rw [sigmaOperator_apply hkn,sigmaOperator_apply hkn,ht]

theorem normal_derivative (hR : 0 < R) (hu : C3 R u) (hr : Robin R u) (hv : C2 R v) (hv' : Robin R v)
    (hkn : k ≤ n) (hx : ‖x‖ = R) :
    sigmaOperator k v x (fderiv ℝ (Hess u) x x) =
      sigmaOperator k v x (tangentialTerm R x (Hess u x)) +
        thirdNormal R u x * normal R k v x := by
  have hx' := hu _ (mem_disk.mpr hx.le)
  have hx₀ := outer_ne hR (show x ∈ outer n R from hx.ge)
  let A := fderiv ℝ (Hess u) x x - tangentialTerm R x (Hess u x) -
    thirdNormal R u x • CapillaryLp.outer x x
  have hs : A.IsHermitian := by
    exact ((D_Hess_symm hx' x).sub
      ((Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub
        (Matrix.isHermitian_hessianMatrix (cd3_to2 hx')))).sub
          ((outer_psd x).isHermitian.smul (by simp [IsSelfAdjoint]))
  have hform (a : E n) : form A a a = D3 u x x a a -
      (D2 u x x x / R^2 * ‖a‖^2 - D2 u x a a) - thirdNormal R u x * (⟪x,a⟫ * ⟪x,a⟫) := by
    simp only [A,tangentialTerm,form_sub,form_smul,form_D_Hess hx',form_Hess (cd3_to2 hx'),
      form_one,real_inner_self_eq_norm_sq,outer_form]
  have ht (a : E n) (ha : ⟪x,a⟫ = 0) : form A a a = 0 := by
    rw [hform,robin_tangent hR hu hr hx ha,ha]
    ring
  have hl : form A x x = 0 := by
    rw [hform,real_inner_self_eq_norm_sq,hx,thirdNormal]
    field_simp
    ring
  have hz := kills_mixed hx₀ hs ht hl (sigmaOperator k v x) (symbol_mirror hR hv hv' hkn hx)
  rw [normal_rim hkn _ hx]
  simp only [A,map_sub,map_smul,smul_eq_mul] at hz
  linarith

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## Cancellation of the third normal derivative -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {k : ℕ} {φ : E n → ℝ} {p q θ c δ C : ℝ}


open Matrix
open scoped Matrix.Norms.Elementwise

namespace Frozen

variable {P Q : Pair n → ℝ} {F : E n → Pair n} {L : Mat n →L[ℝ] ℝ}

def principalNormal (P : Pair n → ℝ) (z : Pair n) :=
  vertical P z (CapillaryLp.outer z.1 z.1)

def radialTerm (R : ℝ) (P : Pair n → ℝ) (z : Pair n) :=
  fderiv ℝ P z (z.1,0) + vertical P z (tangentialTerm R z.1 z.2) - P z

def boundaryTerm (R : ℝ) (P Q : Pair n → ℝ) (z : Pair n) :=
  principalNormal P z * radialTerm R Q z - principalNormal Q z * radialTerm R P z

theorem radial_identity (hR : 0 < R) (hu : C4 R u) (hr : Robin R u) (hx : ‖x‖ = R)
    (hp : ContDiff ℝ ∞ P) (hkn : k ≤ n) (he : vertical P (field u x) = sigmaOperator k u x) :
    radial (P ∘ field u) x = radialTerm R P (field u x) +
      thirdNormal R u x * principalNormal P (field u x) := by
  have hc := hu _ (mem_disk.mpr hx.le)
  rw [radial,fderiv_comp _ (hp.differentiable (by simp) _) (cd2_diff (field_reg hc)),
    ContinuousLinearMap.comp_apply]
  erw [field_first hc x]
  have hs : (x,fderiv ℝ (Hess u) x x) =
      (x,(0:Mat n)) + (0,fderiv ℝ (Hess u) x x) := by simp
  erw [hs,map_add,show fderiv ℝ P (field u x) (0,fderiv ℝ (Hess u) x x) =
    vertical P (field u x) (fderiv ℝ (Hess u) x x) from rfl,he,normal_derivative hR hu.c3 hr hu.c3.c2 hr hkn hx,
    radialTerm,principalNormal,he,normal_rim hkn _ hx]
  simp only [Function.comp_apply,field]
  exact (show ∀ a b c d : ℝ, a + (b + c) - d = a + b - d + c by intros; ring) _ _ _ _

theorem linear_radial (hR : 0 < R) (hu : C4 R u) (hr : Robin R u) (hx : ‖x‖ = R)
    (hv : ContDiff ℝ ∞ v) (hv' : Robin R v) (hkn : k ≤ n) :
    radial (linearOp (sigmaOperator k v) u) x = radialTerm R (linearJet k v) (field u x) +
      thirdNormal R u x * normal R k v x := by
  have hc := hu _ (mem_disk.mpr hx.le)
  have he := vertical_linear hv u x k
  rw [← linearJet_eval,radial,fderiv_comp _ ((linearJet_smooth hv k).differentiable (by simp) _)
    (cd2_diff (field_reg hc)),ContinuousLinearMap.comp_apply]
  erw [field_first hc x]
  have hs : (x,fderiv ℝ (Hess u) x x) =
      (x,(0:Mat n)) + (0,fderiv ℝ (Hess u) x x) := by simp
  erw [hs,map_add,show fderiv ℝ (linearJet k v) (field u x) (0,fderiv ℝ (Hess u) x x) =
    vertical (linearJet k v) (field u x) (fderiv ℝ (Hess u) x x) from rfl,he,
    normal_derivative hR hu.c3 hr (fun _ _ => (hv.of_le (by simp)).contDiffAt) hv' hkn hx,radialTerm,he]
  simp only [Function.comp_apply,field]
  exact (show ∀ a b c d : ℝ, a + (b + c) - d = a + b - d + c by intros; ring) _ _ _ _

theorem boundary_identity (hR : 0 < R) (hu : C4 R u) (hr : Robin R u) (hx : ‖x‖ = R)
    (hv : ContDiff ℝ ∞ v) (hv' : Robin R v) (hkn : k ≤ n) :
    normal R k u x * radial (linearOp (sigmaOperator k v) u) x -
      normal R k v x * radial (sigma k u) x =
    boundaryTerm R (equationJet n k) (linearJet k v) (field u x) := by
  have he := radial_identity hR hu hr hx (equationJet_smooth n k) hkn (vertical_eqn u x k)
  rw [equationJet_eval] at he
  have hf : principalNormal (equationJet n k) (field u x) = normal R k u x := by
    rw [principalNormal,vertical_eqn,normal_rim hkn _ hx]
    rfl
  have hg : principalNormal (linearJet k v) (field u x) = normal R k v x := by
    rw [principalNormal,vertical_linear hv,normal_rim hkn _ hx]
    rfl
  rw [he,linear_radial hR hu hr hx hv hv' hkn,boundaryTerm,hf,hg]
  ring

end Frozen

end CapillaryLp.DiskSpace

end

/-! ## Smoothness of the remaining boundary terms -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {k : ℕ} {φ : E n → ℝ} {p q θ c δ C : ℝ}


open Matrix
open scoped Matrix.Norms.Elementwise

namespace Frozen

variable {P Q : Pair n → ℝ} {F : E n → Pair n} {L : Mat n →L[ℝ] ℝ}

theorem outer_smooth (n : ℕ) : ContDiff ℝ ∞ (fun x : E n => CapillaryLp.outer x x) :=
  matrix_smooth fun i j => (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.mul
    (EuclideanSpace.proj j : E n →L[ℝ] ℝ).contDiff

theorem principalNormal_smooth (hp : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (principalNormal P) :=
  (vertical_smooth hp).clm_apply ((outer_smooth n).comp contDiff_fst)

theorem tangent_smooth (n : ℕ) (R : ℝ) :
    ContDiff ℝ ∞ (fun z : Pair n => tangentialTerm R z.1 z.2) := by
  have hh : ContDiff ℝ ∞ (fun z : Pair n => form z.2 z.1 z.1) := by
    simp only [← inner_act]
    exact (((action n).contDiff.comp contDiff_snd).clm_apply contDiff_fst).inner ℝ contDiff_fst
  exact (scale_smooth (Y:=Mat n) (hh.div_const _) contDiff_const).sub contDiff_snd

theorem radialTerm_smooth (R : ℝ) (hp : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (radialTerm R P) :=
  (((hp.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_fst.prodMk contDiff_const)).add
    ((vertical_smooth hp).clm_apply (tangent_smooth n R))).sub hp

theorem boundaryTerm_smooth (R : ℝ) (hp : ContDiff ℝ ∞ P) (hq : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (boundaryTerm R P Q) :=
  ((principalNormal_smooth hp).mul (radialTerm_smooth R hq)).sub
    ((principalNormal_smooth hq).mul (radialTerm_smooth R hp))

end Frozen

end CapillaryLp.DiskSpace

end
