import CapillaryLp.Product
import CapillaryLp.MdOrder
import Mathlib.Analysis.Matrix.Normed

/-! # Commutation of the fourth derivatives of the affine support -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

abbrev Bil (n : ℕ) := E n →L[ℝ] E n →L[ℝ] ℝ
abbrev Tri (n : ℕ) := E n →L[ℝ] Bil n

abbrev D3 (u : E n → ℝ) (x : E n) := fderiv ℝ (D2 u) x
abbrev D4 (u : E n → ℝ) (x : E n) := fderiv ℝ (D3 u) x

def matOf (n : ℕ) : Bil n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun L => Matrix.of fun i j => L (e i) (e j)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def pairOf (a b : E n) : Bil n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun L => L a b
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def tripleOf (a b c : E n) : Tri n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun L => L a b c
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

section
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E n → F}

theorem D_linear (L : F →L[ℝ] G) (hf : DifferentiableAt ℝ f x) (a : E n) :
    fderiv ℝ (fun y => L (f y)) x a = L (fderiv ℝ f x a) := by
  exact congrArg (fun T : E n →L[ℝ] G => T a) (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

theorem D2_linear (L : F →L[ℝ] G) (hf : ContDiffAt ℝ 2 f x) (a b : E n) :
    D2V (fun y => L (f y)) x a b = L (D2V f x a b) := by
  have he := D2V_line (L.contDiff.contDiffAt.comp x hf) a b
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 (D2V_line hf a b)
  refine he.unique (hd.congr_of_eventuallyEq ?_)
  have ht : Tendsto (fun t : ℝ => x + t • a) (𝓝 0) (𝓝 x) := by
    simpa using (line_deriv x a 0).continuousAt.tendsto
  exact (ht.eventually (hf.eventually (by simp))).mono fun _ hy => D_linear L (cd2_diff hy) _

end

theorem cd3_to2 (hu : ContDiffAt ℝ 3 u x) : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
theorem cd4_to3 (hu : ContDiffAt ℝ 4 u x) : ContDiffAt ℝ 3 u x := hu.of_le (by norm_num)

theorem cd3_D2 (hu : ContDiffAt ℝ 3 u x) : ContDiffAt ℝ 1 (D2 u) x :=
  (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)

theorem cd4_D2 (hu : ContDiffAt ℝ 4 u x) : ContDiffAt ℝ 2 (D2 u) x :=
  (hu.fderiv_right (m := 3) (by norm_num)).fderiv_right (by norm_num)

theorem cd3_Hess (hu : ContDiffAt ℝ 3 u x) : ContDiffAt ℝ 1 (Hess u) x :=
  (matOf n).contDiff.contDiffAt.comp x (cd3_D2 hu)

theorem cd4_Hess (hu : ContDiffAt ℝ 4 u x) : ContDiffAt ℝ 2 (Hess u) x :=
  (matOf n).contDiff.contDiffAt.comp x (cd4_D2 hu)

theorem cd4_pair (hu : ContDiffAt ℝ 4 u x) (a b : E n) :
    ContDiffAt ℝ 2 (fun z => D2 u z a b) x :=
  (pairOf a b).contDiff.contDiffAt.comp x (cd4_D2 hu)

theorem D_Hess (hu : ContDiffAt ℝ 3 u x) (a : E n) :
    fderiv ℝ (Hess u) x a = matOf n (D3 u x a) :=
  D_linear (matOf n) ((cd3_D2 hu).differentiableAt one_ne_zero) a

theorem D_pair (hu : ContDiffAt ℝ 3 u x) (a b c : E n) :
    fderiv ℝ (fun z => D2 u z b c) x a = D3 u x a b c :=
  D_linear (pairOf b c) ((cd3_D2 hu).differentiableAt one_ne_zero) a

theorem D_triple (hu : ContDiffAt ℝ 4 u x) (a b c d : E n) :
    fderiv ℝ (fun z => D3 u z b c d) x a = D4 u x a b c d :=
  D_linear (tripleOf b c d) (cd2_diffD (cd4_D2 hu)) a

theorem D3_left (hu : ContDiffAt ℝ 3 u x) (a b : E n) :
    D3 u x a b = D3 u x b a :=
  ((hu.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)).eq _ _

theorem D3_right (hu : ContDiffAt ℝ 3 u x) (a b c : E n) :
    D3 u x a b c = D3 u x a c b := by
  have he : (fun y => D2 u y b c) =ᶠ[𝓝 x] fun y => D2 u y c b :=
    (hu.eventually (by simp)).mono fun _ hy => (hy.isSymmSndFDerivAt (by norm_num)).eq b c
  rw [← D_pair hu,← D_pair hu,he.fderiv_eq]

theorem D4_left (hu : ContDiffAt ℝ 4 u x) (a b : E n) :
    D4 u x a b = D4 u x b a :=
  ((cd4_D2 hu).isSymmSndFDerivAt (by simp)).eq _ _

theorem D4_middle (hu : ContDiffAt ℝ 4 u x) (a b c d : E n) :
    D4 u x a b c d = D4 u x a c b d := by
  have he : (fun y => D3 u y b c d) =ᶠ[𝓝 x] fun y => D3 u y c b d :=
    (hu.eventually (by simp)).mono fun _ hy => congrArg (fun T => T d) (D3_left (cd4_to3 hy) b c)
  rw [← D_triple hu,← D_triple hu,he.fderiv_eq]

theorem D4_right (hu : ContDiffAt ℝ 4 u x) (a b c d : E n) :
    D4 u x a b c d = D4 u x a b d c := by
  have he : (fun y => D3 u y b c d) =ᶠ[𝓝 x] fun y => D3 u y b d c :=
    (hu.eventually (by simp)).mono fun _ hy => D3_right (cd4_to3 hy) _ _ _
  rw [← D_triple hu,← D_triple hu,he.fderiv_eq]

theorem D4_pairs (hu : ContDiffAt ℝ 4 u x) (a b c d : E n) :
    D4 u x a b c d = D4 u x c d a b := by
  rw [D4_middle hu,D4_left hu a c,D4_right hu c a,D4_middle hu c a]

theorem Hess_commute (hu : ContDiffAt ℝ 4 u x) (a b : E n) :
    D2V (Hess u) x a b = Hess (fun z => D2 u z a b) x := by
  have he : D2V (Hess u) x a b = matOf n (D4 u x a b) :=
    D2_linear (matOf n) (cd4_D2 hu) a b
  rw [he]
  ext i j
  rw [Hess_apply]
  exact (D4_pairs hu a b (e i) (e j)).trans
    (D2_linear (pairOf a b) (cd4_D2 hu) (e i) (e j)).symm

theorem linear_commute (hu : ContDiffAt ℝ 4 u x) (L : Mat n →L[ℝ] ℝ) (a b : E n) :
    D2 (fun y => L (Hess u y)) x a b = L (Hess (fun z => D2 u z a b) x) :=
  (D2_linear L (cd4_Hess hu) a b).trans (congrArg L (Hess_commute hu a b))


end CapillaryLp

