import CapillaryLp.CapConnection

/-! # The round connection in stereographic coordinates -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

variable {Y : E n → E (n+1)}

open scoped Pointwise

variable {r t : ℝ} {W : Set (E (n+1))}

namespace Wide

variable {a b z w₀ : E (n+1)} {c : ℝ} {D : Set (E (n+1))}

open Steiner

variable {Z : E n → E (n+1)}

variable {j : ℕ} {u₀ : Space n}

variable {Φ Ψ σ : E (n+1) → ℝ}

variable {a₁ b₁ c₁ : E n} {U : Fin n → E (n+1) → ℝ}


def roundMetric (x a b : E n) := ⟪fderiv ℝ stereo x a, fderiv ℝ stereo x b⟫

def roundConnection (x a b : E n) :=
  Function.invFun (fderiv ℝ stereo x) (D2V stereo x a b + roundMetric x a b • stereo x)

theorem stereo_cd2 (x : E n) : ContDiffAt ℝ 2 stereo x :=
  (stereo_smooth n).contDiffAt.of_le (by simp)

theorem round_metric_pos (x : E n) : (firstForm stereo x).PosDef := by
  refine pairMatrix_pd (fun a b => real_inner_comm _ _) (fun a ha => ?_)
  rw [real_inner_self_pos]
  exact (map_ne_zero_iff _ (stereo_rank x)).mpr ha

theorem stereo_normal_second (x a b : E n) :
    ⟪D2V stereo x a b,stereo x⟫ + roundMetric x a b = 0 := by
  have hd := (D2V_line (stereo_cd2 x) a b).inner ℝ
    (fderiv_line (cd2_diff (stereo_cd2 x)) a)
  have he := hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => stereo_orthogonal _ _))
  simp only [zero_smul,add_zero] at he
  rw [roundMetric,real_inner_comm (fderiv ℝ stereo x b),add_comm]
  exact he

theorem round_gauss (x a b : E n) :
    D2V stereo x a b = fderiv ℝ stereo x (roundConnection x a b) -
      roundMetric x a b • stereo x := by
  have he : ⟪D2V stereo x a b + roundMetric x a b • stereo x,stereo x⟫ = 0 := by
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,stereo_unit,one_pow,mul_one,
      stereo_normal_second]
  rw [eq_sub_iff_add_eq,roundConnection,Function.invFun_eq
    (tangent_range (stereo_unit x) (stereo_rank x) (stereo_orthogonal x) he)]

theorem round_connection_symm (x a b : E n) :
    roundConnection x a b = roundConnection x b a := by
  unfold roundConnection roundMetric D2V
  rw [((stereo_cd2 x).isSymmSndFDerivAt (by simp)).eq a b,real_inner_comm]

theorem round_connection_metric (x a b c : E n) :
    HasDerivAt (fun t : ℝ => roundMetric (x+t • a) b c)
      (roundMetric x (roundConnection x a b) c + roundMetric x b (roundConnection x a c)) 0 := by
  have hd := (D2V_line (stereo_cd2 x) a b).inner ℝ (D2V_line (stereo_cd2 x) a c)
  simp only [zero_smul,add_zero,round_gauss,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,stereo_orthogonal,real_inner_comm (fderiv ℝ stereo x c) (stereo x),
    mul_zero,sub_zero] at hd
  rw [add_comm]
  exact hd

def roundTau (s : E n → ℝ) (x a b : E n) :=
  D2 s x a b - fderiv ℝ s x (roundConnection x a b) + s x * roundMetric x a b

def roundTauWithin (R : ℝ) (s : E n → ℝ) (x a b : E n) :=
  fderivWithin ℝ (fderivWithin ℝ s (disk n R)) (disk n R) x a b -
    fderivWithin ℝ s (disk n R) x (roundConnection x a b) + s x * roundMetric x a b

theorem roundTauWithin_eq (hR : 0 < R) (hx : x ∈ disk n R) (hu : C2 R u)
    (h : EqOn u v (disk n R)) (a b : E n) :
    roundTauWithin R v x a b = roundTau u x a b := by
  have hh : EqOn (fderiv ℝ u) (fderivWithin ℝ v (disk n R)) (disk n R) :=
    fun _ hy => (disk_fderivWithin_eq hR hy (hu.diff hy) h).symm
  rw [roundTauWithin,disk_fderivWithin_eq hR hx (hu.diffD hx) hh,← hh hx,← h hx]
  rfl


end Wide

end CapillaryLp

