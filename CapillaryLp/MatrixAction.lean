import CapillaryLp.Covariance
import CapillaryLp.JetSum

/-! # Congruence by a rank-one perturbation of the identity -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {H P Y Z : Mat n} {a b : E n}

def act (H : Mat n) (x : E n) : E n := WithLp.toLp 2 (H.mulVec x.ofLp)

def outer (x y : E n) : Mat n := vecMulVec x.ofLp y.ofLp

def symOuter (x y : E n) : Mat n := outer x y + outer y x

theorem inner_act (H : Mat n) (x y : E n) : ⟪act H x,y⟫ = form H x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  rfl

theorem act_add (H Y : Mat n) (x : E n) : act (H+Y) x = act H x + act Y x := by
  simp [act,add_mulVec]

theorem act_mul (H Y : Mat n) (x : E n) : act (H*Y) x = act H (act Y x) := by
  simp [act,Matrix.mulVec_mulVec]

theorem act_smul (t : ℝ) (H : Mat n) (x : E n) : act (t • H) x = t • act H x := by
  simp [act,smul_mulVec]

theorem act_one (x : E n) : act 1 x = x := by simp [act]

theorem act_outer (x y a : E n) : act (outer x y) a = ⟪y,a⟫ • x := by
  simp [act,outer,vecMulVec_mulVec,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]

theorem outer_form (x y a b : E n) : form (outer x y) a b = ⟪y,a⟫ * ⟪x,b⟫ := by
  rw [← inner_act,act_outer,real_inner_smul_left]

theorem outer_psd (x : E n) : (outer x x).PosSemidef := posSemidef_vecMulVec_self _

theorem symOuter_symm (x y : E n) : (symOuter x y).IsHermitian := by
  simp [symOuter,outer,IsHermitian,conjTranspose_eq_transpose_of_trivial,transpose_vecMulVec,
    add_comm]

theorem outer_deriv (hh : H.IsHermitian) (a b : E n) :
    (outer a b)ᵀ * H + H * outer a b = symOuter (act H a) b := by
  simp only [outer,symOuter,transpose_vecMulVec,mul_vecMulVec,vecMulVec_mul,act,
    WithLp.ofLp_toLp]
  rw [← mulVec_transpose,show Hᵀ = H from hh.isSymm,add_comm]

theorem congr_line (hh : H.IsHermitian) (a b : E n) :
    HasDerivAt (fun t : ℝ => (1 + t • outer a b)ᵀ * H * (1 + t • outer a b))
      (symOuter (act H a) b) 0 := by
  let J := outer a b
  have he (t : ℝ) : (1 + t • J)ᵀ * H * (1 + t • J) =
      H + t • symOuter (act H a) b + t^2 • (Jᵀ * H * J) := by
    rw [← outer_deriv hh]
    change (1 + t • J)ᵀ * H * (1 + t • J) =
      H + t • (Jᵀ * H + H * J) + t^2 • (Jᵀ * H * J)
    rw [transpose_add,transpose_one,transpose_smul,Matrix.add_mul,Matrix.one_mul,
      Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,
      Matrix.smul_mul,smul_add,smul_add,smul_smul,sq]
    abel
  exact (Jet.poly H (symOuter (act H a) b) (Jᵀ * H * J)).first.congr_of_eventuallyEq
    (Eventually.of_forall he)

theorem md_outer (hk : k ≤ n) (hh : H.IsHermitian) (hp : P.IsHermitian) (a b : E n) :
    k * slot k H P (symOuter (act H a) b) +
      ((n-k:ℕ):ℝ) * slot (n-k) P H (symOuter (act P a) b) =
      2 * ⟪b,a⟫ * md k H P := by
  have hd := md_hasDeriv hk (congr_line hh a b) (congr_line hp a b)
  simp only [zero_smul,add_zero,transpose_one,Matrix.one_mul,Matrix.mul_one] at hd
  have hl := (((hasDerivAt_id' (0:ℝ)).mul_const ⟪b,a⟫).const_add 1).pow 2
  have hg := hl.mul_const (md k H P)
  norm_num at hg
  refine hd.unique ((hg.congr_of_eventuallyEq ?_).congr_deriv ?_)
  · filter_upwards with t
    rw [md_congr,outer,det_rank_one]
  · ring

end CapillaryLp

