import CapillaryLp.RankTest

/-! # The second derivative of the operator at a contact point -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise


variable {k : ℕ} {a b : E n} {d q θ : ℝ} {φ f s ψ : E n → ℝ}


theorem dd_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} {p : F} (hg : ContDiffAt ℝ 2 g p) (a b : F) :
    DD g p a a - DD g p b b = DD g p (a+b) (a-b) := by
  have he : DD g p b a = DD g p a b := (hg.isSymmSndFDerivAt (by simp)).eq _ _
  simp [he]

def thirdPart (x a : E n) (t : ℝ) (z : E n) :=
  D2 w x a a • z + t • act (fderiv ℝ (Hess w) x a) a

def firstPart (x a : E n) (t : ℝ) (z : E n) :=
  symOuter (thirdPart x a t z + thirdPart x a t z) (drift x) +
    t • symOuter (act (Hess w x) a) (fderiv ℝ drift x a)

def expansion (k : ℕ) (u : E n → ℝ) (x a : E n) (r t : ℝ) (z : E n) : ℝ :=
  let p := (x,Hess u x)
  let B := fderiv ℝ (Hess u) x a
  let O := omitted x a t z
  DD (operator k) p (a,B+B) (0,t • correction x (Hess w x) a) +
    fderiv ℝ (operator k) p (0,firstPart x a t z) +
    DD (operator k) p (0,B+B-r • O) (0,O)

theorem symOuter_smul_right (x y : E n) (r : ℝ) :
    symOuter x (r • y) = r • symOuter x y :=
  map_smul (symTensor n x) r y

theorem omitted_smul (x a : E n) (r t : ℝ) (z : E n) :
    omitted x a (r*t) (r • z) = r • omitted x a t z := by
  rw [omitted,omitted,symOuter_smul_right,real_inner_smul_left,mul_div_assoc,
    smul_sub,smul_add,smul_smul,smul_smul]

theorem firstPart_smul (x a : E n) (r t : ℝ) (z : E n) :
    firstPart x a (r*t) (r • z) = r • firstPart x a t z := by
  have he : thirdPart x a (r*t) (r • z) = r • thirdPart x a t z := by
    rw [thirdPart,thirdPart,smul_comm (D2 w x a a),smul_add,smul_smul,smul_smul]
  rw [firstPart,firstPart,he,← smul_add,symOuter_smul,smul_add r (symOuter _ _),smul_smul]

theorem pair_scale (Y : Mat n) (r : ℝ) :
    ((0:E n),r • Y) = r • ((0:E n),Y) := by simp

theorem RankEquation.expansion_eq (h : RankEquation R k d f u) (hx : x ∈ disk n R)
    (ht : LowerTest u ψ x a) {r t : ℝ} {z : E n} (hp : ψ x = r*t)
    (hz : gradient ψ x = r • z) :
    rankError k u ψ x a = r * expansion k u x a r t z := by
  let H := Hess u x
  let B := fderiv ℝ (Hess u) x a
  let O := omitted x a (ψ x) (gradient ψ x)
  let Q := DD (operator k) (x,H)
  have hc := h.reg.c3 _ hx
  have hb := D_Hess_symm hc a
  have he := DD_operator_x h.dim.le (h.psd hx).isHermitian (h.level _ hx) a a (hb.add hb)
  rw [act_add,ht.third_bound hc,ht.principal (cd3_to2 hc),symOuter_smul,correction,
    ht.principal (cd3_to2 hc),symOuter_smul] at he
  have hd : ContDiffAt ℝ 2 (operator k) (x,H) := recipSigma_cd (h.level _ hx)
  have h1 : Q (a,B) (a,B) - Q (0,B) (0,B) = Q (a,B+B) (a,0) := by
    rw [show Q = DD (operator k) (x,H) from rfl,dd_sub hd]
    simp
  have h2 : Q (0,B) (0,B) - Q (0,B-O) (0,B-O) = Q (0,B+B-O) (0,O) := by
    rw [show Q = DD (operator k) (x,H) from rfl,dd_sub hd]
    simp [← add_sub_assoc]
  have h3 : rankError k u ψ x a =
      Q (a,B+B) (0,ψ x • correction x (Hess w x) a) +
        fderiv ℝ (operator k) (x,H) (0,firstPart x a (ψ x) (gradient ψ x)) +
        Q (0,B+B-O) (0,O) := by
    change Q (a,B) (a,B) - Q (0,B-O) (0,B-O) = _
    rw [← sub_add_sub_cancel _ (Q (0,B) (0,B)),h1,h2]
    exact congrArg (· + Q (0,B+B-O) (0,O)) he
  have ho : O = r • omitted x a t z := by
    dsimp only [O]
    rw [hp,hz,omitted_smul]
  rw [h3,ho,hp,hz,firstPart_smul,← smul_smul r t,pair_scale _ r,pair_scale _ r,pair_scale _ r,
    map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,← mul_add,← mul_add]
  rfl


end CapillaryLp

