import CapillaryLp.ConvexPath

/-! # Interpolation from the density of a round cap -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}
variable {k : ℕ} {a b t p q θ : ℝ} {φ f g : E n → ℝ}

def recover (k : ℕ) (q : ℝ) (f : E n → ℝ) (x : E n) := f x ^ (-(q+k-1))

theorem recover_transform (hk : 1 ≤ k) (hq : 1 ≤ q) (hφ : 0 < φ x) :
    recover k q (transform k q φ) x = φ x := by
  have he : 0 < q + k - 1 := by linarith [(show (1:ℝ) ≤ k by exact_mod_cast hk)]
  rw [recover,transform,← Real.rpow_mul hφ.le,neg_mul_neg,div_mul_cancel₀ _ he.ne',Real.rpow_one]

theorem transform_recover (hk : 1 ≤ k) (hq : 1 ≤ q) (hf : 0 < f x) :
    transform k q (recover k q f) x = f x := by
  have he : 0 < q + k - 1 := by linarith [(show (1:ℝ) ≤ k by exact_mod_cast hk)]
  rw [transform,recover,← Real.rpow_mul hf.le,neg_mul_neg,mul_comm (q+k-1),
    div_mul_cancel₀ _ he.ne',Real.rpow_one]

def exponent (p t : ℝ) := 1 + t * (p-1)

theorem exponent_cd (p : ℝ) : ContDiff ℝ ∞ (exponent p) := by
  unfold exponent
  fun_prop

theorem exponent_range (hp : 1 ≤ p) (ht : t ∈ Icc (0:ℝ) 1) : exponent p t ∈ Icc 1 p := by
  unfold exponent
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr hp))
  · linarith only [mul_le_of_le_one_left (sub_nonneg.mpr hp) ht.2]

theorem exponent_above (hp : 1 < p) (ht : t ∈ Icc (0:ℝ) 1) (hne : t ≠ 0) : 1 < exponent p t :=
  lt_add_of_pos_right _ (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm hne)) (sub_pos.mpr hp))

def initial (n k : ℕ) := (n.choose k:ℝ) ^ (-(1 / ((1:ℝ) + k - 1)))

theorem initial_pos (hkn : k ≤ n) : 0 < initial n k :=
  Real.rpow_pos_of_pos (by exact_mod_cast Nat.choose_pos hkn) _

def interpolate (k : ℕ) (p : ℝ) (f : E n → ℝ) (t : ℝ) :=
  recover k (exponent p t) (blend (initial n k) f t)

theorem interpolate_start (hk : 1 ≤ k) (hkn : k ≤ n) (p R : ℝ) (f : E n → ℝ) :
    interpolate k p f 0 = roundData R k 1 := by
  have he : blend (initial n k) f 0 = transform k 1 (fun _ => (n.choose k:ℝ)) := by
    ext x; simp [blend,initial,transform]
  ext x
  rw [interpolate,he,show exponent p 0 = 1 by simp [exponent],
    recover_transform hk le_rfl (by exact_mod_cast Nat.choose_pos hkn)]
  simp [roundData]

theorem interpolate_end (hk : 1 ≤ k) (hp : 1 ≤ p) (hφ : Positive R φ)
    (he : EqOn f (transform k p φ) (disk n R)) :
    EqOn (interpolate k p f 1) φ (disk n R) := by
  intro x hx
  have ht := recover_transform hk hp (hφ x hx)
  simpa [interpolate,recover,blend,exponent,he hx] using ht

theorem interpolate_pos (hkn : k ≤ n) (ht : t ∈ Icc (0:ℝ) 1) (hf : Positive R f) :
    Positive R (interpolate k p f t) :=
  fun _ hx => Real.rpow_pos_of_pos (blend_pos (initial_pos hkn) ht hf _ hx) _

theorem interpolate_even (he : EvenOn R f) (k : ℕ) (p t : ℝ) :
    EvenOn R (interpolate k p f t) := by
  intro x hx
  simp [interpolate,recover,blend,he _ hx]

theorem interpolate_near (hkn : k ≤ n) (ht : t ∈ Icc (0:ℝ) 1) (hf : Positive R f)
    (hd : ContDiff ℝ ∞ f) (hx : x ∈ disk n R) (p : ℝ) :
    DiskSpace.SmoothNear (Function.uncurry (interpolate k p f)) (t,x) := by
  let F : ℝ × E n → ℝ := Function.uncurry (blend (initial n k) f)
  have hc : ContDiff ℝ ∞ F := by
    unfold F Function.uncurry blend
    fun_prop
  have he : ContDiff ℝ ∞ (fun z : ℝ × E n => -(exponent p z.1 + (k:ℝ) - 1)) := by
    have := exponent_cd p
    fun_prop
  have hp : 0 < F (t,x) := blend_pos (initial_pos hkn) ht hf x hx
  filter_upwards [hc.continuous.continuousAt.eventually (lt_mem_nhds hp)] with z hz
  exact hc.contDiffAt.rpow he.contDiffAt (show 0 < F z from hz).ne'

end CapillaryLp

