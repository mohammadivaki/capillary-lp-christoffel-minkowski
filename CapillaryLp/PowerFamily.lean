import CapillaryLp.SmoothPath
import CapillaryLp.RankEquation

/-! # The prescribed densities on the interval [1,p] in Section 6 -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {k : ℕ} {a b p q θ : ℝ} {φ : E n → ℝ}

/-- The prescribed density at exponent q. -/
def psi (k : ℕ) (p : ℝ) (φ : E n → ℝ) (q : ℝ) (x : E n) :=
  φ x ^ ((q + k - 1) / (p + k - 1))

theorem psi_pos (hφ : Positive R φ) (k : ℕ) (p q : ℝ) : Positive R (psi k p φ q) :=
  fun _ hx => Real.rpow_pos_of_pos (hφ _ hx) _

theorem psi_smooth (hφ : Smooth R φ) (hpos : Positive R φ) (k : ℕ) (p q : ℝ) :
    Smooth R (psi k p φ q) :=
  fun _ hx => (hφ _ hx).rpow_const_of_ne (hpos _ hx).ne'

theorem add_k_pos (hk : 1 ≤ k) (hq : 1 ≤ q) : 0 < q + k - 1 := by
  linarith [(show (1:ℝ) ≤ k by exact_mod_cast hk)]

theorem psi_end (hk : 1 ≤ k) (hp : 1 ≤ p) (φ : E n → ℝ) : psi k p φ p = φ := by
  ext x
  rw [psi,div_self (add_k_pos hk hp).ne',Real.rpow_one]

theorem psi_start (k : ℕ) (p : ℝ) (φ : E n → ℝ) (x : E n) :
    psi k p φ 1 x = φ x ^ ((k:ℝ) / (p + k - 1)) := by
  rw [psi,show 1+(k:ℝ)-1 = k by ring]

theorem psi_transform (hk : 1 ≤ k) (hp : 1 ≤ p) (hq : 1 ≤ q) (hφ : 0 < φ x) :
    transform k q (psi k p φ q) x = transform k p φ x := by
  rw [transform,psi,transform,← Real.rpow_mul hφ.le]
  congr 1
  have ha := add_k_pos hk hp
  have hb := add_k_pos hk hq
  field_simp

theorem Admissible.psi_transform_near (h : Admissible θ k p φ) (hk : 1 ≤ k) (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hx : x ∈ disk n (Real.tan θ)) :
    transform k q (psi k p φ q) =ᶠ[𝓝 x] transform k p φ := by
  filter_upwards [(h.smooth _ hx).continuousAt.eventually (lt_mem_nhds (h.pos _ hx))] with z hz
  exact psi_transform hk hp hq hz

theorem Admissible.power (h : Admissible θ k p φ) (hk : 1 ≤ k) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Admissible θ k q (psi k p φ q) := by
  refine ⟨psi_smooth h.smooth h.pos _ _ _,psi_pos h.pos _ _ _,?_,?_,?_⟩
  · intro x hx
    rw [psi,psi,h.even _ hx]
  · intro x hx a
    have he := h.psi_transform_near hk hp hq hx
    rw [tau,covHess,D2,(he.fderiv (𝕜:=ℝ)).fderiv_eq,he.fderiv_eq,he.eq_of_nhds]
    exact h.convex _ hx _
  · intro x hx
    have he := h.psi_transform_near hk hp hq (mem_disk.mpr hx.le)
    rw [he.fderiv_eq,he.eq_of_nhds]
    exact h.conormal _ hx

theorem psi_joint (hφ : Smooth R φ) (hpos : Positive R φ) (k : ℕ) (p q : ℝ)
    (hx : x ∈ disk n R) : ContDiffAt ℝ ∞ (Function.uncurry (psi k p φ)) (q,x) := by
  have he : ContDiff ℝ ∞ (fun z : ℝ × E n => (z.1 + (k:ℝ) - 1) / (p + k - 1)) := by
    simp only [div_eq_mul_inv]
    fun_prop
  exact ((hφ _ hx).comp (q,x) contDiffAt_snd).rpow he.contDiffAt (hpos _ hx).ne'

theorem psi_path (hφ : Smooth R φ) (hpos : Positive R φ) (k : ℕ) (p : ℝ) :
    SmoothPath R p (Icc 1 p) id (psi k p φ) where
  compact := isCompact_Icc
  range := fun _ h => h
  exponent := fun _ _ => contDiffAt_id
  data := fun _ _ _ hx => (psi_joint hφ hpos k p _ hx).of_le (by simp)
  pos := fun _ _ => psi_pos hpos _ _ _
  power := fun _ _ => contDiffAt_id
  prescribed := fun _ _ _ hx => psi_joint hφ hpos k p _ hx

end CapillaryLp

