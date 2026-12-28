import CapillaryLp.AF
import CapillaryLp.Variation

/-! # The capillary mixed area integral -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody

variable {k : ℕ}

def area (k : ℕ) (u : E n → ℝ) (x : E n) := mixedHess k u w x

def sigma (k : ℕ) (u : E n → ℝ) (x : E n) :=
  (n.choose k : ℝ) * area k u x / (Hess w x).det

def pairing (R : ℝ) (k : ℕ) (v u : E n → ℝ) :=
  ∫ x in disk n R, v x * area k u x

def Positive (R : ℝ) (u : E n → ℝ) : Prop := ∀ x ∈ disk n R, 0 < u x

theorem model_positive (n : ℕ) (hR : 0 < R) : Positive R (model (n := n) R) :=
  fun x _ => model_pos hR x

theorem w_reg (n : ℕ) (R : ℝ) : C2 R (w (n := n)) :=
  fun _ _ => (w_smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt

theorem area_pos (hu : Cap R u) (k : ℕ) (hx : x ∈ disk n R) : 0 < area k u x :=
  md_pos (hu.Hess_posDef hx) (Hess_w_pos x) k

theorem area_cont (hu : C2 R u) (k : ℕ) : ContinuousOn (area k u) (disk n R) :=
  mixedHess_cont hu (w_reg n R) k

theorem pairing_mv (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hv : Cap R v)
    (hp : Positive R v) (hk : k ≤ n) :
    pairing R k v u = (n+1 : ℝ) *
      firstMV (solid R v) (copies n k (solid R u) (solid R (model R))) := by
  rw [mixed_volume hn hR hu (model_cap n R) hv hp hk]
  simp [pairing,area,mixedHess]

theorem pairing_pos (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hv : Cap R v)
    (hpu : Positive R u) (hpv : Positive R v) (hk : k ≤ n) :
    0 < pairing R k v u := by
  rw [pairing_mv hn hR hu hv hpv hk]
  refine mul_pos (by positivity) (mixedVolume_pos_of_nonempty_interior ?_)
  intro i
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero]; exact solid_interior hn hR hv hpv
  | succ i =>
    rw [Fin.cons_succ,copies]
    split
    · exact solid_interior hn hR hu hpu
    · exact solid_interior hn hR (model_cap n R) (model_positive n hR)

theorem pairing_af (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hv : Cap R v)
    (hpu : Positive R u) (hpv : Positive R v) (hk : k ≤ n) :
    pairing R k u u ^ k * pairing R k v v ≤ pairing R k v u ^ (k+1) := by
  rw [pairing_mv hn hR hu hu hpu hk,pairing_mv hn hR hv hv hpv hk,
    pairing_mv hn hR hu hv hpv hk,mul_pow,mul_pow,pow_succ (n+1:ℝ)]
  have h := af_power (solid_interior hn hR hv hpv) (solid_interior hn hR hu hpu)
    (solid_interior hn hR (model_cap n R) (model_positive n hR)) hk
  unfold firstMV
  convert mul_le_mul_of_nonneg_left h (show 0 ≤ (n+1:ℝ)^k * (n+1:ℝ) by positivity) using 1
  ring

theorem pairing_model (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hp : Positive R u) (hk : k < n) :
    pairing R (k+1) (model R) u = pairing R k u u := by
  rw [pairing_mv hn hR hu (model_cap n R) (model_positive n hR) hk,
    pairing_mv hn hR hu hu hp hk.le]
  congr 1
  cases n with
  | zero => omega
  | succ m =>
    let A := solid R u
    let B : Solid (m+2) := solid R (model R)
    change firstMV B (copies (m+1) (k+1) A B) = firstMV A (copies (m+1) k A B)
    rw [copies_succ,firstMV,cons_swap mixedVolume_comp_perm]
    have hl : k ≤ m := by omega
    let F (X : Fin (m+1) → Solid (m+2)) := firstMV A X
    have hs : ∀ X (σ : Equiv.Perm (Fin (m+1))), F (X ∘ σ) = F X :=
      cons_symm mixedVolume_comp_perm A
    change F (Fin.cons B (copies m k A B)) = F (copies (m+1) k A B)
    rw [copies_rev hs k (by omega) A B, show m+1-k = (m-k)+1 by omega,copies_succ]
    exact copies_rev (F := fun X => F (Fin.cons B X)) (cons_symm hs B) k hl A B


end CapillaryLp

