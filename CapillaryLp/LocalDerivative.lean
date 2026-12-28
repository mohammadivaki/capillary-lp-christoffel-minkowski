import CapillaryLp.LocalOperator
import CapillaryLp.Punctured

/-! # Linearization in the zero Dirichlet space -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace.Interior

variable {n : ℕ} {R r : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {a : ℝ} {u f g : E n → ℝ} {v : Solution n R α} {z : LocalH n r β (Record n)}

abbrev LocalLin (n : ℕ) (r : ℝ) (β : ℝ≥0) :=
  ZeroData n r β →L[ℝ] LocalH n r β ℝ

def localD (k : ℕ) (a : ℝ) (z : LocalH n r β (Record n)) (hb : β ≤ 1) : LocalLin n r β :=
  fderiv ℝ (post (equation k a)) z ∘L encode hb

theorem mem_large (hr : r ≤ R) (p : subball n r) : p.val ∈ disk n R :=
  mem_disk.mpr ((mem_subball.mp p.2).le.trans hr)

theorem localD_apply (hk : k ≤ n) (hr : r ≤ R) (hb : β ≤ 1)
    (hu : Positive R u) (hc : ContinuousOn (fields g u) (disk n R))
    (he : ∀ p : subball n r, z p = fields g u p)
    (q : ZeroData n r β) (hf : ∀ p : subball n r, f p = q.val p) (p : subball n r) :
    localD k a z hb q p = leading k a (coefficients u p) (Hess f p) -
      orderZero k a (coefficients u p) * f p := by
  obtain ⟨hd,ha⟩ := equation_smooth (z:=z) k a hu hc
    (fun p => ⟨_,mem_large hr p,(he p).symm⟩)
  let F (t : ℝ) := z + t • encode hb q
  have hF : HasDerivAt F (encode hb q) 0 := affine_deriv _ _
  have hz : F 0 = z := by simp [F]
  have ht := hF.continuousAt.tendsto
  rw [hz] at ht
  have h' : HasFDerivAt (post (equation k a)) (fderiv ℝ (post (equation k a)) z) (F 0) := by
    rw [hz]
    exact (hd.differentiableAt (by simp)).hasFDerivAt
  have hj := (HolderSpace.evalCLM (Y:=ℝ) p).hasFDerivAt.comp_hasDerivAt 0
    (h'.comp_hasDerivAt 0 hF)
  refine hj.unique ((equation_deriv hk (hu _ (mem_large hr p)) g f a).congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually ha] with t hs
  change post (equation k a) (F t) p = _
  rw [hs p]
  simp only [F,HolderSpace.add_apply,HolderSpace.smul_apply,encode_eq hb q hf,he]

structure EllipticOn (R : ℝ) (α : ℝ≥0) (A : E n → DualMat n) (c : E n → ℝ) : Prop where
  holder : Holds α A (disk n R)
  lower : Holds α c (disk n R)
  pos : ∀ x ∈ disk n R, ∀ b : E n, b ≠ 0 → 0 < A x (CapillaryLp.outer b b)
  nonneg : ∀ x ∈ disk n R, 0 ≤ c x

theorem linearized_elliptic (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hα : 0 < α) (hle : α ≤ 1) (ha : 0 ≤ a) (h : Level k a g v) :
    EllipticOn R α (leading k a ∘ coefficients (lift v)) (orderZero k a ∘ coefficients (lift v)) := by
  have hc : Holds α (coefficients (lift v)) (disk n R) := by
    have hw : Holds α (Hess w) (disk n R) :=
        holds_c1 hle (disk_compact _ _) (fun _ _ => cd3_Hess (w_smooth.of_le (by simp)).contDiffAt)
    exact (lift_holds _).prod ((Hess_holds hR _).prod hw)
  have hp (x : E n) (hx : x ∈ disk n R) : 0 < area k (lift v) x := by
    rw [h.eq _ hx]
    exact mul_pos (h.rhs _ hx) (Real.rpow_pos_of_pos (h.pos _ hx) _)
  refine ⟨hc.comp hα (disk_compact _ _) (fun _ hx => leading_cd k a (h.pos _ hx)),
    hc.comp hα (disk_compact _ _) (fun _ hx => orderZero_cd k a (h.pos _ hx)),?_,?_⟩
  · intro x hx b hb
    rw [Function.comp_apply,leading_apply hkn.le]
    exact mul_pos (Real.rpow_pos_of_pos (h.pos _ hx) _)
      (mul_pos (by positivity) (slot_pos_weak hk hkn (h.hess_psd hR hx)
        (Hess_w_pos _) (hp _ hx) hb))
  · intro x hx
    exact mul_nonneg (Real.rpow_pos_of_pos (h.pos _ hx) _).le (mul_nonneg ha
      (div_pos (hp _ hx) (h.pos _ hx)).le)

end CapillaryLp.DiskSpace.Interior

