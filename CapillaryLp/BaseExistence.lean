import CapillaryLp.LinearBounds
import CapillaryLp.Approximation

/-! # Passage to the limit in the constant-coefficient problem -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

open PolynomialData
variable {A : E n → DualMat n} {c : E n → ℝ} {T : Lin n R α}

variable {k : ℕ}

theorem value_hess (hR : 0 < R) (v : Solution n R α) (p : disk n R) :
    (lift v p, Hess (lift v) p) = ((v.val p).1,matOf n (v.val p).2.2) := by
  rw [jet_at hR v p]
  exact Prod.ext rfl (matOf_Hess _ _).symm

theorem limit_equation (hR : 0 < R) (h : Represents T A c) (hb : β ≤ α)
    {z : Solution n R α} {v : ℕ → Solution n R α}
    (ht : Tendsto (fun j => inclusion hb (v j)) atTop (𝓝 (inclusion hb z))) (p : disk n R) :
    Tendsto (fun j => (T (v j)).val p) atTop (𝓝 ((T z).val p)) := by
  let F (d : Fields n) := A p (matOf n d.2.2) - c p * d.1
  have hc : Continuous F :=
    ((A p).continuous.comp ((matOf n).continuous.comp (continuous_snd.comp continuous_snd))).sub
      (continuous_const.mul continuous_fst)
  have he (u : Solution n R α) : (T u).val p = F (u.val p) := by
    rw [← raw_coe,h.equation _ _ p.2,jet_at hR u p]
    simp [F,matOf_Hess]
  simp_rw [he]
  have hi := eval_limit ht p
  simp only [inclusion_at] at hi
  exact (hc.tendsto _).comp hi

def Base (T : Lin n R α) (k : ℕ) : Prop :=
  ∀ v : Solution n R α, ∀ p : disk n R,
    (T v).val p = (k:ℝ) * baseForm n k (Hess (lift v) p)

theorem Base.polynomial (h : Base T k) (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hR : 0 < R) (ha : α ≤ 1) {f : E n → ℝ} {m : ℕ} (hf : f ∈ evenPoly n m) :
    ∃ v, ∀ p : disk n R, (T v).val p = f p := by
  obtain ⟨u,hu,hr,he⟩ := polynomial_solution hn hk hR
    ((evenPoly n m).smul_mem (k:ℝ)⁻¹ hf)
  have hc (x : E n) : ContDiffAt ℝ 3 u x :=
    ((even_smooth hu).of_le (by simp : (3:WithTop ℕ∞) ≤ ∞)).contDiffAt
  obtain ⟨v,hv⟩ := bundle_c3 ha (fun _ _ => hc _) hr (fun x _ => even_reflect hu x)
  have hu' : C2 R u := fun x _ => cd3_to2 (hc x)
  refine ⟨v,fun p => ?_⟩
  rw [h v p,disk_Hess_eq hR (lift_c2 hR v) hu' hv p.2,he,Pi.smul_apply,smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity : (k : ℝ) ≠ 0)]

theorem Base.surjective (h : Base T k) (hn : 2 ≤ n) (hk : 1 ≤ k) (hR : 0 < R)
    (hα : 0 < α) (ha : α ≤ 1) (hr : Represents T A c)
    {C : ℝ} (hc : 0 < C) (hC : ∀ v, ‖v‖ ≤ C * ‖T v‖) : Function.Surjective T := by
  intro f
  obtain ⟨B,p,hp,hb,hb',ht⟩ := polynomial_approximation hR hα ha (raw_holder f.val) (even f)
  choose v hv using fun j => h.polynomial hn hk hR ha (hp j)
  have hbv (j : ℕ) : ‖v j‖ ≤ C * (B+B:ℝ) := by
    refine (hC _).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    refine HolderSpace.norm_le_of_norm_le_of_holderWith (f:=(T (v j)).val) B.coe_nonneg
      (fun x => ?_) ?_
    · rw [hv j,Real.norm_eq_abs]
      exact hb' _ _ x.2
    · have he : ((T (v j)).val : disk n R → ℝ) = (disk n R).domRestrict (p j) := funext (hv j)
      rw [he]
      exact (hb j).holderWith
  obtain ⟨z,w,hw,hz⟩ := bounded_subsequence hα hbv
  refine ⟨z,Subtype.ext (HolderSpace.ext fun x => ?_)⟩
  have he := (ht _ x.2).comp hw.tendsto_atTop
  rw [raw_coe] at he
  exact tendsto_nhds_unique (limit_equation hR hr hα.le (v:=v ∘ w) hz x)
    (he.congr fun j => (hv _ _).symm)

end CapillaryLp.DiskSpace

