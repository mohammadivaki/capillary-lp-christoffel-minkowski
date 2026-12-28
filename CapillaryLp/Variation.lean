import CapillaryLp.Solid
import CapillaryLp.Permutation
import CapillaryLp.Steiner
import PaperLib.Geometry.Convex.MixedVolume.Properties

/-! # The mixed volume formula in the affine chart -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Finset

theorem volume_poly (hn : 1 ≤ n) (A B : Solid n) {t : ℝ} (ht : 0 ≤ t) :
    volume.real ((B + t • A : Solid n) : Set (E n)) =
      ∑ j ∈ range (n+1), (n.choose j : ℝ) * mixedVolume (copies n j A B) * t^j := by
  rw [← mixedVolume_const hn]
  exact binomial mixedVolume_comp_perm (fun X i => by
    rw [mixedVolume_update_add,mixedVolume_update_smul _ _ ht])

theorem volume_diff_poly (A B : Solid (n+1)) {t : ℝ} (ht : 0 ≤ t) :
    volume.real ((B + t • A : Solid (n+1)) : Set (E (n+1))) -
      volume.real (B : Set (E (n+1))) =
        (∑ j ∈ range (n+1), ((n+1).choose (j+1) : ℝ) *
          mixedVolume (copies (n+1) (j+1) A B) * t^j) * t := by
  rw [volume_poly (by omega) _ _ ht,Finset.sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,pow_zero,mul_one,copies_zero,
    mixedVolume_const (show 1 ≤ n+1 by omega),add_sub_cancel_right]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_succ,← mul_assoc]

theorem first_variation (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hv : Cap R v)
    (hp : ∀ x ∈ disk n R, 0 < v x) :
    (n+1 : ℝ) * mixedVolume (Fin.cons (solid R v) (fun _ : Fin n => solid R u)) =
      ∫ x in disk n R, v x * (Hess u x).det := by
  let a (j : ℕ) := ((n+1).choose (j+1) : ℝ) *
    mixedVolume (copies (n+1) (j+1) (solid R v) (solid R u))
  let b (j : ℕ) := (n.choose j : ℝ) * (∫ x in disk n R, v x * mixedHess j v u x) / (j+1:ℝ)
  have he (t : ℝ) (ht : 0 < t) :
      ∑ j ∈ range (n+1), a j * t^j = ∑ j ∈ range (n+1), b j * t^j := by
    have h := sweep_volume_diff hn hR hu.reg hv.reg hp
      (fun _ hc => hu.add (hv.smul hc)) ht
    rw [← solid_vol hn hR (hu.add (hv.smul ht)),← solid_vol hn hR hu,
      solid_add hn hR hu (hv.smul ht),solid_smul hn hR hv ht,volume_diff_poly _ _ ht.le,
      integrate_sweep hu.reg hv.reg (Subset.refl _) ht.le] at h
    apply mul_right_cancel₀ ht.ne'
    refine h.trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by unfold b; rw [pow_succ]; ring
  simpa [a,b,copies_succ,mixedHess] using coeff_unique he (Nat.zero_le n)

def firstMV (C : Solid (n+1)) (X : Fin n → Solid (n+1)) := mixedVolume (Fin.cons C X)

theorem firstMV_poly (A B C : Solid (n+1)) {t : ℝ} (ht : 0 ≤ t) :
    firstMV C (fun _ => B + t • A) =
      ∑ j ∈ range (n+1), (n.choose j : ℝ) * firstMV C (copies n j A B) * t^j := by
  refine binomial (F := firstMV C) (cons_symm mixedVolume_comp_perm C) ?_
  intro X i
  simp only [firstMV,Fin.cons_update,mixedVolume_update_add,mixedVolume_update_smul _ _ ht]

/-- The area integral with any two supporting functions in the mixed Hessian. -/
theorem mixed_volume (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hv : Cap R v)
    {g : E n → ℝ} (hg : Cap R g) (hp : ∀ x ∈ disk n R, 0 < g x) {k : ℕ} (hk : k ≤ n) :
    (n+1 : ℝ) * firstMV (solid R g) (copies n k (solid R u) (solid R v)) =
      ∫ x in disk n R, g x * mixedHess k u v x := by
  let a (j : ℕ) := (n.choose j : ℝ) *
    ((n+1 : ℝ) * firstMV (solid R g) (copies n j (solid R u) (solid R v)))
  let b (j : ℕ) := (n.choose j : ℝ) * (∫ x in disk n R, g x * mixedHess j u v x)
  have he (t : ℝ) (ht : 0 < t) :
      ∑ j ∈ range (n+1), a j * t^j = ∑ j ∈ range (n+1), b j * t^j := by
    have h := first_variation hn hR (hv.add (hu.smul ht)) hg hp
    rw [solid_add hn hR hv (hu.smul ht),solid_smul hn hR hu ht] at h
    change (n+1 : ℝ) * firstMV (solid R g) (fun _ => solid R v + t • solid R u) = _ at h
    rw [firstMV_poly _ _ _ ht.le,Finset.mul_sum] at h
    refine Eq.trans ?_ (h.trans (Eq.trans ?_ (integral_det_binomial hu.reg hv.reg hg.reg.cont
      (Subset.refl _) t)))
    · exact Finset.sum_congr rfl fun j _ => by unfold a; ring
    · refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x hx => ?_
      rw [Hess_add (hv.reg _ hx) ((hu.smul ht).reg _ hx),Hess_smul (hu.reg _ hx)]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne') (coeff_unique he hk)


end CapillaryLp

