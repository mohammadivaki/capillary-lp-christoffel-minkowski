import CapillaryLp.LinearIso

/-! # The mixed-volume inequality for a signed Robin variation -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

open MeasureTheory

variable {k : ℕ} {u v w f g : E n → ℝ} {a : ℝ}

theorem slot_cont {X : Type*} [TopologicalSpace X] {s : Set X} {A B C : X → Mat n}
    (hn : 0 < n) (k : ℕ) (ha : ContinuousOn A s) (hb : ContinuousOn B s) (hc : ContinuousOn C s) :
    ContinuousOn (fun x => slot k (A x) (B x) (C x)) s := by
  simp only [slot_apply hn]
  apply mixed_cont
  intro i
  by_cases hi : i = ⟨0,hn⟩
  · simp only [hi,Function.update_self]; exact hc
  · simp only [Function.update_of_ne hi,copies]
    by_cases h : i.val < k <;> simp only [h,ite_true,ite_false] <;> assumption

theorem variation_cont (hn : 0 < n) (k : ℕ) (hu : C2 R u) (hw : C2 R w) (hv : C2 R v) :
    ContinuousOn (mixedVariation k u w v) (disk n R) :=
  slot_cont hn k hu.Hess_cont hw.Hess_cont hv.Hess_cont

theorem pair_left_add (hu : ContinuousOn u (disk n R)) (hv : ContinuousOn v (disk n R))
    (hf : ContinuousOn f (disk n R)) (a : ℝ) :
    integralPair R (u + a • v) f = integralPair R u f + a * integralPair R v f := by
  unfold integralPair
  rw [← integral_const_mul,← integral_add
    ((show ContinuousOn (fun x => u x * f x) (disk n R) from hu.mul hf).integrableOn_compact (disk_compact n R))
    (((show ContinuousOn (fun x => v x * f x) (disk n R) from hv.mul hf).integrableOn_compact (disk_compact n R)).const_mul a)]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]

theorem pair_right_add (hu : ContinuousOn u (disk n R)) (hf : ContinuousOn f (disk n R))
    (hg : ContinuousOn g (disk n R)) {m : E n → ℝ}
    (h : ∀ x ∈ disk n R, m x = f x + a * g x) :
    integralPair R u m = integralPair R u f + a * integralPair R u g := by
  unfold integralPair
  rw [← integral_const_mul,← integral_add
    ((show ContinuousOn (fun x => u x * f x) (disk n R) from hu.mul hf).integrableOn_compact (disk_compact n R))
    (((show ContinuousOn (fun x => u x * g x) (disk n R) from hu.mul hg).integrableOn_compact (disk_compact n R)).const_mul a)]
  refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x hx => ?_
  rw [h x hx]
  ring

theorem signed_pair (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hp : Positive R u) (hw : Cap R w) (hv : C2 R v) (hr : Robin R v) :
    integralPair R u (mixedVariation k u w v) = integralPair R v (mixedHess k u w) ∧
    integralPair R u (mixedHess k u w) * integralPair R v (mixedVariation k u w v) ≤
      integralPair R u (mixedVariation k u w v) ^ 2 := by
  obtain ⟨t,ht,htc,htp⟩ := hu.perturb hp hv hr
  obtain ⟨hm,hl,hs,hf⟩ := mixedVariation_properties hR hk hkn hu hw hu htc hp htp
  rw [mixedVariation_left hk hkn] at hm hs hf
  have hc := variation_cont (by omega) k hu.reg hw.reg hv
  have he (x : E n) (hx : x ∈ disk n R) : mixedVariation k u w (u + t • v) x =
      mixedHess k u w x + t * mixedVariation k u w v x := by
    rw [mixedVariation_add hu.reg hv t hx,mixedVariation_left hk hkn]
  rw [pair_right_add hu.reg.cont hm hc he,pair_left_add hu.reg.cont hv.cont hm] at hs
  have heq := mul_left_cancel₀ ht.ne' (add_left_cancel hs)
  rw [pair_right_add hu.reg.cont hm hc he,pair_left_add hu.reg.cont hv.cont hl,
    pair_right_add hu.reg.cont hm hc he,pair_right_add hv.cont hm hc he,← heq] at hf
  refine ⟨heq,le_of_mul_le_mul_left ?_ (sq_pos_of_pos ht)⟩
  linarith only [hf]

end CapillaryLp.DiskSpace

