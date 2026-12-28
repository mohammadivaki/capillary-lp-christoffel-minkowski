import CapillaryLp.MixedCenter

/-! # The equality case of the capillary Alexandrov–Fenchel inequality -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix

variable {g f l m U W : E n → ℝ} {a b c t : ℝ} {k : ℕ}

variable {X : Fin n → Caps (n+1) R} {A B V : Caps (n+1) R}

theorem first_centered (X : Fin n → Caps (n+1) R) {y : E (n+1)}
    (hy : y ∈ disk (n+1) R) :
    mixedFirst (fun i => centered (X i)) y = mixedFirst X y := by
  have he : (fun i => Hess (centered (X i)).val y) = fun i => Hess (X i).val y :=
    funext fun _ => centered_hess _ hy
  rw [mixedFirst,mixedFirst,he]

theorem mixed_hessian_equality (hR : 0 < R)
    {X : Fin (n+1) → Caps (n+2) R} {A B : Caps (n+2) R}
    (he : mixedPair X A A * mixedPair X B B = mixedPair X A B ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ disk (n+2) R, Hess (B.val-c • A.val) x = 0 := by
  obtain ⟨c,hc,hd⟩ := mixed_proportional (X:=X) hR (centered_pos (by omega) hR A)
    (centered_pos (by omega) hR B) (by simpa only [mixedPair_centered hR] using he)
  have hA := A.property.smul hc
  refine ⟨c,hc,mixedFirst_kernel hR (fun i => centered (X i))
    (centered_pos (by omega) hR _) (fun _ hx => (B.property.reg _ hx).sub (hA.reg _ hx))
    (B.property.robin_sub hA) ?_⟩
  intro x hx
  rw [first_centered X hx,Hess_sub (B.property.reg _ hx) (hA.reg _ hx),
    Hess_smul (A.property.reg _ hx),map_sub,map_smul,sub_eq_zero,
    ← centered_hess B hx,← centered_hess A hx,mixedFirst_apply,mixedFirst_apply]
  exact hd hx

theorem robin_flat (hn : 0 < n) (hR : 0 < R) (hu : C2 R u) (hr : Robin R u)
    (hz : ∀ x ∈ disk n R, Hess u x = 0) : EqOn u (fderiv ℝ u 0) (disk n R) := by
  let L := fderiv ℝ u 0
  have hd : ∀ x ∈ disk n R, fderiv ℝ (fderiv ℝ u) x = 0 := by
    intro x hx
    ext a b
    change D2 u x a b = 0
    rw [← Hess_pair (hu _ hx),hz x hx]
    simp
  have he (x) (hx : x ∈ disk n R) : fderiv ℝ u x = L :=
    disk_constant hR (fun _ h => hu.diffD h) hd hx (zero_mem_disk n hR.le)
  let c := R • e (⟨0,hn⟩ : Fin n)
  have hc : ‖c‖ = R := by unfold c; rw [norm_smul,norm_e,mul_one,Real.norm_of_nonneg hR.le]
  have hm := mem_disk.mpr hc.le
  intro x hx
  have hh : (u-⇑L) x = (u-⇑L) c := by
    refine disk_constant hR (fun _ h => (hu.diff h).sub L.differentiableAt) ?_ hx hm
    intro y hy
    rw [fderiv_sub (hu.diff hy) L.differentiableAt,L.hasFDerivAt.fderiv,he _ hy,sub_self]
  rw [Pi.sub_apply,Pi.sub_apply,← hr c hc,he _ hm,sub_self] at hh
  exact sub_eq_zero.mp hh

theorem mixed_af_equality (hR : 0 < R)
    {X : Fin (n+1) → Caps (n+2) R} {A B : Caps (n+2) R}
    (he : mixedPair X A A * mixedPair X B B = mixedPair X A B ^ 2) :
    ∃ (c : ℝ) (L : E (n+2) →L[ℝ] ℝ), 0 < c ∧
      EqOn B.val (c • A.val + ⇑L) (disk (n+2) R) := by
  obtain ⟨c,hc,hd⟩ := mixed_hessian_equality hR he
  have hA := A.property.smul hc
  have hh := robin_flat (by omega) hR
    (fun _ hx => (B.property.reg _ hx).sub (hA.reg _ hx)) (B.property.robin_sub hA) hd
  refine ⟨c,fderiv ℝ (B.val-c • A.val) 0,hc,fun x hx => ?_⟩
  exact (sub_eq_iff_eq_add'.mp (hh hx))

theorem mixed_af_even (hR : 0 < R)
    {X : Fin (n+1) → Caps (n+2) R} {A B : Caps (n+2) R}
    (ha : EvenOn R A.val) (hb : EvenOn R B.val)
    (he : mixedPair X A A * mixedPair X B B = mixedPair X A B ^ 2) :
    ∃ c : ℝ, 0 < c ∧ EqOn B.val (c • A.val) (disk (n+2) R) := by
  obtain ⟨c,hc,hd⟩ := mixed_hessian_equality hR he
  have hA := A.property.smul hc
  have hv : EvenOn R (B.val - c • A.val) :=
    fun x hx => by simp only [Pi.sub_apply,Pi.smul_apply,ha _ hx,hb _ hx]
  have hh := even_flat (by omega) hR
    (fun _ hx => (B.property.reg _ hx).sub (hA.reg _ hx)) (B.property.robin_sub hA) hv hd
  exact ⟨c,hc,fun x hx => sub_eq_zero.mp (hh hx)⟩

end CapillaryLp

