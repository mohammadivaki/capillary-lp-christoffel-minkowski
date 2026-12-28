import CapillaryLp.MixedFields

/-! # A spatial derivative for a smooth family in a Banach space -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ}
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {s : Set (E n)} {m d : ℕ}
  {F G : X → E n → Y}

theorem pd_eval {U : X → Z} (h : ContDiffAt ℝ ∞ U 0) (v : X) (L : E n → Z →L[ℝ] Y) (x : E n) :
    ∀ᶠ t in 𝓝 (0:X), pd (fun r y => L y (U r)) v t x = L x (fderiv ℝ U t v) := by
  filter_upwards [diff_near h] with t ht
  exact congrArg (fun A : X →L[ℝ] Y => A v) ((L x).hasFDerivAt.comp t ht.hasFDerivAt).fderiv

theorem Mixed.eval_family {U : X → Z} {L : E n → Z →L[ℝ] Y}
    (h : ContDiffAt ℝ ∞ U 0) (hc : ∀ z, ContDiffOn ℝ m (fun x => L x z) s) :
    Mixed s m d (fun t x => L x (U t)) := by
  induction d generalizing U with
  | zero => exact ⟨fun x _ => (L x).contDiff.contDiffAt.comp 0 h,hc _⟩
  | succ d ih =>
    refine ⟨(ih h).seed,fun v => ?_⟩
    have hv : ContDiffAt ℝ ∞ (fun t => fderiv ℝ U t v) 0 :=
      (h.fderiv_right (by simp)).clm_apply contDiffAt_const
    exact (ih hv).congr fun x _ => pd_eval h v L x

theorem next_order {f : E n → Y} {D : E n → E n →L[ℝ] Y}
    (h : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x) (hc : ContDiffOn ℝ m D s) :
    ContDiffOn ℝ (m+1 : ℕ) f s := by
  rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  intro x hx
  exact ⟨s,by rw [insert_eq_of_mem hx]; exact self_mem_nhdsWithin,
    by simp, D,h,hc⟩

theorem Mixed.upgrade {U : X → Z} {L : E n → Z →L[ℝ] Y}
    {D : E n → Z →L[ℝ] E n →L[ℝ] Y} (h : ContDiffAt ℝ ∞ U 0)
    (hd : ∀ z, ∀ x ∈ s, HasFDerivWithinAt (fun y => L y z) (D x z) s x)
    (hc : Mixed s m d (fun t x => D x (U t))) :
    Mixed s (m+1) d (fun t x => L x (U t)) := by
  induction d generalizing U with
  | zero => exact ⟨fun x _ => (L x).contDiff.contDiffAt.comp 0 h,next_order (hd _) hc.spatial⟩
  | succ d ih =>
    refine ⟨(ih h hc.lower).seed,fun v => ?_⟩
    have hv : ContDiffAt ℝ ∞ (fun t => fderiv ℝ U t v) 0 :=
      (h.fderiv_right (by simp)).clm_apply contDiffAt_const
    have hd' := (hc.diff v).congr (G:=fun t x => D x (fderiv ℝ U t v))
      (fun x _ => (pd_eval h v D x).mono fun _ ht => ht.symm)
    exact (ih hv hd').congr fun x _ => pd_eval h v L x

end CapillaryLp.DiskSpace

