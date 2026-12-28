import CapillaryLp.HolderProduct
import CapillaryLp.OperatorData
import CapillaryLp.SmoothPath

/-! # Evaluation of second derivatives on even Hölder spaces -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel

variable {M : HolderModel n R α (m+2) ℝ} {N : HolderModel n R α m ℝ}
    {J : HolderModel n R α (m+1) ℝ} {k : ℕ} {F G : X → E n → ℝ}

variable (M N)

def matrixField (M : HolderModel n R α (m+2) ℝ) (z : M.Even) (x : E n) :=
  matOf n (M.second z x)

theorem matrixField_eq (hR : 0 < R) {v : M.Even} (he : EqOn (M.function v) u (disk n R))
    (hu : C2 R u) : EqOn (matrixField M v) (Hess u) (disk n R) := by
  intro x hx
  rw [matrixField,M.second_eq hR (by omega) he hu hx,matOf_Hess]

theorem SmoothField.entry (hr : RangeCondition R α) (i j : Fin n) :
    SmoothField N (fun z x => matrixField M z x i j) := by
  let P (p : disk n R) := pairOf (e i) (e j) ∘L M.secondAt p
  have he (z : M.Even) (p : disk n R) : P p z = matrixField M z p i j := by
    rw [show P p z = pairOf (e i) (e j) (M.secondAt p z) from rfl, M.secondAt_apply]
    rfl
  have hh (z : M.Even) : ∃! v, ∀ p : disk n R, P p z = N.atPoint p v := by
    obtain ⟨u,hc,hu,hp,heq⟩ := M.representative hr (by omega) z
    have hu' : Regular R α m (fun x => Hess u x i j) := by
      exact (((hu.hess hr.pos hc).eval (e i)).eval (e j)).congr fun x _ => (Hess_apply _ _ _ _).symm
    have he' : EvenOn R (fun x => Hess u x i j) := by
      intro x hx
      simp only [hess_even hr.pos hc hp hx]
    obtain ⟨v,hv⟩ := N.of_even hr.low hu' he'
    have h (p : disk n R) : P p z = N.atPoint p v := by
      rw [he,matrixField_eq M hr.pos heq hc p.2,N.atPoint_apply,hv p.2]
    refine ⟨v,h,fun u hu => N.ext_even hr.pos fun x hx => ?_⟩
    exact (N.atPoint_apply ⟨x,hx⟩ _).symm.trans
      ((hu ⟨x,hx⟩).symm.trans ((h ⟨x,hx⟩).trans (N.atPoint_apply _ _)))
  obtain ⟨L,hL⟩ := relation_map P N.atPoint hh
  refine ⟨L,L.contDiff,fun z x hx => ?_⟩
  have hl := hL z ⟨x,hx⟩
  rw [he,N.atPoint_apply] at hl
  exact hl.symm

theorem SmoothField.model_entry (hr : RangeCondition R α) (i j : Fin n) :
    SmoothField N (fun _ : X => fun x => Hess w x i j) := by
  have hs : Smooth R (D2 (n:=n) w) := smooth_d (smooth_d (fun _ _ => w_smooth.contDiffAt))
  refine fixed hr (fun x hx => ?_) (fun x hx => ?_)
  · have hh := (pairOf (e i) (e j)).contDiff.contDiffAt.comp x (hs _ hx)
    have he : (pairOf (e i) (e j)) ∘ (D2 w) = fun x => Hess w x i j :=
      funext fun _ => (Hess_apply _ _ _ _).symm
    rwa [he] at hh
  simp only [hess_even hr.pos (fun _ _ => w_cd2 _) (fun _ _ => w_neg _) hx]

end CapillaryLp.DiskSpace

