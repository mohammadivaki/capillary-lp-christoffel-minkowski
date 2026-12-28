import CapillaryLp.MotionError
import CapillaryLp.ClosedLimit

/-! # The right-hand side for the difference quotients -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

variable {F H : ι → E n → X} {G : ι → E n → Y}
    {r t : ℝ} {T : ι → ℝ} {Φ : ℝ → E n → E n}

variable {V : E n → E n}

variable {U : ι → E n → ℝ} {A : E n → DualMat n}
open Matrix
open scoped Matrix.Norms.Elementwise


theorem PrincipalPart.common (h : PrincipalPart R α A) (hα : 0 < α) :
    Common R α (fun _ : ι => A) := by
  refine ⟨h.holder.uniform hα (disk_compact n R),
    ⟨_,(disk_compact n R).image_of_continuousOn (h.holder.cont hα),fun _ => mapsTo_image _ _,?_⟩,
    fun _ => h.rim⟩
  rintro _ ⟨x,hx,rfl⟩
  exact h.pos x hx

theorem Regular.quotient [CompleteSpace X] (hh : Regular R α 1 f) (hr : RangeCondition R α)
    (ht : ∀ i, T i ∈ Ioc 0 r) (h : Moves R r Φ V) :
    Uniform α (DiskSpace.quotient T (fun _ t => f ∘ Φ t)) (disk n R) := by
  obtain ⟨g,hg,he,hg'⟩ := hh.extension hr.pos hr.low
  have hd (x) (_ : x ∈ disk n R) := hg.differentiable (by simp) x
  have hu := h.delta hr ht hd (hg'.diff hr.pos hd).holds
  exact hu.congr fun i x hx => by
    simp only [DiskSpace.quotient,Function.comp_apply,h.zero,id_eq,
      he hx,he (h.maps _ (Ioc_subset_Icc_self (ht i)) hx)]

theorem smooth_quotient (hh : Smooth R f) (hr : RangeCondition R α)
    (ht : ∀ i, T i ∈ Ioc 0 r) (h : Moves R r Φ V) :
    Uniform α (DiskSpace.quotient T (fun _ t => f ∘ Φ t)) (disk n R) :=
  h.delta hr ht (fun _ hx => (hh _ hx).differentiableAt (by simp))
    (regular_smooth hr.high.le (smooth_d hh) 0).holds

theorem Moves.source (h : Moves R r Φ V) (hr : RangeCondition R α) (ht : ∀ i, T i ∈ Ioc 0 r)
    (hu : C2 R u) (hf : Regular R α 2 u) (ha : Smooth R A)
    (hs : Regular R α 1 (linearOp A u)) :
    Uniform α (principalTrace (fun _ => A) (fun i => sec Φ u (T i))) (disk n R) := by
  have h₁ := hs.quotient hr ht h
  have h₂ := smooth_quotient ha hr ht h
  have hh := ((hf.hess hr.pos hu).holds.clm (matOf n)).congr
    (g:=Hess u) (fun _ _ => matOf_Hess u _)
  have hc := uniform_slice hr.low (fun i => Ioc_subset_Icc_self (ht i)) (h.pre hh)
  have h₃ := Uniform.ap (X:=Mat n) (Y:=ℝ) h₂ hc
  have hb := (regular_smooth hr.high.le ha 0).holds.uniform (ι:=ι) hr.low (disk_compact _ _)
  have he := (h.error_bound hr ht hu hf).linear (matOf n)
  have h₄ := Uniform.ap (X:=Mat n) (Y:=ℝ) hb he
  refine ((h₁.sub h₃).add h₄).congr ?_
  intro i x hx
  have hh' := h.error_eq hu (Ioc_subset_Icc_self (ht i)) hx A
  simp only [DiskSpace.quotient,Function.comp_apply,h.zero,id_eq,smul_eq_mul]
  exact hh'.symm


end CapillaryLp.DiskSpace

