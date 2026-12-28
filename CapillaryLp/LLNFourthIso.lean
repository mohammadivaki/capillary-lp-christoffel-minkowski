import CapillaryLp.LLNCoercive
import CapillaryLp.LLNSecondReference
import CapillaryLp.LLNRobin
import CapillaryLp.LLNSphere
import CapillaryLp.LLNEven

/-! # The Fredholm alternative for the frozen fourth-order operator -/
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
open scoped Matrix.Norms.Elementwise

namespace LLN

variable {B : HolderModel n R α m ℝ} {M : HolderModel n R α 4 ℝ}
    {N : HolderModel n R α 2 ℝ} {H : HolderModel n R α 3 ℝ}
    {G : HolderModel n R α 0 ℝ} {L : HolderModel n R α 1 ℝ}
    {d t : ℝ} {A : E n → DualMat n} {β : E n → E n}

variable {l b : ℝ} {Q : M.Even →L[ℝ] Output G L}

theorem IsP.replace {A' : E n → DualMat n}
    (h : IsP A β t Q) (he : EqOn A A' (disk n R)) : IsP A' β t Q := by
  constructor
  · intro s u hu hs x hx
    rw [h.first s u hu hs hx,P₁,P₁,he hx]
  intro s u hu hs x
  rw [h.boundary s u hu hs x]
  simp only [P,P₂,he (mem_disk.mpr x.2.le)]

theorem second_iso (M : HolderModel n R α 4 ℝ) (N : HolderModel n R α 2 ℝ)
    (H : HolderModel n R α 3 ℝ) (hn : 2 ≤ n) (hr : RangeCondition R α)
    (hd : 0 < d) (hest : ObliqueBound n R α d) (hl : 0 < l) (hb : l ≤ b)
    (hell : ∀ x ∈ disk n R, EllipticBounds l b (A x))
    (ha : Regular R α 2 A) (ha' : ContDiff ℝ 2 A) (he : ∀ x ∈ disk n R, A (-x) = A x) :
    ∃ B : M.Even →L[ℝ] Input N H, IsSecond A d 1 B ∧ B.IsInvertible := by
  obtain ⟨A₀,B₀,h₀,hc,he₀,⟨l₀,b₀,hl₀,hb₀,h₁⟩,hB,hi⟩ := second_reference M N H hn hr hd
  obtain ⟨B,h⟩ := second_exists M N H hr ha he d 1
  exact ⟨B,h,oblique_from_reference hn hr hd hest hl₀ hb₀ h₁ h₀ hc he₀ hB hi hl hb hell ha ha' h⟩

theorem fourth_of_injective (hn : 2 ≤ n) (hr : RangeCondition R α)
    (hd : 0 < d) (hest : ObliqueBound n R α d) (hl : 0 < l) (hb : l ≤ b)
    (hell : ∀ x ∈ disk n R, EllipticBounds l b (A x))
    (ha : Regular R α 2 A) (he : ∀ x ∈ disk n R, A (-x) = A x)
    (hQ : IsP A (fun x => d • x) t Q) (hi : Function.Injective Q) : Q.IsInvertible := by
  obtain ⟨F,hF,hA,hreg⟩ := @Regular.extension n R α (DualMat n) _ _ A 2
    (inferInstanceAs (CompleteSpace (DualMat n))) ha hr.pos hr.low
  have hf (x : E n) (hx : x ∈ disk n R) : F (-x) = F x := by
    rw [hA (show -x ∈ disk n R by simpa using hx),hA hx,he _ hx]
  have h₀ (x : E n) (hx : x ∈ disk n R) : EllipticBounds l b (F x) := by
    rw [hA hx]
    exact hell _ hx
  let N := diskModel n R α 2
  let H := diskModel n R α 3
  obtain ⟨B,hB,hb'⟩ := second_iso M N H hn hr hd hest hl hb h₀ hreg hF hf
  obtain ⟨D,hD⟩ := J_exists N H G L hr
  have hj := J_iso hr (by omega) (fun _ _ => S_solve hn hr) (fun _ => T_solve hn hr) hD
  exact fourth_iso hr hreg hF hB hD (hQ.replace hA.symm) hb' hj hi

end LLN

end CapillaryLp.DiskSpace
