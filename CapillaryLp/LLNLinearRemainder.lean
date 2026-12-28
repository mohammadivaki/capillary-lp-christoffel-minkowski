import CapillaryLp.LLNCommutator

/-! # The loss of one derivative in the commutator with a linear operator -/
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

open CapillaryLp.DiskSpace.LLN.Interior
set_option maxSynthPendingDepth 6

local instance dualFinite : FiniteDimensional ℝ (DualMat n) :=
  inferInstanceAs (FiniteDimensional ℝ (DualMat n))

def pairing (n : ℕ) (z : DualMat n × Bil n) := z.1 (matOf n z.2)

theorem pairing_smooth (n : ℕ) : ContDiff ℝ ∞ (pairing n) :=
  contDiff_fst.clm_apply ((matOf n).contDiff.comp contDiff_snd)

theorem vertical_eq {f : X × Y → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : X) (b : Y) (L : Y →L[ℝ] ℝ) (he : ∀ y, f (a,y) = L y) :
    Interior.vertical f (a,b) = L := by
  let T := ContinuousLinearMap.inr ℝ X Y
  have hd : HasFDerivAt (fun D => (a,D)) T b :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hv := ((hf.differentiable (by simp)) _).hasFDerivAt.comp _ hd
  exact hv.unique (show HasFDerivAt (f ∘ fun D => (a,D)) L b by
    rw [show (f ∘ fun D => (a,D)) = L from funext he]
    exact L.hasFDerivAt)

theorem pairing_vertical (z : DualMat n × Bil n) (b : Bil n) :
    Interior.vertical (pairing n) z b = z.1 (matOf n b) :=
  DFunLike.congr_fun (vertical_eq (pairing_smooth n) z.1 z.2
    (z.1 ∘L matOf n) (fun _ => rfl)) b

theorem linear_pair (A : E n → DualMat n) (u : E n → ℝ) :
    linearOp A u = pairing n ∘ pair A (D2 u) := by
  ext
  simp [linearOp,pairing,pair,matOf_Hess]

theorem linear_c2 (ha : ContDiff ℝ 2 A) (hu : C4 R u) : C2 R (linearOp A u) := by
  rw [linear_pair]
  exact fun _ hx => ((pairing_smooth n).of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _
    (ha.contDiffAt.prodMk (cd4_D2 (hu _ hx)))

variable {U : ι → E n → ℝ}

set_option maxHeartbeats 600000 in
theorem linear_remainders (hr : RangeCondition R α) (ha : Regular R α 2 A)
    (hd : ContDiff ℝ 2 A) (hu : ∀ i, C4 R (U i)) (h : UniformRegular R α 3 U) (t : ℝ) :
    UniformRegular R α 0 (fun i z => S₁ (linearOp A (U i)) z - P₁ A t (U i) z) ∧
    UniformRegular R α 1 (fun i z => S₂ R (linearOp A (U i)) z - P₂ R A (U i) z) := by
  have hf := UniformRegular.fixed (ι:=ι) ha hr.low
  have hg := uniform_D2 hr (fun i => (hu i).c3.c2) h
  have cf (i : ι) (x : E n) (_ : x ∈ disk n R) : ContDiffAt ℝ 2 ((fun _ : ι => A) i) x :=
    hd.contDiffAt
  have cg (i : ι) (x : E n) (hx : x ∈ disk n R) := cd4_D2 (hu i _ hx)
  have ht := @shifted_trace_holder ι n R α (DualMat n) (Bil n) _ _ (dualFinite (n:=n)) _ _ _
    _ _ _ hr.pos (pairing_smooth n) hf hg cf cg t
  have hn := @normal_holder ι (DualMat n) (Bil n) _ _ _ _ n R α _ (dualFinite (n:=n)) _ _ _ hr (pairing_smooth n) hf hg cf cg
  constructor
  · refine ht.congr ?_
    intro i z hz
    dsimp only
    rw [P₁_fourth (hu i _ hz),linear_pair]
    simp only [pairing_vertical,pair,matOf_Hess]
  refine hn.congr ?_
  intro i z _
  dsimp only
  rw [P₂,linear_pair,pairing_vertical]
  rfl

end LLN

end CapillaryLp.DiskSpace
