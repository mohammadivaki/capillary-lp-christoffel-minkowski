import CapillaryLp.Level
import TauCeti.Analysis.Holder.OpenSet.FDeriv
import TauCeti.Analysis.Holder.OpenSet.Zero
import TauCeti.Analysis.Holder.OpenSet.Frontier

/-! # The Dirichlet space on an interior ball -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace.Interior

variable {n : ℕ} {R r : ℝ} {α β : ℝ≥0} {x y : E n}

open CkHolderSpaceOn

def subball (n : ℕ) (r : ℝ) : TopologicalSpace.Opens (E n) :=
  ⟨ball 0 r,isOpen_ball⟩

abbrev LocalH (n : ℕ) (r : ℝ) (α : ℝ≥0) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  HolderSpace α (subball n r) Y
abbrev ZeroData (n : ℕ) (r : ℝ) (α : ℝ≥0) :=
  ↥(vanishingOnFrontierSubmodule 2 α (subball n r) ℝ)

abbrev Data (n : ℕ) := ℝ × Bil n
abbrev Record (n : ℕ) := Data n × Data n

theorem mem_subball : x ∈ subball n r ↔ ‖x‖ < r := mem_ball_zero_iff

theorem subball_mem (p : subball n r) : p.val ∈ disk n r :=
  ball_subset_closedBall p.property

theorem subball_convex (n : ℕ) (r : ℝ) : Convex ℝ (subball n r : Set (E n)) :=
  convex_ball _ _

def restrictH {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    H n r α Y →L[ℝ] LocalH n r α Y :=
  HolderSpace.compLipschitzL (fun p : subball n r => (⟨p.val,subball_mem p⟩ : disk n r))
    (LipschitzWith.of_dist_le_mul (K:=1) fun _ _ => by simp [Subtype.dist_eq])

@[simp] theorem restrictH_apply {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (u : H n r α Y) (p : subball n r) : restrictH u p = u ⟨_,subball_mem p⟩ := rfl

def zeroVal (hα : α ≤ 1) : ZeroData n r α →L[ℝ] LocalH n r α ℝ :=
  zeroEquivHolderSpace.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    inclusionSuccL (k:=0) (subball_convex n r) hα ∘L
    inclusionSuccL (k:=1) (subball_convex n r) hα ∘L
    (vanishingOnFrontierSubmodule 2 α (subball n r) ℝ).subtypeL

def zeroHess : ZeroData n r α →L[ℝ] LocalH n r α (Bil n) :=
  zeroEquivHolderSpace.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    fderivL 0 α (subball n r) (Form n) ∘L fderivL 1 α (subball n r) ℝ ∘L
    (vanishingOnFrontierSubmodule 2 α (subball n r) ℝ).subtypeL

def encode (ha : α ≤ 1) : ZeroData n r α →L[ℝ] LocalH n r α (Record n) :=
  HolderSpace.prodMkL ∘L (ContinuousLinearMap.prod 0 (HolderSpace.prodMkL ∘L
    ((zeroVal ha).prod zeroHess)))

theorem zeroVal_eq (ha : α ≤ 1) (z : ZeroData n r α) (p : subball n r) :
    zeroVal ha z p = z.val p := by
  simp [zeroVal]

theorem zeroHess_eq (z : ZeroData n r α) {f : E n → ℝ}
    (hf : ∀ p : subball n r, f p = z.val p) (p : subball n r) :
    zeroHess z p = D2 f p := by
  change fderivL 0 α (subball n r) _ (fderivL 1 α (subball n r) _ z.val) p = _
  exact fderivL_apply_eq_fderiv _ (fun x => (fderivL_apply_eq_fderiv _ hf x).symm) p

theorem encode_eq (ha : α ≤ 1) (z : ZeroData n r α) {f : E n → ℝ}
    (hf : ∀ p : subball n r, f p = z.val p) (p : subball n r) :
    encode ha z p = (0,f p,D2 f p) := by
  simp [encode,zeroVal_eq,zeroHess_eq _ hf,hf p]

end CapillaryLp.DiskSpace.Interior

