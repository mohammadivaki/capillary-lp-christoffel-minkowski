import CapillaryLp.HolderModel

/-! # The normed spaces of even Hölder functions -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

namespace HolderModel

def nextOrder [CompleteSpace X] (M : HolderModel n R α m (E n →L[ℝ] X)) :
    HolderModel n R α (m+1) X where
  Carrier := ↥M.compatible
  complete := M.compatible_closed.completeSpace_coe
  store := ContinuousLinearMap.fst ℝ _ _ ∘L M.compatible.subtypeL
  fst := M.store ∘L ContinuousLinearMap.snd ℝ _ _ ∘L M.compatible.subtypeL
  snd := M.fst ∘L ContinuousLinearMap.snd ℝ _ _ ∘L M.compatible.subtypeL
  has := fun _ u => u.property
  hasD := fun h u => M.has (by omega) u.val.2
  inj := fun hR _ _ he => M.compatible_inj hR _ _ he
  reg := fun u => ⟨⟨_,raw_holder u.val.1⟩,_,M.reg u.val.2,u.property⟩
  represent := fun hα _ hf => M.compatible_rep hα hf

def build (n : ℕ) (R : ℝ) (α : ℝ≥0) :
    (j : ℕ) → (X : Type) → [NormedAddCommGroup X] → [NormedSpace ℝ X] → [CompleteSpace X] →
      HolderModel n R α j X
  | 0, X, _, _, _ => basic n R α X
  | j+1, X, _, _, _ => nextOrder (build n R α j (E n →L[ℝ] X))

variable (M : HolderModel n R α m ℝ)

def evenSpace : Submodule ℝ M.Carrier := (target n R α).comap M.store.toLinearMap

abbrev Even := ↥M.evenSpace

instance evenComplete : CompleteSpace M.Even :=
  ((target_closed n R α).preimage M.store.continuous).completeSpace_coe

def function (f : M.Even) := raw (M.store f.val)
def gradient (f : M.Even) := raw (M.fst f.val)
def second (f : M.Even) := raw (M.snd f.val)

theorem function_reg (f : M.Even) : Regular R α m (M.function f) := M.reg _
theorem parity (f : M.Even) : EvenOn R (M.function f) := f.property

theorem of_even (hα : 0 < α) (hf : Regular R α m u) (he : EvenOn R u) :
    ∃ f : M.Even, EqOn (M.function f) u (disk n R) := by
  obtain ⟨v,hv⟩ := M.represent hα _ hf
  have ha : v ∈ M.evenSpace := by
    change EvenOn R (raw (M.store v))
    intro x hx
    rw [hv (show -x ∈ disk n R by simpa using hx),hv hx,he _ hx]
  exact ⟨⟨v,ha⟩,hv⟩

theorem ext_even (hR : 0 < R) {v w : M.Even} (h : EqOn (M.function v) (M.function w) (disk n R)) :
    v = w := by
  refine Subtype.ext (M.inj hR ?_)
  ext x
  rw [← raw_coe,← raw_coe]
  exact h x.2

theorem grad_eq (hR : 0 < R) (hm : 1 ≤ m) {v : M.Even} (he : EqOn (M.function v) u (disk n R))
    (hu : C2 R u) : EqOn (M.gradient v) (fderiv ℝ u) (disk n R) :=
  fun _ hx => (disk_unique n hR _ hx).eq (M.has hm _ _ hx)
    ((hu.diff hx).hasFDerivAt.hasFDerivWithinAt.congr he (he hx))

theorem second_eq (hR : 0 < R) (hm : 2 ≤ m) {v : M.Even} (he : EqOn (M.function v) u (disk n R))
    (hu : C2 R u) : EqOn (M.second v) (D2 u) (disk n R) := by
  have hg := M.grad_eq hR (by omega) he hu
  exact fun _ hx => (disk_unique n hR _ hx).eq (M.hasD hm _ _ hx)
    ((hu.diffD hx).hasFDerivAt.hasFDerivWithinAt.congr hg (hg hx))

end HolderModel


end CapillaryLp.DiskSpace

