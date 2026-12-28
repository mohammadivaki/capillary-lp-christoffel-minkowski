import CapillaryLp.ClosedHolder

/-! # A Banach space of functions with derivatives through the prescribed order -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}


/-- The norm is built by adjoining one Hölder derivative at a time.
The first two derivatives are recorded for evaluation of the equation. -/
structure HolderModel (n : ℕ) (R : ℝ) (α : ℝ≥0) (m : ℕ) (X : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] where
  Carrier : Type
  [group : NormedAddCommGroup Carrier]
  [space : NormedSpace ℝ Carrier]
  [complete : CompleteSpace Carrier]
  store : Carrier →L[ℝ] H n R α X
  fst : Carrier →L[ℝ] H n R α (E n →L[ℝ] X)
  snd : Carrier →L[ℝ] H n R α (E n →L[ℝ] E n →L[ℝ] X)
  has : 1 ≤ m → ∀ u x, x ∈ disk n R →
    HasFDerivWithinAt (raw (store u)) (raw (fst u) x) (disk n R) x
  hasD : 2 ≤ m → ∀ u x, x ∈ disk n R →
    HasFDerivWithinAt (raw (fst u)) (raw (snd u) x) (disk n R) x
  inj : 0 < R → Function.Injective store
  reg : ∀ u, Regular R α m (raw (store u))
  represent : 0 < α → ∀ f, Regular R α m f → ∃ u, EqOn (raw (store u)) f (disk n R)

attribute [instance] HolderModel.group HolderModel.space HolderModel.complete

theorem Regular.pack (h : Regular R α m f) (hα : 0 < α) :
    ∃ G : H n R α X, EqOn (raw G) f (disk n R) := by
  obtain ⟨_,hh⟩ := h.holds
  exact ⟨_,raw_pack (h.cont hα) hh⟩

namespace HolderModel

def basic (n : ℕ) (R : ℝ) (α : ℝ≥0) (X : Type) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] : HolderModel n R α 0 X where
  Carrier := H n R α X
  store := ContinuousLinearMap.id ℝ _
  fst := 0
  snd := 0
  has := by omega
  hasD := by omega
  inj := fun _ => Function.injective_id
  reg := fun u => ⟨_,raw_holder u⟩
  represent := fun hα _ hf => hf.pack hα

variable (M : HolderModel n R α m (E n →L[ℝ] X))

def compatible : Submodule ℝ (H n R α X × M.Carrier) where
  carrier := {u | ∀ x ∈ disk n R,
    HasFDerivWithinAt (raw u.1) (raw (M.store u.2) x) (disk n R) x}
  zero_mem' := by
    intro x _
    simp only [Prod.fst_zero,Prod.snd_zero,map_zero,raw_zero,Pi.zero_apply]
    exact hasFDerivWithinAt_const _ _ _
  add_mem' := by
    intro u v hu hv x hx
    simp only [Prod.fst_add,Prod.snd_add,map_add,raw_add,Pi.add_apply]
    exact (hu x hx).add (hv x hx)
  smul_mem' := by
    intro t u hu x hx
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,raw_smul,Pi.smul_apply]
    exact (hu x hx).const_smul t

theorem compatible_closed : IsClosed (M.compatible : Set (H n R α X × M.Carrier)) := by
  apply IsSeqClosed.isClosed
  intro u v hu hv x hx
  have ha := raw_limit ((continuous_fst.tendsto _).comp hv)
  have hb := raw_limit ((M.store.continuous.tendsto _).comp ((continuous_snd.tendsto _).comp hv))
  exact (disk_convex n R).hasFDerivWithinAt_of_tendstoLocallyUniformlyOn
    hb.tendstoLocallyUniformlyOn hu (fun _ hy => ha.tendsto_at hy) hx

theorem compatible_inj (hR : 0 < R) (u v : M.compatible) (he : u.val.1 = v.val.1) : u = v := by
  refine Subtype.ext (Prod.ext he (M.inj hR ?_))
  ext x : 1
  rw [← raw_coe,← raw_coe]
  have hu := u.property x x.2
  rw [he] at hu
  exact (disk_unique n hR _ x.2).eq hu (v.property x x.2)

theorem compatible_rep (hα : 0 < α) (hf : Regular R α (m+1) f) :
    ∃ u : M.compatible, EqOn (raw u.val.1) f (disk n R) := by
  obtain ⟨F,hF⟩ := hf.pack hα
  obtain ⟨_,D,hD,hd⟩ := hf
  obtain ⟨G,hG⟩ := M.represent hα _ hD
  have he : (F,G) ∈ M.compatible := by
    intro x hx
    change HasFDerivWithinAt (raw F) (raw (M.store G) x) _ _
    rw [hG hx]
    exact (hd x hx).congr hF (hF hx)
  exact ⟨⟨_,he⟩,hF⟩

end HolderModel


end CapillaryLp.DiskSpace

