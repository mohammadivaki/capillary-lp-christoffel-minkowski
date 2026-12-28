import CapillaryLp.Conjugate
import CapillaryLp.Composition

/-! # The action of the orthogonal group on the Robin space -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {T S : E n →L[ℝ] E n} {u : E n → ℝ}

def Ortho (T : E n →L[ℝ] E n) : Prop := ∀ a b, ⟪T a,T b⟫ = ⟪a,b⟫

theorem Ortho.comp (h : Ortho T) (h' : Ortho S) : Ortho (T ∘L S) :=
  fun a b => (h _ _).trans (h' a b)

theorem Ortho.norm (h : Ortho T) (a : E n) : ‖T a‖ = ‖a‖ := by
  have he := h a a
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (T a),norm_nonneg a]

theorem Ortho.dist_eq (h : Ortho T) (a b : E n) : dist (T a) (T b) = dist a b := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,h.norm]

theorem Ortho.mem (h : Ortho T) (hx : x ∈ disk n R) : T x ∈ disk n R := by
  simpa only [mem_disk,h.norm] using hx

theorem Ortho.reg (h : Ortho T) (hu : C2 R u) : C2 R (u ∘ T) :=
  fun z hz => (hu _ (h.mem hz)).comp z T.contDiff.contDiffAt

theorem Ortho.even (h : Ortho T) (he : EvenOn R u) : EvenOn R (u ∘ T) := by
  intro z hz
  simp only [Function.comp_apply,map_neg,he _ (h.mem hz)]

theorem Ortho.robin (h : Ortho T) (hu : C2 R u) (hr : Robin R u) : Robin R (u ∘ T) := by
  intro z hz
  rw [fderiv_comp _ (hu.diff (h.mem (mem_disk.mpr hz.le))) T.differentiableAt,
    T.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,hr (T z) ((h.norm _).trans hz)]
  rfl

theorem D2_linear (T : E n →L[ℝ] E n) (hu : ContDiffAt ℝ 2 u (T x)) :
    D2 (u ∘ T) x = (D2 u (T x)).bilinearComp T T := by
  have hd : fderiv ℝ (⇑T) = fun _ => T := funext fun _ => T.hasFDerivAt.fderiv
  ext a b
  rw [D2_comp hu T.contDiff.contDiffAt]
  simp [D2V,hd]

def rotateJet (T : E n →L[ℝ] E n) (z : Fields n) : Fields n :=
  (z.1,z.2.1 ∘L T,z.2.2.bilinearComp T T)

theorem Ortho.rotateJet_bound (h : Ortho T) (z : Fields n) : ‖rotateJet T z‖ ≤ ‖z‖ := by
  have hf : ‖z.2.1 ∘L T‖ ≤ ‖z.2.1‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun a => ?_)
    change ‖z.2.1 (T a)‖ ≤ _
    simpa only [h.norm] using z.2.1.le_opNorm (T a)
  have hg : ‖z.2.2.bilinearComp T T‖ ≤ ‖z.2.2‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun a =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun b => ?_))
    change ‖z.2.2 (T a) (T b)‖ ≤ _
    simpa only [h.norm] using z.2.2.le_opNorm₂ (T a) (T b)
  simp only [rotateJet,Prod.norm_def]
  exact max_le_max le_rfl (max_le_max hf hg)

theorem Ortho.rotateJet_dist (h : Ortho T) (z w : Fields n) :
    dist (rotateJet T z) (rotateJet T w) ≤ dist z w := by
  have he : rotateJet T z - rotateJet T w = rotateJet T (z-w) := by
    ext <;> rfl
  rw [dist_eq_norm,dist_eq_norm,he]
  exact h.rotateJet_bound _

end CapillaryLp.DiskSpace

