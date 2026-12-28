import CapillaryLp.OscHolder
import CapillaryLp.WeakIso

/-! # Supporting hyperplanes of a level set of a mixed discriminant -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.EK

variable {n N : ℕ} {R r S ρ h l L B M K J δ γ θ : ℝ} {α : ℝ≥0} {x y z a b : E n}
    {u : E n → ℝ} {A : E n → Mat n} {f g : Fin N → E n → ℝ}

open DiskSpace Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {X Y P Q : Mat n} {V W : Set (Mat n)}

theorem slot_support (hk : 1 ≤ k) (hkn : k ≤ n) (hx : X.PosDef)
    (hy : Y.PosDef) (hp : P.PosDef) (hB : 0 ≤ B)
    (he : md k X P - md k Y P ≤ B) :
    slot k X P (X-Y) ≤ B := by
  rw [map_sub,slot_left hk hkn]
  rcases le_total (md k X P) (slot k X P Y) with h|h
  · exact (sub_nonpos.mpr h).trans hB
  have hn := slot_nn hx.posSemidef hp.posSemidef hy.posSemidef k
  have hh : md k Y P ≤ slot k X P Y := by
    refine le_of_mul_le_mul_left ((slot_power hk hkn hx hp hy).trans ?_)
      (pow_pos (md_pos hx hp k) (k-1))
    have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn h (k-1)) hn
    rw [← pow_succ,Nat.sub_add_cancel hk] at ht
    exact ht
  exact (sub_le_sub_left hh _).trans he

def symm (n : ℕ) : Mat n →L[ℝ] Mat n :=
  (2:ℝ)⁻¹ • (ContinuousLinearMap.id ℝ _ + matrixTrans n)

theorem symm_apply (X : Mat n) : symm n X = (2:ℝ)⁻¹ • (X + Xᵀ) := rfl

theorem symm_eq (hx : X.IsHermitian) : symm n X = X := by
  rw [symm_apply,(isHermitian_iff_isSymm.mp hx).eq,← two_smul ℝ X,inv_smul_smul₀ (by norm_num)]

def plane (k : ℕ) (X P : Mat n) : DualMat n := slot k X P ∘L symm n

theorem plane_apply (k : ℕ) (X P : Mat n) (hy : Y.IsHermitian) :
    plane k X P Y = slot k X P Y := by rw [plane,ContinuousLinearMap.comp_apply,symm_eq hy]

theorem plane_symm (k : ℕ) (X P : Mat n) : (principal n (plane k X P)).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  rw [transpose_apply,principal_entry,principal_entry,plane,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,symm_apply,symm_apply,transpose_single,transpose_single,add_comm]

theorem slot_continuous (hk : 1 ≤ k) (hkn : k ≤ n) :
    Continuous (fun p : Mat n × Mat n => slot k p.1 p.2) := by
  have hc : Continuous (fun p : Mat n × Mat n => fderiv ℝ (fun A => md k A p.2) p.1) :=
    continuous_iff_continuousAt.mpr fun p => (md_partial_cd k p).continuousAt
  have h : (k:ℝ) ≠ 0 := by positivity
  have he : (fun p : Mat n × Mat n => slot k p.1 p.2) =
      fun p => (k:ℝ)⁻¹ • fderiv ℝ (fun A => md k A p.2) p.1 := by
    funext p
    ext Y
    simp [D_md_left hkn,h]
  rw [he]
  exact (continuous_const (y:=(k:ℝ)⁻¹)).smul hc

def states (k : ℕ) (δ : ℝ) (V W : Set (Mat n)) :=
  {z : Mat n × Mat n | z.1 ∈ V ∧ z.2 ∈ W ∧ z.1.PosSemidef ∧ δ ≤ md k z.1 z.2}

theorem states_compact (k : ℕ) (δ : ℝ) (hv : IsCompact V) (hw : IsCompact W) :
    IsCompact (states k δ V W) := by
  have hc : Continuous (fun z : Mat n × Mat n => md k z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun p => (md_pair_cd k p).continuousAt
  have hh : IsClosed {z : Mat n × Mat n | z.1.PosSemidef ∧ δ ≤ md k z.1 z.2} :=
    (isClosed_setOfPred_posSemidef.preimage continuous_fst).inter
      (isClosed_le continuous_const hc)
  rw [show states k δ V W = (V ×ˢ W) ∩ {z | z.1.PosSemidef ∧ δ ≤ md k z.1 z.2}
      from Set.ext fun _ => by simp [states,and_assoc]]
  exact (hv.prod hw).inter_right hh

theorem planes_compact (hk : 1 ≤ k) (hkn : k ≤ n) (δ : ℝ) (hv : IsCompact V) (hw : IsCompact W) :
    IsCompact ((fun z => plane k z.1 z.2) '' states k δ V W) :=
  (states_compact k δ hv hw).image ((slot_continuous hk hkn).clm_comp continuous_const)

theorem planes_elliptic (hk : 1 ≤ k) (hkn : k < n) (hδ : 0 < δ)
    (hv : IsCompact V) (hw : IsCompact W) (hp : ∀ P ∈ W, P.PosDef) :
    ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ z ∈ states k δ V W,
      (∀ a : E n, l * ‖a‖^2 ≤ form (principal n (plane k z.1 z.2)) a a) ∧
        ∀ a b : E n, |form (principal n (plane k z.1 z.2)) a b| ≤ L * ‖b‖ * ‖a‖ := by
  obtain ⟨l,L,hl,hL,he⟩ := compact_elliptic (planes_compact hk hkn.le δ hv hw) (by
    rintro _ ⟨z,hz,rfl⟩ b hb
    rw [plane_apply _ _ _ (outer_psd b).isHermitian]
    exact slot_pos_weak hk hkn hz.2.2.1 (hp _ hz.2.1) (hδ.trans_le hz.2.2.2) hb)
  exact ⟨l,L,hl,hL,fun z hz => he _ (mem_image_of_mem _ hz)⟩

end CapillaryLp.EK

