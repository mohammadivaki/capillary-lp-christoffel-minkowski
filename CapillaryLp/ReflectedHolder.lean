import CapillaryLp.ReflectedMatrix

/-! # Hölder regularity across the rim for the reflected coefficients -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.EK

variable {n N : ℕ} {R r S ρ h l L B M K J δ γ θ : ℝ} {α : ℝ≥0} {x y z a b : E n}
    {u : E n → ℝ} {A : E n → Mat n} {f g : Fin N → E n → ℝ}

open DiskSpace Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {X Y P Q : Mat n} {V W : Set (Mat n)}

theorem glue_holds {F : Type*} [NormedAddCommGroup F] {f g : E n → F}
    (hR : 0 < R) (hf : Holds α f (disk n R)) (hg : Holds α g (annulus n R))
    (he : ∀ x, ‖x‖ = R → g x = f x) : Holds α (glue R f g) (disk n (2*R)) := by
  obtain ⟨_,h₁⟩ := hf.congr (glue_in (g:=g)).symm
  obtain ⟨_,h₂⟩ := hg.congr ((glue_out he).symm.mono inter_subset_right)
  exact ⟨_,holder_across hR h₁ h₂⟩

theorem foot_lip (n : ℕ) (hR : 0 < R) :
    ∃ B, LipschitzOnWith B (foot (n:=n) R) (disk n (2*R)) := by
  obtain ⟨K,hK⟩ := annulus_inv_lip n hR
  have hc : Holds 1 id (disk n R) :=
    holds_c1 le_rfl (disk_compact _ _) (fun _ _ => contDiffAt_id)
  obtain ⟨B,hB⟩ := glue_holds hR hc ⟨K,hK.holderOnWith⟩ (fun _ hx => invPt_rim hR hx)
  exact ⟨B,holderOnWith_one.mp hB⟩

theorem reflect_holds (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1) (hu : C2 R u)
    (hr : Robin R u) (hh : Holds α (Hess u) (disk n R)) :
    Holds α (reflect R (Hess u)) (disk n (2*R)) := by
  have hc : Holds α (fun x => conjugate (mirror x)) (annulus n R) :=
    holds_c1 ha (annulus_compact n R) fun _ hx =>
      (conjugate_cd n).contDiffAt.comp _ (mirror_cd (outer_ne hR hx.2))
  obtain ⟨_,hi⟩ := annulus_inv_lip n hR
  apply glue_holds hR hh
  · exact (hc.prod (hh.pre hi (annulus_maps n hR))).comp
      (g:=fun p : (Mat n →L[ℝ] Mat n) × Mat n => p.1 p.2)
      hα (annulus_compact _ _) (fun _ _ => contDiffAt_fst.clm_apply contDiffAt_snd)
  · intro x hx
    rw [invPt_rim hR hx,Hess_mirror hR hu hr hx]

theorem reflect_weight_lip (n : ℕ) (hR : 0 < R) :
    ∃ B, LipschitzOnWith B (reflect R (Hess (w (n:=n)))) (disk n (2*R)) := by
  have he : Hess (model (n:=n) R) = Hess w := funext (Hess_model R)
  have hc : Holds 1 (Hess (w (n:=n))) (disk n R) :=
    holds_c1 le_rfl (disk_compact _ _) fun _ _ => cd3_Hess (w_cd3 _)
  have hm := model_cap n R
  rw [← he] at hc ⊢
  obtain ⟨B,hB⟩ := reflect_holds hR (by norm_num) le_rfl hm.reg hm.robin hc
  exact ⟨B,holderOnWith_one.mp hB⟩

def shrink (R : ℝ) : E n → ℝ := glue R (fun _ => 1) (fun x => (q R x)⁻¹)

theorem shrink_lip (n : ℕ) (hR : 0 < R) :
    ∃ B, LipschitzOnWith B (shrink (n:=n) R) (disk n (2*R)) := by
  have he : Holds 1 (fun _ : E n => (1:ℝ)) (disk n R) :=
    holds_c1 le_rfl (disk_compact _ _) (fun _ _ => contDiffAt_const)
  have hh : Holds 1 (fun x : E n => (q R x)⁻¹) (annulus n R) :=
    holds_c1 le_rfl (annulus_compact _ _) fun _ hx =>
      (q_cd R n).contDiffAt.inv (q_pos hR (outer_ne hR hx.2)).ne'
  obtain ⟨B,hB⟩ := glue_holds hR he hh (fun x hx => by rw [q_one hR hx,inv_one])
  exact ⟨B,holderOnWith_one.mp hB⟩

theorem shrink_mem (hR : 0 < R) (x : E n) : shrink R x ∈ Icc (0:ℝ) 1 := by
  unfold shrink glue
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · have he := q_ge hR (show x ∈ DiskSpace.outer n R from le_of_not_ge ‹_›)
    exact ⟨inv_nonneg.mpr (zero_le_one.trans he),inv_le_one_of_one_le₀ he⟩

end CapillaryLp.EK

