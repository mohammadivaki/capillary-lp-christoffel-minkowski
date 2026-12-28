import CapillaryLp.LLNObliqueFourth
import CapillaryLp.LLNKernelNorm

/-! # A bounded lift of the boundary data -/
noncomputable section
open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN.Oblique

open HolderModel

variable {ι : Type} {n m : ℕ} {R l L : ℝ} {α : ℝ≥0}
    {U G : ι → E n → ℝ} {u : E n → ℝ}

theorem bounded_preimage {X Y J : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]
    (F : J → X →L[ℝ] ℝ) (G : J → Y →L[ℝ] ℝ) (h : ∀ y, ∃ x, ∀ j, F j x = G j y)
    (g : ι → Y) {B : ℝ} (hb : ∀ i, ‖g i‖ ≤ B) :
    ∃ f : ι → X, (∃ C : ℝ, ∀ i, ‖f i‖ ≤ C) ∧ ∀ i j, F j (f i) = G j (g i) := by
  let S : Submodule ℝ (X × Y) :=
    { carrier := {z | ∀ j, F j z.1 = G j z.2}
      zero_mem' := fun _ => by simp
      add_mem' := fun {a b} ha hb j => by
        change F j (a.1+b.1) = G j (a.2+b.2)
        rw [map_add,map_add,ha j,hb j]
      smul_mem' := fun r a ha j => by
        change F j (r • a.1) = G j (r • a.2)
        rw [map_smul,map_smul,ha j] }
  have hc : IsClosed (S : Set (X × Y))  := by
    change IsClosed {z : X × Y | ∀ j, F j z.1 = G j z.2}
    rw [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq
      ((F j).continuous.comp continuous_fst) ((G j).continuous.comp continuous_snd)
  let : CompleteSpace S := hc.completeSpace_coe
  let P : S →L[ℝ] Y := ContinuousLinearMap.snd ℝ _ _ ∘L S.subtypeL
  have hp : Function.Surjective P := by
    intro y
    obtain ⟨x,hx⟩ := h y
    exact ⟨⟨(x,y),hx⟩,rfl⟩
  obtain ⟨C,hC,hf⟩ := P.exists_preimage_norm_le hp
  choose v hv hv' using fun i => hf (g i)
  refine ⟨fun i => (v i).val.1,⟨C*B,fun i => ?_⟩,fun i j => ?_⟩
  · have he : ‖(v i).val‖ ≤ C*B := (hv' i).trans (mul_le_mul_of_nonneg_left (hb i) hC.le)
    rw [Prod.norm_def] at he
    exact (le_max_left _ _).trans he
  rw [← hv i]
  exact (v i).property j

theorem single_lift (hr : RangeCondition R α) (hu : Regular R α (m+1) u) :
    ∃ v, Regular R α (m+2) v ∧ Differentiable ℝ v ∧
      ∀ x, ‖x‖ = R → fderiv ℝ v x x - v x = u x := by
  obtain ⟨η,hη⟩ := cutoff_exists n hr.pos
  obtain ⟨g,hg,hgu,hgr⟩ := hu.extension hr.pos hr.low
  have hc : ContDiff ℝ 1 g := hg.of_le (by norm_cast; omega)
  refine ⟨normalLift R η g,hη.regular hr hgr hg,fun x =>
    ((depth_cd n R).differentiable (by simp) x).mul (hη.mean_diff hc x),fun x hx => ?_⟩
  rw [hη.lift_robin hr.pos hc hx,hgu (mem_disk.mpr hx.le)]

theorem full_lift (M : HolderModel n R α (m+2) ℝ) (N : HolderModel n R α (m+1) ℝ)
    (hr : RangeCondition R α) (v : ι → N.Carrier) {B : ℝ} (hb : ∀ i, ‖v i‖ ≤ B) :
    ∃ w : ι → M.Carrier, (∃ C : ℝ, ∀ i, ‖w i‖ ≤ C) ∧
      ∀ i x, ‖x‖ = R → raw (M.fst (w i)) x x - raw (M.store (w i)) x = raw (N.store (v i)) x := by
  let J := {x : E n // ‖x‖ = R}
  let p (x : J) : disk n R := ⟨x.val,mem_disk.mpr x.property.le⟩
  let F (x : J) : M.Carrier →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ x.val ∘L HolderSpace.evalCLM (p x) ∘L M.fst -
      HolderSpace.evalCLM (p x) ∘L M.store
  let H (x : J) : N.Carrier →L[ℝ] ℝ := HolderSpace.evalCLM (p x) ∘L N.store
  have he (x : J) (z : M.Carrier) (y : N.Carrier) :
      F x z = H x y ↔ raw (M.fst z) x.val x.val - raw (M.store z) x.val = raw (N.store y) x.val := by
    rw [raw_apply _ (show x.val ∈ disk n R from (p x).property),
      raw_apply _ (show x.val ∈ disk n R from (p x).property),
      raw_apply _ (show x.val ∈ disk n R from (p x).property)]
    rfl
  have hs (y : N.Carrier) : ∃ z, ∀ x, F x z = H x y := by
    obtain ⟨u,hu,hd,h⟩ := single_lift hr (N.reg y)
    obtain ⟨z,hz⟩ := M.represent hr.low u hu
    refine ⟨z,fun x => (he x z y).mpr ?_⟩
    have hm := (p x).property
    have hg := (disk_unique n hr.pos _ hm).eq (M.has (by omega) z _ hm)
      ((hd x.val).hasFDerivAt.hasFDerivWithinAt.congr hz (hz hm))
    exact (congrArg₂ (· - ·) (congrArg (fun a : Form n => a x.val) hg) (hz hm)).trans (h _ x.property)
  obtain ⟨w,hw,hh⟩ := bounded_preimage F H hs v hb
  exact ⟨w,hw,fun i x hx => (he ⟨x,hx⟩ _ _).mp (hh i _)⟩

theorem lift (hr : RangeCondition R α) (hg : UniformRegular R α (m+1) G) :
    ∃ V, UniformRegular R α (m+2) V ∧ (∀ i, ContDiff ℝ (m+2:ℕ) (V i)) ∧
      ∀ i x, ‖x‖ = R → fderiv ℝ (V i) x x - V i x = G i x := by
  let M := build n R α (m+2) ℝ
  let N := build n R α (m+1) ℝ
  choose v hv using fun i => N.represent hr.low _ (hg.regular i)
  obtain ⟨B,hB⟩ := uniform_build_norm (v:=v) hr.pos (hg.congr fun i => (hv i).symm)
  obtain ⟨w,⟨C,hC⟩,hw⟩ := full_lift M N hr v hB
  choose V hV hvw _ using fun i => (M.reg (w i)).extension hr.pos hr.low
  refine ⟨V,(UniformRegular.build_bound (z:=w) hC).congr (fun i => (hvw i).symm),hV,?_⟩
  intro i x hx
  have hm := mem_disk.mpr hx.le
  have hd := (hV i).differentiable (by norm_cast) x
  have he := (disk_unique n hr.pos _ hm).eq (M.has (by omega) (w i) _ hm)
    (hd.hasFDerivAt.hasFDerivWithinAt.congr (hvw i).symm ((hvw i).symm hm))
  rw [← he,hvw i hm,hw i x hx,hv i hm]

end CapillaryLp.DiskSpace.LLN.Oblique
