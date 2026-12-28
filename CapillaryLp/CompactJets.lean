import CapillaryLp.Banach
import TauCeti.Analysis.Holder.Inclusion

/-! # Compactness of bounded sets of Robin solutions at a smaller exponent -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

def value : Solution n R α →L[ℝ] H n R α ℝ := valL ∘L (space n R α).subtypeL
def grad : Solution n R α →L[ℝ] H n R α (Form n) := gradL ∘L (space n R α).subtypeL
def hess : Solution n R α →L[ℝ] H n R α (Bil n) := hessL ∘L (space n R α).subtypeL

@[simp] theorem value_apply (u : Solution n R α) (p : disk n R) : value u p = (u.val p).1 := rfl
@[simp] theorem grad_apply (u : Solution n R α) (p : disk n R) : grad u p = (u.val p).2.1 := rfl
@[simp] theorem hess_apply (u : Solution n R α) (p : disk n R) : hess u p = (u.val p).2.2 := rfl

theorem raw_congr {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : H n R α Y} {v : H n R β Y} (h : ∀ p : disk n R, u p = v p) :
    raw u = raw v := by
  funext x
  by_cases hx : x ∈ disk n R <;> simp [raw,hx,h]

theorem isJet_congr {u : H n R α (Fields n)} {v : H n R β (Fields n)}
    (h : ∀ p : disk n R, u p = v p) (hv : IsJet v) : IsJet u := by
  have h₀ : raw (valL u) = raw (valL v) := raw_congr fun p => by simp [h p]
  have h₁ : raw (gradL u) = raw (gradL v) := raw_congr fun p => by simp [h p]
  have h₂ : raw (hessL u) = raw (hessL v) := raw_congr fun p => by simp [h p]
  constructor
  · rw [h₀,h₁]; exact hv.first
  · rw [h₁,h₂]; exact hv.second
  · rw [h₀]; exact hv.even
  · rw [h₀,h₁]; exact hv.robin

theorem jets_inclusion (h : β ≤ α) (u : Solution n R α) :
    HolderSpace.inclusionL h u.val ∈ space n R β :=
  isJet_congr (fun p => HolderSpace.inclusionL_apply h u.val p) (jet u)

def inclusion (h : β ≤ α) : Solution n R α →L[ℝ] Solution n R β :=
  (HolderSpace.inclusionL h ∘L (space n R α).subtypeL).codRestrict (space n R β) (jets_inclusion h)

@[simp] theorem inclusion_at (h : β ≤ α) (u : Solution n R α) (p : disk n R) :
    (inclusion h u).val p = u.val p := HolderSpace.inclusionL_apply h u.val p

theorem inclusion_compact (h : β < α) : IsCompactOperator (inclusion (n:=n) (R:=R) h.le) := by
  have hc := (HolderSpace.isCompactOperator_inclusionL (X:=disk n R) (Y:=Fields n) h).comp_clm
    (space n R α).subtypeL
  exact hc.codRestrict (jets_inclusion h.le) (space_closed _ _ _)

theorem eval_limit {ι : Type*} {l : Filter ι} {u : ι → Solution n R α} {v : Solution n R α}
    (hu : Tendsto u l (𝓝 v)) (p : disk n R) :
    Tendsto (fun i => (u i).val p) l (𝓝 (v.val p)) :=
  ((HolderSpace.evalCLM (α:=α) (Y:=Fields n) p).continuous.comp
    continuous_subtypeVal).continuousAt.tendsto.comp hu

theorem bounded_subsequence {u : ℕ → Solution n R α} {M : ℝ} (h : β < α)
    (hM : ∀ i, ‖u i‖ ≤ M) :
    ∃ z : Solution n R α, ∃ w : ℕ → ℕ, StrictMono w ∧
      Tendsto (fun j => inclusion h.le (u (w j))) atTop (𝓝 (inclusion h.le z)) := by
  have hc := (inclusion_compact (n:=n) (R:=R) h).isCompact_closure_image_closedBall M
  obtain ⟨v,_,w,hw,ht⟩ := hc.tendsto_subseq
    (x:=fun j => inclusion h.le (u j)) (fun j =>
      subset_closure (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hM j))))
  have he (p : disk n R) : Tendsto (fun i => (u (w i)).val p) atTop (𝓝 (v.val p)) :=
    eval_limit ht p
  have hh : HolderWith M.toNNReal α v.val := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ => ?_)
    apply le_of_tendsto ((he p).dist (he q))
    refine Eventually.of_forall fun i => ?_
    apply ((u (w i)).val.holderWith_nnnorm.dist_le _ _).trans
    exact mul_le_mul_of_nonneg_right ((hM (w i)).trans (Real.le_coe_toNNReal _)) (by positivity)
  let z : H n R α (Fields n) :=
    HolderSpace.ofBoundedContinuousFunction v.val.toBoundedContinuousFunction hh.memHolder
  have hz : z ∈ space n R α := isJet_congr (u:=z) (v:=v.val) (fun _ => rfl) (jet v)
  have heq : inclusion h.le (⟨z,hz⟩ : Solution n R α) = v :=
    Subtype.ext (HolderSpace.ext fun _ => rfl)
  exact ⟨⟨z,hz⟩,w,hw,by rw [heq]; exact ht⟩

end CapillaryLp.DiskSpace

