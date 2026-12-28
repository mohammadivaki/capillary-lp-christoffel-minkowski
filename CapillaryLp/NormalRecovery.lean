import CapillaryLp.NormalDenominator

/-! # Recovery of ordinary derivatives on the closed disk -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F H : ι → E n → X} {G : ι → E n → Y}
    {V : E n → E n} {m : ℕ}

variable {d : Orders n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {A : ι → E n → DualMat n} {U W : ι → E n → ℝ} {k : ℕ}

variable {B : ι → E n → Bil n} {u : E n → ℝ} {a b c : E n}


theorem stretchSquared (h : RangeCondition R α) (d : Orders n) :
    Bounded R α d (fun _ : ι => fun x => stretch R x ^ 2) :=
  invariant h (fun _ _ => ((stretch_cd R n).pow 2).contDiffAt) d

theorem Common.normal_component (h : Common R α A) (ha : Bounded R α d A)
    (hs : ∀ i, Smooth R (B i))
    (ht : Bounded R α d (fun i x => residue R x (B i x)))
    (hl : Bounded R α d (fun i x => A i x (matOf n (B i x)))) :
    Bounded R α d (fun i x => B i x x x) := by
  obtain ⟨δ,hδ,he⟩ := h.normal_bound ha.range.pos
  have hh := Bounded.ap (X:=Mat n) (Y:=ℝ) ha (ht.linear (matOf n))
  have hc := Bounded.position (ι:=ι) (n:=n) ha.range d
  have hp := ((((stretchSquared ha.range d).mul hl).sub hh).add ((ht.ap hc).ap hc)).divide
    ha.normal_bound hδ he
  refine hp.congr (fun i _ hx => ((hs i _ hx).clm_apply contDiffAt_id).clm_apply contDiffAt_id) ?_
  intro i x hx
  rw [div_eq_iff (hδ.trans_le (he i x hx)).ne',mul_comm (B i x x x),normalCoeff_mul]
  rfl

theorem Common.recover (h : Common R α A) (ha : Bounded R α d A)
    (hs : ∀ i, Smooth R (B i))
    (ht : Bounded R α d (fun i x => residue R x (B i x)))
    (hl : Bounded R α d (fun i x => A i x (matOf n (B i x)))) :
    Bounded R α d B := by
  have h₀ := h.normal_component ha hs ht hl
  have h₁ := invariant (ι:=ι) ha.range (f:=fun x => trim R x ^ 2)
    (fun _ _ => ((trim_cd R n).pow 2).contDiffAt) d
  have h₂ := invariant (ι:=ι) ha.range (f:=spoke) (fun _ _ => (spoke_cd n).contDiffAt) d
  have he := ht.add ((h₁.mul h₀).smul h₂)
  obtain ⟨δ,hδ,hb⟩ := compact_positive (disk_compact n R)
    ((stretch_cd R n).pow 2).continuous.continuousOn (fun x _ => pow_pos (stretch_pos ha.range.pos x) 2)
  refine (((stretchSquared ha.range d).inv hδ (fun _ => hb)).smul he).congr hs ?_
  intro i x _
  change (stretch R x^2)⁻¹ • (residue R x (B i x) + (trim R x^2 * B i x x x) • spoke x) = _
  rw [residue,sub_add_cancel,inv_smul_smul₀ (pow_pos (stretch_pos ha.range.pos x) 2).ne']

theorem HighInput.ordinary (h : HighInput R k α U) (m : ℕ) :
    Bounded R α (orders n R m) (fun i => D2 (U i)) := by
  induction m with
  | zero => exact h.tangential
  | succ m ih =>
    have hg := (ordinary_up (fun i => smooth_d (h.smooth i)) h.grad ih).down
    have hu := ordinary_up h.smooth h.value hg
    have ht := h.rhs _ hu
    have ha := ih.coefficients (weightFamily_bound (ι:=ι) h.range _) k
    refine upgrade ih (fun c => ?_)
    have hl := area_linearHess h.high.le h.smooth (V:=fun _ => c)
      (fun _ _ => contDiffAt_const) ih (ht.fixed c)
    exact h.common.recover ha (field_smooth (fun _ _ => contDiffAt_const) ih.smooth)
      (residue_bound h.smooth c ih) hl

theorem HighInput.bound (h : HighInput R k α U) (m : ℕ) :
    Bounded R α (orders n R m) U := by
  have hg := (ordinary_up (fun i => smooth_d (h.smooth i)) h.grad (h.ordinary m)).down
  exact (ordinary_up h.smooth h.value hg).down


end CapillaryLp.DiskSpace

