import CapillaryLp.PartialNormal

/-! # The coefficient of the undetermined radial derivative -/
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

def radialGap (R : ℝ) (x : E n) := stretch R x ^ 2 - (trim R x * ⟪x,x⟫)^2
def normalCoeff (R : ℝ) (x : E n) (L : DualMat n) :=
  trim R x ^ 2 * L (matOf n (spoke x)) + radialGap R x

theorem radialGap_cd (R : ℝ) (n : ℕ) : ContDiff ℝ ∞ (radialGap (n:=n) R) :=
  ((stretch_cd R n).pow 2).sub (((trim_cd R n).mul (contDiff_id.inner ℝ contDiff_id)).pow 2)

theorem normalCoeff_pos (hR : 0 < R) (hx : x ∈ disk n R) {L : DualMat n}
    (hL : ∀ b : E n, b ≠ 0 → 0 < L (CapillaryLp.outer b b)) :
    0 < normalCoeff R x L := by
  rw [normalCoeff,matOf_spoke]
  by_cases hn : x = 0
  · subst x
    have he : CapillaryLp.outer (0:E n) 0 = 0 := by ext; simp [CapillaryLp.outer]
    simpa [he,radialGap] using pow_pos (stretch_pos hR (0:E n)) 2
  have ht := trim_pos hR hx
  have hp := mul_pos (pow_pos ht 2) (hL x hn)
  have hg := pow_le_pow_left₀ (mul_nonneg ht.le (real_inner_self_nonneg (x:=x))) (trim_le R x) 2
  exact add_pos_of_pos_of_nonneg hp (sub_nonneg.mpr hg)

theorem Common.normal_bound (h : Common R α A) (hR : 0 < R) :
    ∃ c > 0, ∀ i, ∀ x ∈ disk n R, c ≤ normalCoeff R x (A i x) := by
  obtain ⟨K,hK,hm,hp⟩ := h.range
  have hc : Continuous (fun z : E n × DualMat n => normalCoeff R z.1 z.2) := by
    exact ((((trim_cd R n).continuous.comp continuous_fst).pow 2).mul
      (continuous_snd.clm_apply ((matOf n).continuous.comp
        ((spoke_cd n).continuous.comp continuous_fst)))).add
          ((radialGap_cd R n).continuous.comp continuous_fst)
  obtain ⟨c,hc',hl⟩ := compact_positive ((disk_compact n R).prod hK) hc.continuousOn
    (fun z hz => normalCoeff_pos hR hz.1 (hp _ hz.2))
  exact ⟨c,hc',fun i x hx => hl (x,A i x) ⟨hx,hm i hx⟩⟩

theorem Bounded.normal_bound (h : Bounded R α d A) :
    Bounded R α d (fun i x => normalCoeff R x (A i x)) := by
  have ht := invariant (ι:=ι) h.range (f:=fun x => trim R x ^ 2)
    (fun _ _ => ((trim_cd R n).pow 2).contDiffAt) d
  have hs := invariant (ι:=ι) h.range (f:=spoke) (fun _ _ => (spoke_cd n).contDiffAt) d
  have hg := invariant (ι:=ι) h.range (f:=radialGap R) (fun _ _ => (radialGap_cd R n).contDiffAt) d
  exact (ht.mul (Bounded.ap (X:=Mat n) (Y:=ℝ) h (hs.linear (matOf n)))).add hg

theorem normalCoeff_mul (R : ℝ) (x : E n) (L : DualMat n) (Z : Bil n) :
    normalCoeff R x L * Z x x =
      stretch R x ^ 2 * L (matOf n Z) - L (matOf n (residue R x Z)) + residue R x Z x x := by
  rw [normalCoeff,radialGap,residue,map_sub,map_smul,map_smul,map_sub,map_smul,map_smul]
  change _ = _ - (_ - _) + (stretch R x^2 * Z x x - trim R x^2 * Z x x * (⟪x,x⟫ * ⟪x,x⟫))
  simp only [smul_eq_mul]
  ring


end CapillaryLp.DiskSpace

