import CapillaryLp.Expansion
import CapillaryLp.TubeLimit

/-! # Compactness of the local coefficients with bounded mass -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable [MeasurableSpace V] [BorelSpace V]
variable {B C : ℕ → Measure V}

variable {M : ℝ≥0} {b : ℕ → FiniteMeasure V}


def finiteSum (r : ℝ) (b : ℕ → FiniteMeasure V) :=
  ∑ l ∈ Finset.range (finrank ℝ V), (coeff l r).toNNReal • b l

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem finiteSum_val (r : ℝ) (b : ℕ → FiniteMeasure V) :
    (finiteSum r b : Measure V) =
      ∑ l ∈ Finset.range (finrank ℝ V), coeff l r • (b l : Measure V) := by
  rw [finiteSum,FiniteMeasure.toMeasure_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (↑(coeff i r).toNNReal : ℝ≥0∞) • (b i : Measure V) = _
  rw [ENNReal.coe_toNNReal (coeff_ne_top _ _)]

theorem expansion_iff :
    Expansion K (fun l => (b l : Measure V)) ↔
      ∀ r > 0, finiteTube K r = finiteSum r b := by
  constructor
  · intro h r hr
    apply FiniteMeasure.toMeasure_injective
    rw [finiteSum_val]
    exact h _ hr
  intro h r hr
  rw [← finiteSum_val,← h _ hr]
  rfl

omit [FiniteDimensional ℝ V] in
theorem finiteSum_cont (r : ℝ) : Continuous (finiteSum (V:=V) r) := by
  unfold finiteSum
  apply continuous_finsetSum
  intro i _
  fun_prop

def box (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
    (M : ℝ≥0) : Set (ℕ → FiniteMeasure V) :=
  univ.pi (fun l => {μ | μ.mass ≤ (l+1:ℝ≥0) * M ∧ μ (sphere 0 1)ᶜ = 0})

theorem box_compact (M : ℝ≥0) : IsCompact (box V M) :=
  isCompact_univ_pi (fun _ =>
    isCompact_setOfPred_finiteMeasure_le_of_isCompact _ (isCompact_sphere _ _))

theorem Expansion.box_exists (h : Expansion K B) (hm : (finiteTube K 1).mass ≤ M) :
    ∃ b ∈ box V M, Expansion K (fun l => (b l : Measure V)) := by
  let b (l) : FiniteMeasure V := if hl : l < finrank ℝ V then ⟨B l,h.finite hl⟩ else 0
  have he {l} (hl : l < finrank ℝ V) : (b l : Measure V) = B l := by simp [b,hl]
  refine ⟨b,?_,?_⟩
  · intro l _
    change (b l).mass ≤ (l + 1 : ℝ≥0) * M ∧ b l (sphere 0 1)ᶜ = 0
    by_cases hl : l < finrank ℝ V
    · constructor
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (show (0:ℝ≥0) ≤ l+1 by positivity))
        rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_mass,he hl,ENNReal.coe_mul,
          FiniteMeasure.ennreal_mass,ENNReal.coe_add,ENNReal.coe_natCast,ENNReal.coe_one]
        exact h.bound hl _
      exact (FiniteMeasure.null_iff_toMeasure_null _ _).mpr (by rw [he hl,h.concentrated hl])
    simp [b,hl]
  intro r hr
  rw [h _ hr]
  exact Finset.sum_congr rfl fun l hl => congrArg (fun μ : Measure V => coeff l r • μ)
    (he (Finset.mem_range.mp hl)).symm

end CapillaryLp.Steiner
