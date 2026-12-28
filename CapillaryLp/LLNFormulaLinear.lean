import CapillaryLp.LLNFormula

/-! # Linearity of J and of the operator with frozen coefficients in (3.8) -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

def traceForm (n : ℕ) : Bil n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun B => ∑ i : Fin n, B (e i) (e i)
    map_add' := by intros; simp [Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.mul_sum] }

theorem Hess_lap (hu : ContDiffAt ℝ 4 u x) :
    Hess (lap u) x = ∑ i : Fin n, matOf n (D4 u x (e i) (e i)) := by
  ext j k
  rw [Hess_apply,Matrix.sum_apply]
  have h : D2 (lap u) x (e j) (e k) =
      (∑ i : Fin n, D4 u x (e j) (e k) (e i) (e i)) :=
    CapillaryLp.D2_linear (traceForm n) (cd4_D2 hu) (e j) (e k)
  rw [h]
  exact Finset.sum_congr rfl fun i _ => D4_pairs hu (e j) (e k) (e i) (e i)

theorem P₁_fourth (hu : ContDiffAt ℝ 4 u x) (A : E n → DualMat n) (N : ℝ) :
    P₁ A N u x =
      (∑ i : Fin n, A x (matOf n (D4 u x (e i) (e i)))) - N * A x (Hess u x) := by
  rw [P₁,Hess_lap hu,map_sum]

theorem P₁_coordinates (hu : ContDiffAt ℝ 4 u x) (A : E n → DualMat n) (N : ℝ) :
    P₁ A N u x =
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, principal n (A x) j k *
        D4 u x (e i) (e i) (e j) (e k)) -
      N * ∑ j : Fin n, ∑ k : Fin n, principal n (A x) j k * D2 u x (e j) (e k) := by
  rw [P₁_fourth hu,← contract (A x) (Hess u x)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (contract (A x) (matOf n (D4 u x (e i) (e i)))).symm

theorem D_linear_comb (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (c : ℝ) :
    fderiv ℝ (u + c • v) x = fderiv ℝ u x + c • fderiv ℝ v x := by
  rw [fderiv_add (cd2_diff hu) ((cd2_diff hv).const_smul c),fderiv_const_smul (cd2_diff hv)]

theorem D2_linear_comb (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (c : ℝ) :
    D2 (u + c • v) x = D2 u x + c • D2 v x := by
  rw [D2_add hu (show ContDiffAt ℝ 2 (c • v) x from contDiffAt_const.smul hv),D2_smul hv]

theorem D3_linear_comb (hu : ContDiffAt ℝ 3 u x) (hv : ContDiffAt ℝ 3 v x) (c : ℝ) :
    D3 (u + c • v) x = D3 u x + c • D3 v x := by
  have he : D2 (u + c • v) =ᶠ[𝓝 x] D2 u + c • D2 v := by
    filter_upwards [hu.eventually (by simp),hv.eventually (by simp)] with z hz hz'
    exact D2_linear_comb (cd3_to2 hz) (cd3_to2 hz') c
  have ha := (cd3_D2 hu).differentiableAt one_ne_zero
  have hb := (cd3_D2 hv).differentiableAt one_ne_zero
  rw [D3,he.fderiv_eq,fderiv_add ha (hb.const_smul c),fderiv_const_smul hb]

theorem Hess_linear_comb (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (c : ℝ) :
    Hess (u + c • v) x = Hess u x + c • Hess v x := by
  rw [Hess_add hu (show ContDiffAt ℝ 2 (c • v) x from contDiffAt_const.smul hv),Hess_smul hv]

theorem lap_linear_comb (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (c : ℝ) :
    lap (u + c • v) x = lap u x + c * lap v x := by
  simp [lap,D2_linear_comb hu hv,Finset.sum_add_distrib,Finset.mul_sum]

theorem tangentialLap_linear (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (R c : ℝ) :
    tangentialLap R (u + c • v) x = tangentialLap R u x + c * tangentialLap R v x := by
  simp [tangentialLap,lap_linear_comb hu hv,D2_linear_comb hu hv,D_linear_comb hu hv]
  ring

theorem J_linear {g : E n → ℝ} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hh : ContDiffAt ℝ 2 h x) (hg : ContDiffAt ℝ 2 g x) (R c : ℝ) :
    J R (u + c • v) (h + c • g) x = J R u h x + c • J R v g x := by
  simp [J,S₁,S₂,T,lap_linear_comb hu hv,D_linear_comb hu hv,tangentialLap_linear hh hg]
  constructor <;> ring

theorem Hess_lap_linear (hu : ContDiffAt ℝ 4 u x) (hv : ContDiffAt ℝ 4 v x) (c : ℝ) :
    Hess (lap (u + c • v)) x = Hess (lap u) x + c • Hess (lap v) x := by
  have he : lap (u + c • v) =ᶠ[𝓝 x] lap u + c • lap v := by
    filter_upwards [hu.eventually (by simp),hv.eventually (by simp)] with z hz hz'
    exact lap_linear_comb (hz.of_le (by norm_num)) (hz'.of_le (by norm_num)) c
  have hh : D2 (lap (u + c • v)) x = D2 (lap u + c • lap v) x :=
    he.fderiv.fderiv_eq
  have hc : ContDiffAt ℝ 2 (lap u) x := ContDiffAt.sum fun i _ => cd4_pair hu (e i) (e i)
  have hd : ContDiffAt ℝ 2 (lap v) x := ContDiffAt.sum fun i _ => cd4_pair hv (e i) (e i)
  rw [← Hess_linear_comb hc hd]
  ext i j
  rw [Hess_apply,Hess_apply,hh]

theorem tangentialLap_directional_linear (hu : ContDiffAt ℝ 3 u x) (hv : ContDiffAt ℝ 3 v x)
    (R c : ℝ) (a : E n) :
    tangentialLap R (directional a (u + c • v)) x =
      tangentialLap R (directional a u) x + c * tangentialLap R (directional a v) x := by
  have he : directional a (u + c • v) =ᶠ[𝓝 x] directional a u + c • directional a v := by
    filter_upwards [hu.eventually (by simp),hv.eventually (by simp)] with z hz hz'
    simp [directional,D_linear_comb (cd3_to2 hz) (cd3_to2 hz')]
  have hf : ContDiffAt ℝ 2 (directional a u) x :=
    (hu.fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const
  have hg : ContDiffAt ℝ 2 (directional a v) x :=
    (hv.fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const
  have hh : D2 (directional a (u + c • v)) x =
      D2 (directional a u + c • directional a v) x := he.fderiv.fderiv_eq
  rw [← tangentialLap_linear hf hg]
  simp only [tangentialLap,lap,hh,he.fderiv_eq]

theorem P_linear (hu : ContDiffAt ℝ 4 u x) (hv : ContDiffAt ℝ 4 v x)
    (R : ℝ) (A : E n → DualMat n) (β : E n → E n) (N c : ℝ) :
    P R A β N (u + c • v) x = P R A β N u x + c • P R A β N v x := by
  have hu' := cd4_to3 hu
  have hv' := cd4_to3 hv
  have hu'' := cd3_to2 hu'
  have hv'' := cd3_to2 hv'
  have hs : (∑ i : Fin n, β x i * tangentialLap R (directional (e i) (u + c • v)) x) =
      (∑ i : Fin n, β x i * tangentialLap R (directional (e i) u) x) +
        c * ∑ i : Fin n, β x i * tangentialLap R (directional (e i) v) x := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tangentialLap_directional_linear hu' hv']
    ring
  simp [P,P₁,P₂,P₃,Hess_lap_linear hu hv,Hess_linear_comb hu'' hv'',D3_linear_comb hu' hv',
    D_linear_comb hu'' hv'',hs]
  exact ⟨by ring,by ring⟩

end CapillaryLp.DiskSpace.LLN
