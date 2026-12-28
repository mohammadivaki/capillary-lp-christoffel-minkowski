import CapillaryLp.LLNSphereRadial
import TauCeti.Analysis.Holder.Interpolation

/-! # Interior Schauder estimates and convergence on smaller balls -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

open TauCeti

variable {α : ℝ≥0} {F U : ℕ → E n → ℝ} {M : ℝ≥0} {c : E n → ℝ}

theorem sphere_schauder (hn : 0 < n) (hr : RangeCondition R α)
    (hu : ∀ j, C2 (2*R) (U j)) (hb : ∀ j z, z ∈ disk n (2*R) → |U j z| ≤ M)
    (hc : Holds α c (disk n (2*R))) (hf : Uniform α F (disk n (2*R)))
    (he : ∀ j z, z ∈ disk n (2*R) → lap (U j) z + c z * U j z = F j z) :
    ∃ K : ℝ≥0, ∀ j, HolderOnWith K α (iteratedFDeriv ℝ 2 (U j)) (disk n R) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨K,hK⟩ := hf.holder
    obtain ⟨Kc,Mc,hc'⟩ := (hc.uniform (ι:=Unit) hr.low (disk_compact _ _))
    let D := max ((Mc:ℝ) * R^2).toNNReal ((Kc:ℝ) * R^(2+(α:ℝ))).toNNReal
    obtain ⟨C,_,hS⟩ :=
      PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
        (n:=n) hr.low hr.high 1 1 D
    refine ⟨(C * (R ^ (-(2 + (α:ℝ))) * M + K)).toNNReal,fun j => ?_⟩
    have h₀ : HolderOnWith 0 α (fun _ : E (n+1) => (0:E (n+1))) (ball 0 (2*R)) :=
      HolderOnWith.of_dist_le (by simp)
    have hA := PDE.uniformlyEllipticOn_const_one_one (n:=Fin (n+1))
      (ball (0:E (n+1)) (2*R))
    apply hS (Ka:=0) (Mb:=0) (Mc:=Mc) (Mu:=M) (K:=K) (Kc:=Kc) (c:=c) hr.pos hA
      (fun _ _ => HolderOnWith.of_dist_le (by simp)) (by simp) h₀ (by simp)
      (by simp) (by simp) ((hc' ()).1.mono ball_subset_closedBall)
      (fun z hz => by rw [← Real.norm_eq_abs]; exact (hc' ()).2 _ (ball_subset_closedBall hz))
      ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_left _ _)))
      ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_right _ _)))
      (fun z hz => (hu j _ (ball_subset_closedBall hz)).contDiffWithinAt)
      (fun z hz => hb j z (ball_subset_closedBall hz))
    refine ((hK j).mono ball_subset_closedBall).congr ?_
    intro z hz
    rw [← he j z (ball_subset_closedBall hz)]
    simp [lap,Matrix.one_apply,e,D2]

theorem sphere_uniform (hn : 0 < n) (hr : RangeCondition R α)
    (hu : ∀ j, C2 (2*R) (U j)) (hb : ∀ j z, z ∈ disk n (2*R) → |U j z| ≤ M)
    (hc : Holds α c (disk n (2*R))) (hf : Uniform α F (disk n (2*R)))
    (he : ∀ j z, z ∈ disk n (2*R) → lap (U j) z + c z * U j z = F j z) :
    Uniform α U (disk n (R/2)) ∧ Uniform α (fun j => fderiv ℝ (U j)) (disk n (R/2)) ∧
      Uniform α (fun j => D2 (U j)) (disk n (R/2)) := by
  obtain ⟨K,hK⟩ := sphere_schauder hn hr hu hb hc hf he
  have hp := hr.pos
  have h₁ : disk n (R/2) ⊆ disk n R := closedBall_subset_closedBall (by linarith)
  have h₂ : disk n R ⊆ ball 0 (2*R) := closedBall_subset_ball (by linarith)
  have hd (j : ℕ) : ContDiffOn ℝ 2 (U j) (ball 0 (2*R)) :=
    fun z hz => (hu j _ (ball_subset_closedBall hz)).contDiffWithinAt
  have hm (j : ℕ) (z : E n) (hz : z ∈ disk n R) : ‖U j z‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact hb j _ (ball_subset_closedBall (h₂ hz))
  let C := ((M:ℝ) / (R/2) + K * (R/2)^(1+(α:ℝ))).toNNReal
  let D := (2 * (M:ℝ) / (R/4)^2 + 3*K * (R/4)^(α:ℝ)).toNNReal
  let L := max M (max C D)
  have hjet (j : ℕ) : JetBound (R/2) L (U j) := by
    refine ⟨fun z hz => (hm j _ (h₁ hz)).trans (NNReal.coe_le_coe.mpr (le_max_left _ _)),?_,?_⟩
    · intro z hz
      have hh : closedBall z (R/2) ⊆ disk n R := closedBall_subset_closedBall'
        (by rw [dist_zero_right]; linarith [mem_disk.mp hz])
      have hi := (hK j).norm_fderiv_le_of_contDiffOn isOpen_ball (hd j) h₂ (hm j)
        (half_pos hp) hh
      exact hi.trans ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr
        ((le_max_left C D).trans (le_max_right M _))))
    · intro z hz
      have hh : closedBall z (2*(R/4)) ⊆ disk n R := closedBall_subset_closedBall'
        (by rw [dist_zero_right]; linarith [mem_disk.mp hz])
      have hi := (hK j).norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball (hd j)
        h₂ (hm j) (by positivity : 0 < R/4) hh
      rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one] at hi
      exact hi.trans ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr
        ((le_max_right C D).trans (le_max_right M _))))
  have hreg (j : ℕ) : C2 (R/2) (U j) :=
    fun _ hz => hu j _ (ball_subset_closedBall (h₂ (h₁ hz)))
  exact ⟨⟨_,L,fun j => ⟨(hjet j).val_holder (hreg j) hr.high.le,(hjet j).val⟩⟩,
    ⟨_,L,fun j => ⟨(hjet j).first_holder (hreg j) hr.high.le,(hjet j).first⟩⟩,
    ⟨K,L,fun j => ⟨(holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).2
      ((hK j).mono h₁),(hjet j).second⟩⟩⟩

theorem sphere_closed (hn : 0 < n) (hr : RangeCondition R α)
    (hu : ∀ j, C2 (2*R) (U j)) (hb : ∀ j z, z ∈ disk n (2*R) → |U j z| ≤ M)
    (hc : Holds α c (disk n (2*R))) (hf : Uniform α F (disk n (2*R)))
    (he : ∀ j z, z ∈ disk n (2*R) → lap (U j) z + c z * U j z = F j z)
    (ht : ∀ z ∈ disk n (R/2), Tendsto (fun j => U j z) atTop (𝓝 (u z)))
    {b : ℝ} (hg : Tendsto (fun j => F j 0) atTop (𝓝 b)) :
    Regular (R/2) α 2 u ∧ lap u 0 + c 0 * u 0 = b := by
  obtain ⟨hv,hd,hh⟩ := sphere_uniform hn hr hu hb hc hf he
  have hp := hr.pos
  have hreg (j : ℕ) : C2 (R/2) (U j) :=
    fun _ hz => hu j _ (closedBall_subset_closedBall (by linarith : R/2 ≤ 2*R) hz)
  refine ⟨uniform_closed_two hr.low hreg hv hd hh ht,?_⟩
  obtain ⟨G,w,hw,hg'⟩ := hd.subseq hr.low
  obtain ⟨H,z,hz,hh'⟩ := (hh.subsequence w).subseq hr.low
  have hD (x : E n) (hx : x ∈ disk n (R/2)) :
      HasFDerivWithinAt u (G x) (disk n (R/2)) x :=
    (disk_convex n _).hasFDerivWithinAt_of_tendstoLocallyUniformlyOn
      hg'.tendstoLocallyUniformlyOn
      (fun j _ hy => ((hreg (w j)).diff hy).hasFDerivAt.hasFDerivWithinAt)
      (fun _ hy => (ht _ hy).comp hw.tendsto_atTop) hx
  have h₀ : disk n (R/2) ∈ 𝓝 (0:E n) := closedBall_mem_nhds _ (half_pos hp)
  have hG : fderiv ℝ u =ᶠ[𝓝 0] G := by
    filter_upwards [ball_mem_nhds (0:E n) (half_pos hp)] with x hx
    exact ((hD x (ball_subset_closedBall hx)).hasFDerivAt
      (closedBall_mem_nhds_of_mem hx)).fderiv
  have hH : HasFDerivWithinAt G (H 0) (disk n (R/2)) 0 :=
    (disk_convex n _).hasFDerivWithinAt_of_tendstoLocallyUniformlyOn
      hh'.tendstoLocallyUniformlyOn
      (fun j _ hy => ((hreg (w (z j))).diffD hy).hasFDerivAt.hasFDerivWithinAt)
      (fun _ hy => (hg'.tendsto_at hy).comp hz.tendsto_atTop) (mem_of_mem_nhds h₀)
  have hess : D2 u 0 = H 0 := hG.fderiv_eq.trans (hH.hasFDerivAt h₀).fderiv
  have hl : Tendsto (fun j => lap (U (w (z j))) 0) atTop (𝓝 (lap u 0)) := by
    change Tendsto (fun j => traceForm n (D2 (U (w (z j))) 0)) atTop
      (𝓝 (traceForm n (D2 u 0)))
    rw [hess]
    exact ((traceForm n).continuous.tendsto _).comp (hh'.tendsto_at (mem_of_mem_nhds h₀))
  have hs := (hw.comp hz).tendsto_atTop
  exact tendsto_nhds_unique (hl.add (((ht _ (mem_of_mem_nhds h₀)).comp hs).const_mul (c 0)))
    ((hg.comp hs).congr fun j => (he _ _ (zero_mem_disk n (by positivity))).symm)

theorem sphere_closed_reg (hn : 0 < n) (hr : RangeCondition R α)
    (hu : ∀ j, C2 (2*R) (U j)) (hb : ∀ j z, z ∈ disk n (2*R) → |U j z| ≤ M)
    (hf : Uniform α (fun j => lap (U j)) (disk n (2*R)))
    (ht : ∀ z ∈ disk n (R/2), Tendsto (fun j => U j z) atTop (𝓝 (u z))) :
    Regular (R/2) α 2 u := by
  have hc : Holds α (fun _ : E n => (0:ℝ)) (disk n (2*R)) :=
    ⟨0,HolderOnWith.of_dist_le (by simp)⟩
  obtain ⟨hv,hd,hh⟩ := sphere_uniform hn hr hu hb hc hf (fun _ _ _ => by simp)
  have hp := hr.pos
  exact uniform_closed_two hr.low
    (fun j _ hz => hu j _ (closedBall_subset_closedBall (by linarith : R/2 ≤ 2*R) hz))
    hv hd hh ht

end CapillaryLp.DiskSpace.LLN
