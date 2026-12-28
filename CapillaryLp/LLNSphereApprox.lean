import CapillaryLp.LLNSpherePolynomial
import CapillaryLp.ClosedLimit

/-! # Uniform convergence of the polynomial solutions on the sphere -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

open PolynomialData
variable {f g : E n → ℝ} {α : ℝ≥0} {B : ℝ}

theorem T_sub (hu : C2 R u) (hv : C2 R v) (hx : x ∈ disk n R) :
    T R (u-v) x = T R u x - T R v x := by
  rw [T,T,T,tangentialLap_sub hu hv hx,Pi.sub_apply]
  ring

theorem T_upper (hR : 0 < R) (hu : C2 R u)
    (hb : ∀ z, ‖z‖ = R → -B ≤ T R u z) (hx : ‖x‖ = R) : u x ≤ B := by
  let c : E n → ℝ := fun _ => B
  have hc : C2 R c := fun _ _ => contDiffAt_const
  have hs : C2 R (c-u) := fun _ hz => (hc _ hz).sub (hu _ hz)
  have he (z : E n) : T R c z = -B := by simp [T,tangentialLap,lap,c,D2]
  apply sub_nonneg.mp
  apply T_nonneg hR hs _ hx
  intro z hz
  rw [T_sub hc hu (mem_disk.mpr hz.le),he]
  exact sub_nonpos.mpr (hb _ hz)

theorem T_bound (hR : 0 < R) (hu : C2 R u)
    (hb : ∀ z, ‖z‖ = R → |T R u z| ≤ B) (hx : ‖x‖ = R) : |u x| ≤ B := by
  have hm : C2 R (-u) := fun _ hz => (hu _ hz).neg
  have hh (z : E n) (hz : ‖z‖ = R) : -B ≤ T R (-u) z := by
    have he : T R (-u) z = -T R u z := by rw [T,T,tangentialLap_neg,Pi.neg_apply]; ring
    rw [he,neg_le_neg_iff]
    exact (abs_le.mp (hb z hz)).2
  exact abs_le.mpr ⟨neg_le.mp (T_upper hR hm hh hx),
    T_upper hR hu (fun z hz => (abs_le.mp (hb z hz)).1) hx⟩

theorem approximate (hr : RangeCondition R α) (hf : Holds α f (disk n R)) :
    ∃ p : ℕ → E n → ℝ, (∀ j, ∃ d, p j ∈ poly n d) ∧ Uniform α p (disk n R) ∧
      TendstoUniformlyOn p f atTop (disk n R) := by
  obtain ⟨K,hK⟩ := hf
  obtain ⟨M,hM,hb⟩ := extend_holder hr.pos hr.low hr.high.le hK
  let g := PolynomialData.extend R f
  let r := 2*R+1
  have ht : 0 < r := by unfold r; linarith [hr.pos]
  have hc : Continuous g := hM.continuous hr.low
  let p (j : ℕ) := (normalizer n r j)⁻¹ • moment r j g
  have he (j : ℕ) (x : E n) (hx : x ∈ disk n R) : p j x = average r j g x := by
    have hz (y : E n) (hy : r-R ≤ ‖y‖) : g y = 0 :=
      extend_zero f (by unfold r at hy; linarith)
    change (normalizer n r j)⁻¹ * moment r j g x = average r j g x
    rw [average_moment hx hz j,div_eq_inv_mul]
  have hp : Uniform α p (disk n R) := by
    refine ⟨M,M,fun j => ⟨HolderOnWith.of_dist_le (fun x hx y hy => ?_),fun x hx => ?_⟩⟩
    · rw [he j x hx,he j y hy]
      exact (average_holder ht hr.low hM j).dist_le _ _
    · rw [Real.norm_eq_abs,he j x hx]
      exact average_bound hb ht j x
  obtain ⟨l,w,hw,hl⟩ := hp.subseq hr.low
  refine ⟨fun j => p (w j),fun j => ⟨_,Submodule.smul_mem _ _ (moment_poly hc.continuousOn _)⟩,
    hp.subsequence w,?_⟩
  have hs (x : E n) (hx : x ∈ disk n R) : l x = f x := by
    have ht' := (average_tendsto hc hb ht x).comp hw.tendsto_atTop
    rw [show g x = f x from extend_eq hr.pos f hx] at ht'
    exact tendsto_nhds_unique (hl.tendsto_at hx) (ht'.congr (fun j => (he _ x hx).symm))
  rw [Metric.tendstoUniformlyOn_iff] at hl ⊢
  intro ε hε
  filter_upwards [hl ε hε] with j hj
  intro x hx
  rw [← hs _ hx]
  exact hj x hx

theorem T_approx_solve (hn : 2 ≤ n) (hr : RangeCondition R α) (hf : Holds α f (disk n R)) :
    ∃ (U : ℕ → E n → ℝ) (u : E n → ℝ) (M : ℝ≥0),
      (∀ j, ContDiff ℝ ∞ (U j)) ∧ (∀ j z, ‖z‖ = R → |U j z| ≤ M) ∧
      Uniform α (fun j => T R (U j)) (disk n R) ∧
      (∀ z, ‖z‖ = R → Tendsto (fun j => U j z) atTop (𝓝 (u z))) ∧
      ∀ z ∈ disk n R, Tendsto (fun j => T R (U j) z) atTop (𝓝 (f z)) := by
  obtain ⟨p,hp,hb,ht⟩ := approximate hr hf
  choose d hd using hp
  choose U hU hT using fun j => T_poly_solve hn hr.pos (hd j)
  have hc (j : ℕ) : C2 R (U j) := fun _ _ => (poly_smooth (hU j)).contDiffAt.of_le (by simp)
  have hlim (z : E n) : ∃ a : ℝ, ‖z‖ = R → Tendsto (fun j => U j z) atTop (𝓝 a) := by
    by_cases hz : ‖z‖ = R
    · suffices CauchySeq (fun j => U j z) by
        obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete this
        exact ⟨a,fun _ => ha⟩
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N,hN⟩ := eventually_atTop.1
        (Metric.tendstoUniformlyOn_iff.mp ht (ε/3) (by linarith))
      refine ⟨N,fun i hi j hj => ?_⟩
      rw [Real.dist_eq]
      have hv : C2 R (U i-U j) := fun _ hx => (hc i _ hx).sub (hc j _ hx)
      have hh (x : E n) (hx : ‖x‖ = R) : |T R (U i-U j) x| ≤ ε/3 + ε/3 := by
        have hm := mem_disk.mpr hx.le
        rw [T_sub (hc i) (hc j) hm,hT,hT,← Real.dist_eq]
        exact (dist_triangle_right _ _ (f x)).trans
          (add_le_add (by simpa [dist_comm] using (hN i hi x hm).le)
            (by simpa [dist_comm] using (hN j hj x hm).le))
      exact (T_bound hr.pos hv hh hz).trans_lt (by linarith)
    · exact ⟨0,fun h => (hz h).elim⟩
  choose u hu using hlim
  obtain ⟨K,M,hM⟩ := hb
  refine ⟨U,u,M,fun j => poly_smooth (hU j),?_,?_,hu,?_⟩
  · intro j z hz
    refine T_bound hr.pos (hc j) (fun x hx => ?_) hz
    rw [hT,← Real.norm_eq_abs]
    exact (hM j).2 _ (mem_disk.mpr hx.le)
  · simp only [hT]
    exact ⟨K,M,hM⟩
  · intro z hz
    simp only [hT]
    exact ht.tendsto_at hz

end CapillaryLp.DiskSpace.LLN
