import CapillaryLp.PathOpen
import CapillaryLp.LevelLimit

/-! # Closedness and continuation on the parameter interval -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}
variable {k : ℕ} {a p q δ t : ℝ} {S : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}
    {φ g f : E n → ℝ} {v w₀ : Solution n R α}

theorem solution_bounds (h : DataPath R p S Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k < n) (hp : p < k+1) :
    ∃ (α : ℝ≥0) (δ M : ℝ), 0 < α ∧ α < 1 ∧ 0 < δ ∧
      ∀ t ∈ S, ∀ u, Solves R k (Q t) (Φ t) u → EvenOn R u → C4 R u →
      ∃ v : Solution n R α, EqOn (lift v) u (disk n R) ∧ ‖v‖ ≤ M ∧
        (∀ x ∈ disk n R, δ ≤ lift v x) ∧ Level k (Q t-1) (pathWeight k Q Φ t) v := by
  obtain ⟨α,C,hα,ha,hh⟩ := h.holder hR hk hkn hp
  obtain ⟨δ,D,hδ,hb⟩ := h.jet_bounds hR hk hkn.le hp
  refine ⟨α,δ,(D:ℝ) + (max (D+2*D) (max (D+2*D) C) : ℝ≥0),hα,ha,hδ,?_⟩
  intro t ht u hu he hd
  obtain ⟨v,hv⟩ := bundle_c3 ha.le hd.c3 hu.cap.robin he
  obtain ⟨hg,hj⟩ := hb t ht u hu he hd
  have hf := (hh t ht u hu he hd).congr (EK.D2_eq hR hu.cap.reg (lift_c2 hR v) hv.symm)
  exact ⟨v,hv,jet_norm hR ha.le (jet_bound_transfer hR hu.cap.reg hj hv) hf,
    fun _ hx => (hg _ hx).1.trans_eq (hv hx).symm,level_of_eq hR hkn.le (h.pos _ ht) hu hv⟩

theorem slice_limit {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t)) (F : ℝ → E n → ℝ)
    (hc : ContinuousAt (Function.uncurry F) (t,x)) :
    Tendsto (fun i => F (s i) x) atTop (𝓝 (F t x)) :=
  hc.tendsto.comp (hs.prodMk_nhds (tendsto_const_nhds (x:=x)))

theorem Continuation.limit (h : Continuation R k p Q Φ) (hR : 0 < R)
    (hkn : k ≤ n) {s : ℕ → ℝ} {U : ℕ → Solution n R α} (ht : t ∈ Icc (0:ℝ) 1)
    (hs : Tendsto s atTop (𝓝 t)) (hz : Tendsto U atTop (𝓝 v)) (hδ : 0 < δ)
    (hh : ∀ i, ∀ x ∈ disk n R, δ ≤ lift (U i) x)
    (hU : ∀ i, Level k (Q (s i)-1) (pathWeight k Q Φ (s i)) (U i)) :
    Level k (Q t-1) (pathWeight k Q Φ t) v := by
  refine level_limit (g:=pathWeight k Q Φ t) (b:=fun i => Q (s i)-1) (G:=fun i => pathWeight k Q Φ (s i))
    hR hz ?_ ?_ hδ hh (weight_pos hkn (h.pos _ ht) _) hU
  · exact ((h.smooth.continuous.tendsto _).comp hs).sub tendsto_const_nhds
  · intro x hx
    have hc : ContinuousAt (Function.uncurry (pathWeight k Q Φ)) (t,x) :=
      (weight_near hkn h.smooth (h.joint _ ht x hx)).self_of_nhds.continuousAt
    exact slice_limit hs (pathWeight k Q Φ) hc

set_option maxHeartbeats 600000 in
theorem Continuation.closed (h : Continuation R k p Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k < n) (hp : p < k+1) : IsClosed (solvable R k Q Φ) := by
  obtain ⟨α,δ,M,hα,ha,hδ,hb⟩ := solution_bounds h.toDataPath hR hk hkn hp
  obtain ⟨β,hβ,hβα⟩ := exists_between hα
  refine IsSeqClosed.isClosed ?_
  intro s t hs ht
  have ht' : t ∈ Icc (0:ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall fun i => (hs i).1)
  have he (i : ℕ) : ∃ v : Solution n R α, ‖v‖ ≤ M ∧ (∀ x ∈ disk n R, δ ≤ lift v x) ∧
      Level k (Q (s i)-1) (pathWeight k Q Φ (s i)) v := by
    obtain ⟨u,hu,he,hu'⟩ := (hs i).2
    have hc : C4 R u := fun _ _ => (hu.of_le (by simp : (4:WithTop ℕ∞) ≤ ∞)).contDiffAt
    obtain ⟨v,_,hv⟩ := hb _ (hs i).1 u hu' he hc
    exact ⟨v,hv⟩
  choose v hv using he
  obtain ⟨z,w,hw,hz⟩ := bounded_subsequence (u:=v) hβα (fun i => (hv i).1)
  have hs' : Tendsto (fun j => s (w j)) atTop (𝓝 t) := ht.comp hw.tendsto_atTop
  have hU (i : ℕ) : Level k (Q (s (w i))-1) (pathWeight k Q Φ (s (w i)))
      (inclusion hβα.le (v (w i))) := (hv (w i)).2.2.lower hβα.le
  have hh (i : ℕ) (x : E n) (hx : x ∈ disk n R) :
      δ ≤ lift (inclusion hβα.le (v (w i))) x := by
    rw [lift_inclusion]
    exact (hv _).2.1 _ hx
  have hl := h.limit hR hkn.le ht' hs' hz hδ hh hU
  exact ⟨ht',h.attained hR hk hkn hp hβ (hβα.le.trans ha.le) ht' hl⟩

theorem Continuation.all (h : Continuation R k p Q Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k < n) (hp : p < k+1) (ht : t ∈ Icc (0:ℝ) 1) :
    Attained R k (Q t) (Φ t) := by
  have hc := (h.closed hR hk hkn hp).inter (isClosed_Icc (a:=(0:ℝ)) (b:=1))
  exact (hc.Icc_subset_of_forall_mem_nhdsWithin ⟨⟨le_rfl,zero_le_one⟩,h.start⟩
    (fun _ hx => h.right hR hk hkn hp hx) ht).2

end CapillaryLp.DiskSpace

