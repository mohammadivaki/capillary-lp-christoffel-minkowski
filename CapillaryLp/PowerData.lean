import CapillaryLp.EndpointResult

/-! # The right-hand side and solutions in the even Robin space -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {k : ℕ} {a p q θ : ℝ} {φ : E n → ℝ} {w₀ u v : Solution n R α} {G : ℝ → Target n R α}

theorem power_data (hR : 0 < R) (hα : α ≤ 1) (hk : k ≤ n)
    (hφ : Smooth R φ) (hp : Positive R φ) (he : EvenOn R φ) (p : ℝ) :
    ∃ G : ℝ → Target n R α, (∀ q ∈ Icc 1 p, ContDiffAt ℝ ∞ G q) ∧
      ∀ q ∈ Icc 1 p, ∀ z : disk n R, (G q).val z = weight k (q-1) (psi k p φ q) z := by
  obtain ⟨f,hf,hf'⟩ := extend_disk (f:=φ) (m:=⊤) hR (fun _ hx => (hφ _ hx).contDiffWithinAt)
  have hh (q : ℝ) (x : E n) (hx : x ∈ disk n R) :
      SmoothNear (Function.uncurry (psi k p f)) (q,x) := by
    have hc : ContDiff ℝ ∞ (fun z : ℝ × E n => (z.1 + (k:ℝ) - 1) / (p + k - 1)) := by
      simp only [div_eq_mul_inv]
      fun_prop
    have hpos : 0 < f (q,x).2 := (hp x hx).trans_eq (hf' hx).symm
    filter_upwards [(hf.continuous.comp continuous_snd).continuousAt.eventually
      (lt_mem_nhds hpos)] with z hz
    exact (hf.contDiffAt.comp z contDiffAt_snd).rpow hc.contDiffAt (show 0 < f z.2 from hz).ne'
  have he' (q : ℝ) : EvenOn R (psi k p f q) := by
    intro x hx
    rw [psi,psi,hf' (by simpa using hx : -x ∈ disk n R),hf' hx,he _ hx]
  obtain ⟨G,hG,hG'⟩ := data_family (S:=Icc 1 p) (F:=pathWeight k id (psi k p f)) hα
    (fun q _ _ hx => weight_near hk contDiff_id (hh q _ hx))
    (fun q _ => weight_even (he' q) _ _)
  refine ⟨G,hG,fun q hq z => ?_⟩
  rw [hG' q hq z]
  simp only [pathWeight,id_eq,weight,psi,hf' z.2]

theorem Strict.solves (h : Strict u) (hR : 0 < R) (hk : k ≤ n)
    (hw : EqOn (lift w₀) (model R) (disk n R))
    (he : ∀ z : disk n R, (curvature k ((q-1,w₀),u)).val z = weight k (q-1) φ z) :
    Solves R k q φ (lift u) := by
  refine ⟨h.cap,h.pos,fun x hx => (equation_iff hk (h.pos _ hx)).mpr ?_⟩
  exact (curvature_model hR hw h.pos k (q-1) ⟨x,hx⟩).symm.trans (he _)

theorem power_exists (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) (ha : α ≤ 1) (hq : q ∈ Icc 1 p) :
    ∃ v : Solution n (Real.tan θ) α, Solves (Real.tan θ) k q (psi k p φ q) (lift v) := by
  have hh := hφ.power hk hp.le hq.1
  obtain ⟨u,hu,he,hs⟩ := existence hθ.tan_pos hk hkn hq.1 (hq.2.trans_lt hpk)
    hh.smooth hh.pos hh.even (hh.datum hθ)
  obtain ⟨v,hv⟩ := bundle_c3 ha (fun _ _ =>
    (hu.of_le (by simp : (3:WithTop ℕ∞) ≤ ∞)).contDiffAt) hs.cap.robin he
  obtain ⟨b,hb⟩ := exists_model (R:=Real.tan θ) n ha
  have hc := strict_of_eq hθ.tan_pos hs.cap hs.pos hv
  exact ⟨v,hc.solves hθ.tan_pos hkn.le hb
    ((level_of_eq hθ.tan_pos hkn.le hh.pos hs hv).curv hθ.tan_pos hb)⟩

end CapillaryLp.DiskSpace

