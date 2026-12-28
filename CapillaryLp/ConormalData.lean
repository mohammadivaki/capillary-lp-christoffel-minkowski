import CapillaryLp.TraceInterior
import CapillaryLp.BoundaryMaximum

/-! # The prescribed power and the boundary maximum along the homotopy -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

open TraceEstimate

variable {n k : ℕ} {R p δ q : ℝ} {S : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}
    {u φ : E n → ℝ} {x : E n}

theorem TraceEstimate.prescribed_conormal (hR : 0 < R)
    (hu : Solves R k q φ u) (hx : ‖x‖ = R) {g : E n → ℝ} (hg : ContDiffAt ℝ 2 g x) :
    R * fderiv ℝ (rhsRoot k q u g) x (mu R x) =
      support u x ^ ((q-1)/k) * (((q-1)/k) * g x + R * fderiv ℝ g x (mu R x)) := by
  let a := (q-1)/k
  let s := support u
  have hm := mem_disk.mpr hx.le
  have hp := support_pos hu.pos _ hm
  have hs : ContDiffAt ℝ 2 s x := support_cd2 (hu.cap.reg x hm)
  have he : fderiv ℝ s x (mu R x) = R⁻¹ * s x := by
    apply (mu_iff hR (cd2_diff hs)).mpr
    unfold s
    rw [lift_support]
    exact hu.cap.robin x hx
  have hd : DifferentiableAt ℝ (rhsRoot k q u g) x :=
    cd2_diff ((hs.rpow_const_of_ne (p:=a) hp.ne').mul hg)
  have hl := (fderiv_line hd (mu R x)).unique
    (((fderiv_line (cd2_diff hs) (mu R x)).rpow_const (p:=a)
      (Or.inl (by simp only [zero_smul,add_zero]; exact hp.ne'))).mul
      (fderiv_line (cd2_diff hg) (mu R x)))
  simp only [zero_smul,add_zero,he] at hl
  have hp' : 0 < s x := hp
  rw [hl,Real.rpow_sub_one hp'.ne']
  change _ = s x ^ a * (a * g x + _)
  field_simp

set_option maxHeartbeats 800000 in
theorem DataPath.conormal_data (h : DataPath R p S Q Φ) (hR : 0 < R)
    (k : ℕ) (hδ : 0 < δ) (M : ℝ) :
    ∃ l b A : ℝ, 0 < l ∧ 0 ≤ A ∧ ∀ t ∈ S, ∀ u, Solves R k (Q t) (Φ t) u →
      ∀ x, ‖x‖ = R → u x ∈ Icc δ M →
        let F := rhsRoot k (Q t) u (datumRoot k (Φ t))
        DifferentiableAt ℝ F x ∧ l ≤ F x ∧ F x ≤ b ∧
        ((n:ℝ)+1) * F x + R * fderiv ℝ F x (mu R x) ≤ A := by
  let G (t : ℝ) := datumRoot k (Φ t)
  let V := S ×ˢ disk n R
  let D : Set (BasePoint n) := S ×ˢ disk n R ×ˢ Icc δ M
  let i (z : BasePoint n) := (z.1,z.2.1)
  let a (z : BasePoint n) := (Q z.1 - 1)/k
  let P (z : BasePoint n) := (z.2.2 / w z.2.1) ^ a z
  let F (z : BasePoint n) := P z * G z.1 z.2.1
  let L (z : BasePoint n) := ((n:ℝ)+1) * F z + P z *
    (a z * G z.1 z.2.1 + R * fderiv ℝ (G z.1) z.2.1 (mu R z.2.1))
  have hs : IsCompact D := h.compact.prod ((disk_compact n R).prod isCompact_Icc)
  have hc : ∀ z ∈ V, ContDiffAt ℝ 2 (Function.uncurry G) z :=
    fun z hz => (h.data _ hz.1 _ hz.2).rpow_const_of_ne (h.pos _ hz.1 _ hz.2).ne'
  have hi : ContinuousOn i D := by unfold i; fun_prop
  have hi' : MapsTo i D V := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hg : ContinuousOn (fun z : BasePoint n => G z.1 z.2.1) D :=
    (show ContinuousOn (Function.uncurry G) V from
      fun z hz => (hc z hz).continuousAt.continuousWithinAt).comp hi hi'
  have hd : ContinuousOn (fun z : BasePoint n => fderiv ℝ (G z.1) z.2.1) D :=
    (show ContinuousOn (Function.uncurry fun t y => fderiv ℝ (G t) y) V from
      fun z hz => (cd_partial (F:=G) (y₀:=z.1) (x:=z.2) (hc z hz)).continuousAt.continuousWithinAt
      ).comp hi hi'
  have hμ : ContinuousOn (fun z : BasePoint n => mu R z.2.1) D :=
    (continuous_iff_continuousAt.mpr fun x => (mu_diff R x).continuousAt).comp
      continuous_snd.fst |>.continuousOn
  have hq : ContinuousOn (fun z : BasePoint n => Q z.1) D :=
    (show ContinuousOn Q S from fun _ ht => (h.exponent _ ht).continuousAt.continuousWithinAt
      ).comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have ha : ContinuousOn a D := (hq.sub (continuousOn_const (c:=1))).div_const (k:ℝ)
  have hw : ContinuousOn (fun z : BasePoint n => w z.2.1) D :=
    (w_smooth.continuous.comp continuous_snd.fst).continuousOn
  have hu (z : BasePoint n) (hz : z ∈ D) := div_pos (hδ.trans_le hz.2.2.1) (w_pos z.2.1)
  have hp : ContinuousOn P D :=
    (continuous_snd.snd.continuousOn.div hw (fun _ _ => (w_pos _).ne')).rpow ha
      (fun z hz => Or.inl (hu z hz).ne')
  have hf : ContinuousOn F D := hp.mul hg
  have hl : ContinuousOn L D := ((continuousOn_const (c:=(n:ℝ)+1)).mul hf).add
    (hp.mul ((ha.mul hg).add ((continuousOn_const (c:=R)).mul (hd.clm_apply hμ))))
  have hpos : ∀ z ∈ D, 0 < F z := fun z hz => mul_pos (Real.rpow_pos_of_pos (hu z hz) _)
    (Real.rpow_pos_of_pos (h.pos _ hz.1 _ hz.2.1) _)
  obtain ⟨B,hB⟩ := hs.bddAbove_image hf
  obtain ⟨A,hA⟩ := hs.bddAbove_image hl
  obtain ⟨l,hl',hl₀⟩ : ∃ l : ℝ, 0 < l ∧ ∀ z ∈ D, l ≤ F z := by
    by_cases hn : D.Nonempty
    · obtain ⟨z,hz,hm⟩ := hs.exists_isMinOn hn hf
      exact ⟨_,hpos z hz,fun _ hy => hm hy⟩
    exact ⟨1,one_pos,fun _ hz => (hn ⟨_,hz⟩).elim⟩
  refine ⟨l,B,max 0 A,hl',le_max_left _ _,?_⟩
  intro t ht u hsol x hx hv
  have hy := mem_disk.mpr hx.le
  have hz : (t,x,u x) ∈ D := ⟨ht,hy,hv⟩
  have hg' := family_slice (F:=G) (hc (t,x) ⟨ht,hy⟩)
  dsimp only
  have hdiff : DifferentiableAt ℝ (rhsRoot k (Q t) u (G t)) x :=
    cd2_diff (((support_cd2 (hsol.cap.reg _ hy)).rpow_const_of_ne (p:=(Q t-1)/k)
      (support_pos hsol.pos _ hy).ne').mul hg')
  have hb : F (t,x,u x) ≤ B := hB ⟨(t,x,u x),hz,rfl⟩
  refine ⟨hdiff,hl₀ (t,x,u x) hz,hb,?_⟩
  rw [prescribed_conormal hR hsol hx hg']
  change L (t,x,u x) ≤ max 0 A
  exact (hA ⟨(t,x,u x),hz,rfl⟩).trans (le_max_right _ _)

theorem DataPath.boundary_bound (h : DataPath R p S Q Φ) (hR : 0 < R)
    (hk : 2 ≤ k) (hkn : k ≤ n) (hδ : 0 < δ) (M : ℝ) :
    ∃ c B : ℝ, 0 < c ∧ ∀ t ∈ S, ∀ u, Solves R k (Q t) (Φ t) u → ∀ x, ‖x‖ = R →
      C3 R u → u x ∈ Icc δ M → IsMaxOn (sigma 1 u) (disk n R) x →
      c ≤ rootDirection k (Hess u x) (Hess w x) (muSquare R x) ∧ sigma 1 u x ≤ B := by
  obtain ⟨l,b,A,hl,hA,hdata⟩ := h.conormal_data hR k hδ M
  obtain ⟨c,hc,hlow⟩ := conormal_lower (b:=b) hk hl hA n
  refine ⟨c,A/c,hc,?_⟩
  intro t ht u hu x hx hd hv hm
  let F := rhsRoot k (Q t) u (datumRoot k (Φ t))
  have hk' : 1 ≤ k := by omega
  have he (y) (hy : y ∈ disk n R) : F y ^ k = sigma k u y := by
    unfold F rhsRoot datumRoot
    rw [mul_pow,root_power hk' (support_pos hu.pos _ hy),root_power hk' (h.pos _ ht _ hy),
      Real.rpow_one,hu.eqn y hy]
  obtain ⟨hF,h₁,h₂,h₃⟩ := hdata t ht u hu x hx hv
  obtain ⟨hT,hZ,hr,hi,hM⟩ := TraceEstimate.boundary hR hk hkn hu.cap hd hx hF
    (hl.trans_le h₁) he hm
  have ha : 0 ≤ sigma 1 u x := by
    rw [sigma]
    have := area_pos hu.cap 1 (mem_disk.mpr hx.le)
    have := (Hess_w_pos x).det_pos
    positivity
  exact hlow _ _ _ _ _ ha h₁ h₂ hr.le hT hZ (hi.trans h₃) hM

end CapillaryLp
