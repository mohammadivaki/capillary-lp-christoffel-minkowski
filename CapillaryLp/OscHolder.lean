import CapillaryLp.OscIterate
import CapillaryLp.MixedMatrix

/-! # The initial Hölder bound and recovery of the Hessian -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.EK

variable {n N : ℕ} {R r S ρ h l L B M K J δ γ θ : ℝ} {α : ℝ≥0} {x y z a b : E n}
    {u : E n → ℝ} {A : E n → Mat n} {f g : Fin N → E n → ℝ}
variable {d : Directions n l L}

open DiskSpace
open scoped Matrix.Norms.Elementwise

theorem good_of_holds (d : Directions n l L) (hR : 0 < R)
    (hu : Holds α (D2 u) (disk n (2*R))) : ∃ J, 0 ≤ J ∧ Good R α (dd d u) J := by
  obtain ⟨K,hK⟩ := hu
  refine ⟨d.N * (K * (2*R)^(α:ℝ)),by positivity,?_⟩
  intro x S hS hs hx r hr hr'
  rw [mul_assoc]
  apply osc_bound hr
  intro i y hy z hz
  have hc : dist y z ≤ 2*R * (r/S) := by
    refine (dist_triangle_right y z x).trans ?_
    have he := mul_le_mul_of_nonneg_right hs (show 0 ≤ r/S by positivity)
    rw [show S*(r/S) = r by field_simp] at he
    linarith [mem_ball.mp hy,mem_ball.mp hz]
  have hb : dd d u i y - dd d u i z ≤ dist (D2 u y) (D2 u z) := by
    have hh := (D2 u y - D2 u z).le_opNorm₂ (d.ξ i) (d.ξ i)
    rw [dist_eq_norm]
    refine (le_abs_self _).trans ?_
    simpa [dd,d.unit,Real.norm_eq_abs] using hh
  refine hb.trans ((hK.dist_le (in_disk hr' hx hy) (in_disk hr' hx hz)).trans ?_)
  rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hc α.coe_nonneg) (by positivity)

theorem diagonal_eq (hu : ContDiffAt ℝ 2 u x) (a b : E n) :
    2 * D2 u x ((Real.sqrt 2)⁻¹ • (a+b)) ((Real.sqrt 2)⁻¹ • (a+b)) =
      D2 u x a a + D2 u x b b + 2 * D2 u x a b := by
  have hsym : D2 u x b a = D2 u x a b := (hu.isSymmSndFDerivAt (by simp)).eq _ _
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp [map_smul,map_add,hsym]
  field_simp
  rw [hs]
  ring

theorem hess_bound (hu : ContDiff ℝ 2 u) (h : ∀ i, |dd d u i x - dd d u i y| ≤ B)
    (hB : 0 ≤ B) : ‖Hess u x - Hess u y‖ ≤ 2*B := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  have ha (i : Fin n) : |D2 u x (e i) (e i) - D2 u y (e i) (e i)| ≤ B := by
    obtain ⟨r,he⟩ := d.axes i
    simpa only [dd,he] using h r
  intro i j
  rw [Matrix.sub_apply,Hess_apply,Hess_apply,Real.norm_eq_abs]
  by_cases hij : i = j
  · subst j
    exact (ha i).trans (by linarith)
  obtain ⟨r,hr⟩ := d.diagonal i j hij
  have he (z : E n) : 2 * dd d u r z =
      D2 u z (e i) (e i) + D2 u z (e j) (e j) + 2 * D2 u z (e i) (e j) := by
    rw [dd,hr,diagonal_eq hu.contDiffAt]
  have hi := abs_le.mp (ha i)
  have hj := abs_le.mp (ha j)
  have ht := abs_le.mp (h r)
  apply abs_le.mpr
  constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2,ht.1,ht.2,he x,he y]

theorem Planes.direction_estimate (H : Planes R l L K M u A) (hR : 0 < R)
    (hg : Good R α (dd d u) B) (hB : 0 ≤ B) (_hM : 0 ≤ M)
    (hx : x ∈ disk n R) (hy : y ∈ disk n R) (i : Fin d.N) :
    |dd d u i x - dd d u i y| ≤ max B (2*M) * (2/R)^(α:ℝ) * dist x y ^ (α:ℝ) := by
  have hb : 0 ≤ max B (2*M) := le_max_of_le_left hB
  by_cases he : x = y
  · subst y
    rw [sub_self,abs_zero]
    positivity
  have hd := dist_pos.mpr he
  rw [mul_assoc,← Real.mul_rpow (by positivity) hd.le,
    show 2/R * dist x y = 2 * dist x y / R by ring]
  have hx' : closedBall x R ⊆ disk n (2*R) := by
    intro z hz
    rw [disk,mem_closedBall]
    linarith [dist_triangle z x 0,mem_closedBall.mp hx,mem_closedBall.mp hz]
  rcases le_total (2 * dist x y) R with ht|ht
  · refine (osc_pair (H.dd_le d ht hx') (mem_ball_self (by positivity))
      (mem_ball.mpr (by rw [dist_comm]; linarith)) i).trans ?_
    exact ((hg.mono (le_max_left _ _)) _ _ hR le_rfl hx' _ (by positivity) ht)
  · have him : disk n R ⊆ disk n (2*R) := closedBall_subset_closedBall (by linarith)
    refine le_trans (b:=2*M) ?_ ((le_max_right _ _).trans (le_mul_of_one_le_right hb
      (Real.one_le_rpow ((le_div_iff₀ hR).mpr (by simpa)) α.coe_nonneg)))
    unfold dd
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (H.bound _ (him hx) _ (d.unit i))
      (H.bound _ (him hy) _ (d.unit i)))

theorem estimate (hn : 0 < n) (hl : 0 < l) (hL : l ≤ L)
    (hR : 0 < R) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ (α C : ℝ≥0), 0 < α ∧ α < 1 ∧ ∀ u A, Planes R l L K M u A →
      Holds α (D2 u) (disk n (2*R)) → HolderOnWith C α (D2 u) (disk n R) := by
  obtain ⟨d⟩ := directions hn hl hL
  obtain ⟨α,B,hα,ha,hB,h⟩ := uniform_osc d hR hK hM
  let T := max B (2*M) * (2/R)^(α:ℝ)
  have ht : 0 ≤ T := by unfold T; positivity
  obtain ⟨C,hC,hc⟩ := (toBil n).bound
  refine ⟨α,⟨C * (2*T),by positivity⟩,hα,ha,fun u A H hu =>
    HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  have he := h u A H (good_of_holds d hR hu)
  have hf := H.direction_estimate hR he hB hM hx hy
  have hg := hess_bound H.reg hf (mul_nonneg ht (by positivity))
  rw [dist_eq_norm,← toBil_Hess H.reg.contDiffAt,← toBil_Hess H.reg.contDiffAt,← map_sub]
  refine (hc _).trans
    ((mul_le_mul_of_nonneg_left hg hC.le).trans ?_)
  change C * (2 * (T * dist x y ^ (α:ℝ))) ≤ C * (2*T) * dist x y ^ (α:ℝ)
  simp only [mul_assoc,le_refl]

end CapillaryLp.EK

