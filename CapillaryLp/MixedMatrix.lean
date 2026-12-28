import CapillaryLp.Angular
import CapillaryLp.RankAffine

/-! # Reconstruction of the bilinear form of the Hessian -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {s : Set (E n)}
  {U : X → Solution n R α} {O : X → End n} {u : E n → ℝ}

variable {A P : X → E n → Mat n} {k : ℕ}

theorem mixed_matrix (h : ∀ i j, AllMixed s m (fun t x => A t x i j)) :
    AllMixed s m A := by
  let L (i j : Fin n) (t : X) (x : E n) := Matrix.single i j (A t x i j)
  have hc (i j : Fin n) : AllMixed s m (L i j) := by
    have hc' : AllMixed s m (fun _ : X => fun _ : E n => Matrix.single i j (1:ℝ)) :=
      DiskSpace.static contDiffOn_const
    refine ((h i j).smul hc').ext ?_
    intro t x _
    simp [L,smul_single]
  refine AllMixed.ext (F:=fun t x => ∑ i, ∑ j, L i j t x) ?_ ?_
  · exact AllMixed.sum (L:=fun i t x => ∑ j, L i j t x) Finset.univ
      (fun i => AllMixed.sum (L:=L i) Finset.univ (hc i))
  · exact fun t x _ => matrix_eq_sum_single (A t x)

def toBil (n : ℕ) : Mat n →L[ℝ] Bil n :=
  ContinuousLinearMap.compL ℝ (E n) (E n) (Form n) (innerSL ℝ) ∘L action n

theorem toBil_eq (A : Mat n) (a b : E n) : toBil n A a b = form A a b := inner_act A a b

theorem toBil_Hess (hu : ContDiffAt ℝ 2 u x) : toBil n (Hess u x) = D2 u x := by
  ext a b
  rw [toBil_eq,form_Hess hu]

theorem mixed_hessian (hR : 0 < R) (hs : s ⊆ disk n R)
    (h : AllMixed s m (fun t x => Hess (lift (U t)) x)) :
    AllMixed s m (fun t x => D2 (lift (U t)) x) :=
  (h.linear (toBil n)).ext fun _ _ hx => (toBil_Hess (lift_c2 hR _ _ (hs hx))).symm

theorem md_pair_cd (k : ℕ) (p : Mat n × Mat n) :
    ContDiffAt ℝ ∞ (fun v : Mat n × Mat n => md k v.1 v.2) p :=
  md_cd (U:=Prod.fst) (V:=Prod.snd) contDiffAt_fst contDiffAt_snd k

theorem mixed_md (k : ℕ) (h : AllMixed s m A) (h' : AllMixed s m P) :
    AllMixed s m (fun t x => md k (A t x) (P t x)) := by
  let F (z : Mat n × Mat n) := md k z.1 z.2
  have hc : ∀ p, ContDiffAt ℝ ∞ F p := md_pair_cd k
  have ht := (h.pair h').map (g:=F) (fun x _ => hc (A 0 x,P 0 x))
  exact ht

theorem mixed_outer (s : Set (E n)) (m : ℕ) :
    AllMixed s m (fun _ : X => fun x => CapillaryLp.outer x x) :=
  DiskSpace.static ((tensor n).contDiff.clm_apply contDiff_id).contDiffOn

theorem mixed_weight (s : Set (E n)) (m : ℕ) :
    AllMixed s m (fun _ : X => Hess w) := by
  have hc : ContDiff ℝ ∞ (D2 (w (n:=n))) :=
    (w_smooth.fderiv_right (m:=∞) (by simp)).fderiv_right (by simp)
  have hh : ContDiff ℝ ∞ (Hess (w (n:=n))) := (matOf n).contDiff.comp hc
  exact DiskSpace.static (hh.of_le (by simp)).contDiffOn

end CapillaryLp.DiskSpace

