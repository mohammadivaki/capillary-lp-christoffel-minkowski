import CapillaryLp.Correction

/-! # The uniform boundary estimate from the mixed discriminant equation -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.EK

variable {n N : ℕ} {R r S ρ h l L B M K J δ γ θ : ℝ} {α : ℝ≥0} {x y z a b : E n}
    {u : E n → ℝ} {A : E n → Mat n} {f g : Fin N → E n → ℝ}

open DiskSpace Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {X Y P Q : Mat n} {V W : Set (Mat n)}

variable {D C : ℝ≥0}

def hessSet (n : ℕ) (D : ℝ≥0) : Set (Mat n) :=
  matOf n '' closedBall (0:Bil n) D

theorem hessSet_compact (n : ℕ) (D : ℝ≥0) : IsCompact (hessSet n D) :=
  (isCompact_closedBall _ _).image (matOf n).continuous

def weightSet (n : ℕ) (R : ℝ) : Set (Mat n) := Hess w '' disk n R

theorem weightSet_compact (n : ℕ) (R : ℝ) : IsCompact (weightSet n R) :=
  (disk_compact n R).image_of_continuousOn fun x _ =>
    (cd3_Hess (w_cd3 x)).continuousAt.continuousWithinAt

theorem weightSet_pd : ∀ P ∈ weightSet n R, P.PosDef := by
  rintro _ ⟨x,_,rfl⟩
  exact Hess_w_pos x

theorem frame_exists (hR : 0 < R) (hu : Cap R u) (h : DiskSpace.JetBound R D u)
    (ht : LipschitzOnWith C (reflect R (Hess (w (n:=n)))) (disk n (2*R)))
    (hs : LipschitzOnWith C (shrink (n:=n) R) (disk n (2*R)))
    (hc : LipschitzOnWith C (correction R u) (disk n (2*R)))
    (hb : ∀ x ∈ disk n (2*R), ‖correction R u x‖ ≤ C)
    (hm : LipschitzOnWith C (area k u ∘ foot R) (disk n (2*R)))
    (hl : ∀ x ∈ disk n R, δ ≤ area k u x) :
    Nonempty (Frame R k δ C (conjugates R (hessSet n D))
      (conjugates R (weightSet n R)) (kelvin R u)) := by
  have he (x : E n) : md k (reflect R (Hess u) x) (reflect R (Hess w) x) =
      (area k u ∘ foot R) x := reflect_md hR k _ _ x
  refine ⟨⟨reflect R (Hess u),reflect R (Hess w),shrink R,correction R u,
    (of_c2 hu.reg hu.robin).kelvin_cd hR,fun _ hx => reflect_mem hR ?_ hx,
    fun x _ => reflect_pd hR (fun _ hz => hu.Hess_posDef hz) x,
    fun _ hx => reflect_mem hR (fun _ hz => mem_image_of_mem _ hz) hx,?_,
    fun _ _ => shrink_mem hR _,hb,fun _ _ => kelvin_formula hR hu.reg hu.robin _,
    ht,hs,hc,?_⟩⟩
  · intro y hy
    exact ⟨D2 u y,mem_closedBall_zero_iff.mpr (h.second _ hy),matOf_Hess u y⟩
  · intro x _
    rw [he]; exact hl _ (foot_mem hR _)
  · simpa only [he] using hm

theorem D2_eq {v : E n → ℝ} (hR : 0 < R) (hu : C2 R u) (hv : C2 R v)
    (he : EqOn u v (disk n R)) : EqOn (D2 u) (D2 v) (disk n R) := by
  intro x hx
  rw [← toBil_Hess (hu _ hx),← toBil_Hess (hv _ hx),disk_Hess_eq hR hu hv he hx]

theorem common_constant (a b c d e : ℝ≥0) :
    ∃ C, a ≤ C ∧ b ≤ C ∧ c ≤ C ∧ d ≤ C ∧ e ≤ C := by
  refine ⟨max a (max b (max c (max d e))),?_⟩
  simp only [le_max_iff,le_refl,true_or,or_true,and_self]

theorem uniform_estimate {ι : Type*} {U : ι → E n → ℝ}
    (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n) (hδ : 0 < δ)
    (hu : ∀ i, Cap R (U i)) (hd : ∀ i, C3 R (U i)) (h : ∀ i, DiskSpace.JetBound R D (U i))
    (hl : ∀ i, ∀ x ∈ disk n R, δ ≤ area k (U i) x)
    (hm : ∀ i, LipschitzOnWith C (area k (U i)) (disk n R)) :
    ∃ (α B : ℝ≥0), 0 < α ∧ α < 1 ∧ ∀ i, HolderOnWith B α (D2 (U i)) (disk n R) := by
  obtain ⟨T,ht⟩ := reflect_weight_lip n hR
  obtain ⟨S,hs⟩ := shrink_lip n hR
  obtain ⟨L,hf⟩ := foot_lip n hR
  obtain ⟨K,M,hc⟩ := correction_uniform hR (fun i => (hu i).reg) (fun i => (hu i).robin) h
  obtain ⟨J,hT,hS,hK,hM,hL⟩ := common_constant T S K M (C*L)
  obtain ⟨α,B,hα,ha,he⟩ := frame_estimate hR hk hkn hδ J
    (conjugates_compact hR (hessSet_compact n D)) (conjugates_compact hR (weightSet_compact n R))
    (conjugates_pd hR weightSet_pd)
  refine ⟨α,B,hα,ha,fun i => ?_⟩
  have hv : LipschitzOnWith J (correction R (U i)) (disk n (2*R)) :=
    holderOnWith_one.mp ((hc i).1.mono_const hK)
  have hg := (hm i).comp hf (show MapsTo (foot R) (disk n (2*R)) (disk n R) from
    fun _ _ => foot_mem hR _)
  obtain ⟨F⟩ := frame_exists hR (hu i) (h i) (ht.weaken hT) (hs.weaken hS)
    hv (fun _ hx => ((hc i).2 _ hx).trans (NNReal.coe_le_coe.mpr hM)) (hg.weaken hL) (hl i)
  have he' := he _ F (kelvin_holds hR (hd i) (hu i).robin hα ha.le hv)
  exact he'.congr (D2_eq hR (fun _ _ => F.reg.contDiffAt) (hu i).reg kelvin_in)

end CapillaryLp.EK

