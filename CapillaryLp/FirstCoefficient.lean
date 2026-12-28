import CapillaryLp.BaseFace

/-! # The first coefficient in exterior parallel volume -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory Steiner
open scoped ENNReal

variable {K : Solid (n+1)} {z p : Space n} {S : Set (E n)} {k j : ℕ} {r : ℝ}

variable {f g : E n → ℝ} {e : E n → E (n+1)} {W : Set (E (n+1))}

variable {q d : E (n+1)} {a b : ℝ}

theorem top_term (K : Solid (n+1)) : term K 0 = areaMeasure K n := by
  rw [term_eq (k:=n) K (by simp),finrank_euclideanSpace_fin,Nat.add_sub_cancel,
    Nat.choose_self,Nat.cast_one,one_smul]

theorem top_derivative (K : Solid (n+1)) (W : Set (E (n+1))) :
    Tendsto (fun r : ℝ => (tube K r).real W / r) (𝓝[>] 0)
      (𝓝 ((areaMeasure K n).real W)) := by
  let f (r : ℝ) :=
    ∑ i ∈ Finset.range (n+1), (term K i).real W / (i+1:ℝ) * r^i
  have hc : Continuous f := by unfold f; fun_prop
  have he : f 0 = (areaMeasure K n).real W := by
    unfold f
    rw [Finset.sum_eq_single 0]
    · simp [top_term]
    · exact fun i _ hi => by rw [zero_pow hi,mul_zero]
    · simp
  rw [← he]
  refine (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h := (expansion K).real hr W
  rw [finrank_euclideanSpace_fin] at h
  exact h.symm

theorem bottom_area (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    areaMeasure (solid R u) n {-vertical n} = volume (footprint R u) := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (footprint_compact hu).measure_lt_top.ne).mp
  refine tendsto_nhds_unique (top_derivative _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [measureReal_def,tube_apply _ _ (measurableSet_singleton _),bottom_tube hn hR hu,
    ambient_volume]
  change _ = (volume.prod volume (_ ×ˢ Ioo (-r) 0)).toReal / r
  rw [Measure.prod_prod,Real.volume_Ioo,zero_sub,neg_neg,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hr'.le,mul_div_cancel_right₀ _ hr'.ne']

def otherNormals (n : ℕ) (R : ℝ) := (normalCap n R ∪ {-vertical n})ᶜ

theorem otherNormals_meas (n : ℕ) (R : ℝ) : MeasurableSet (otherNormals n R) :=
  (((direction_meas n).measurableSet_image' measurableSet_closedBall).union
    (measurableSet_singleton _)).compl

theorem foot_on_rim (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hd : 0 < ‖gap (solid R u) q‖)
    (hw : unit (gap (solid R u) q) ∈ otherNormals n R) :
    foot (solid R u) q ∈ rim R u := by
  have hf := foot_support (solid R u) q
  rcases normal_cases hR (gap (solid R u) q) with ⟨b,hb,he⟩|⟨x,hx,a,b,ha,hb,hr,he⟩
  · have hb' : 0 < b := hb.lt_of_ne (by
      rintro rfl
      rw [zero_smul] at he
      exact norm_pos_iff.mp hd he)
    rw [he,unit_smul hb' (by rw [norm_neg,vertical_unit])] at hw
    exact (hw (Or.inr rfl)).elim
  · rw [he] at hf hw
    have hb' : 0 < b := hb.lt_of_ne (by
      intro h
      rw [← h,zero_smul,sub_zero,unit_smul ha (direction_unit x)] at hw
      exact hw (Or.inl ⟨x,hx,rfl⟩))
    exact ⟨x,mem_sphere_zero_iff_norm.mpr (hr hb'),
      (tilted_exposed hn hR hu hx ha hb hr hf).symm⟩

end CapillaryLp

