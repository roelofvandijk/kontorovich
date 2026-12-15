module
public import Kontorovich.ApollonianLocalGlobal.SpinCapRadius

/-! BK (5.22). A sufficient input for the selected cap radii is the upper
half of the Stratmann–Velani global measure formula, in the form of
Fraser and Stuart, Theorem 2.2, The Assouad spectrum of Kleinian limit sets
and Patterson–Sullivan measure. The assumption below uses chordal distance,
cusp rank at most two and depth at most elapsed time. It is not a theorem
about the concrete weak limit until the geometric hypotheses are supplied. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped InnerProductSpace Classical


theorem spin_cap_exponent {δ κ t depth rank : ℝ} (hd : 1 < δ) (hd' : δ < 2)
    (hk : κ ≤ δ-1) (ht : 0 < t) (h₁ : 0 ≤ depth) (h₂ : depth ≤ t) (hr : rank ≤ 2) :
    Real.exp (-t*δ) * Real.exp (-depth*(δ-rank)) ≤ Real.exp (-t*κ) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hr h₁,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hd'.le),
    mul_le_mul_of_nonneg_left hk ht.le,mul_pos ht (sub_pos.mpr hd)]

theorem spin_cap_of_global_measure_explicit (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (δ M : ℝ) (hd : 1 < δ) (hd' : δ < 2) (hm : 0 < M)
    (hglobal : ∀ᵐ z ∂ν, ∀ t : ℝ, 0 < t → ∃ depth rank : ℝ, 0 ≤ depth ∧ depth ≤ t ∧
      rank ≤ 2 ∧ (ν (bisectorCap z (Real.exp (-t)))).toReal ≤
        M*(Real.exp (-t*δ) * Real.exp (-depth*(δ-rank)))) :
    let κ := min (δ-1) (1/2)
    ∃ C : ℝ, ∀ x : BisectorSphere, ∀ r : ℝ,
      0 < r → r ≤ 4 → (ν (bisectorCap x r)).toReal ≤ C*r^κ := by
  intro κ
  have hk : 0 < κ := lt_min (by linarith) (by norm_num)
  refine ⟨max M 1 * 2^κ,?_⟩
  intro x r hr _
  have hpos : 0 < 2*r := by positivity
  have hm' : 0 < max M 1 := hm.trans_le (le_max_left _ _)
  rw [mul_assoc,← Real.mul_rpow (by norm_num) hr.le]
  by_cases h : 1 ≤ 2*r
  · exact (show (ν (bisectorCap x r)).toReal ≤ 1 from measureReal_le_one).trans
      (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_rpow h hk.le))
  by_cases hz : ν (bisectorCap x r) = 0
  · rw [hz,ENNReal.toReal_zero]; positivity
  let P (z : BisectorSphere) := ∀ t : ℝ, 0 < t → ∃ depth rank : ℝ, 0 ≤ depth ∧ depth ≤ t ∧
    rank ≤ 2 ∧ (ν (bisectorCap z (Real.exp (-t)))).toReal ≤
      M*(Real.exp (-t*δ) * Real.exp (-depth*(δ-rank)))
  have hez : ∃ z ∈ bisectorCap x r, P z := by
    by_contra! hnone
    apply hz
    exact measure_mono_null (show bisectorCap x r ⊆ {z | ¬ P z} from fun z hz => hnone z hz)
      (ae_iff.mp hglobal)
  obtain ⟨z,hz',hg⟩ := hez
  let t := -Real.log (2*r)
  have ht : 0 < t := neg_pos.mpr (Real.log_neg hpos (lt_of_not_ge h))
  obtain ⟨d,k,h₁,h₂,hk',hb⟩ := hg t ht
  have he : Real.exp (-t) = 2*r := by unfold t; rw [neg_neg,Real.exp_log hpos]
  have hi : bisectorCap x r ⊆ bisectorCap z (Real.exp (-t)) := by
    intro y hy
    change dist y z < Real.exp (-t)
    change dist y x < r at hy
    change dist z x < r at hz'
    linarith only [he,dist_triangle_right y z x,hy,hz']
  have he' : Real.exp (-t*κ) = (2*r)^κ := by
    unfold t
    rw [neg_neg,Real.rpow_def_of_pos hpos]
  refine (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hi)).trans (hb.trans ?_)
  exact mul_le_mul (le_max_left _ _) ((spin_cap_exponent hd hd' (min_le_left _ _)
    ht h₁ h₂ hk').trans_eq he') (by positivity) hm'.le

theorem spin_cap_of_global_measure (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (δ M : ℝ) (hd : 1 < δ) (hd' : δ < 2) (hm : 0 < M)
    (hglobal : ∀ᵐ z ∂ν, ∀ t : ℝ, 0 < t → ∃ depth rank : ℝ, 0 ≤ depth ∧ depth ≤ t ∧
      rank ≤ 2 ∧ (ν (bisectorCap z (Real.exp (-t)))).toReal ≤
        M*(Real.exp (-t*δ) * Real.exp (-depth*(δ-rank)))) :
    ∃ C κ : ℝ, 0 < κ ∧ κ ≤ 1/2 ∧ ∀ x : BisectorSphere, ∀ r : ℝ,
      0 < r → r ≤ 4 → (ν (bisectorCap x r)).toReal ≤ C*r^κ := by
  obtain ⟨C, hC⟩ := spin_cap_of_global_measure_explicit ν δ M hd hd' hm hglobal
  exact ⟨C, min (δ-1) (1/2), lt_min (by linarith) (by norm_num), min_le_right _ _, hC⟩

end Kontorovich.ApollonianLocalGlobal
