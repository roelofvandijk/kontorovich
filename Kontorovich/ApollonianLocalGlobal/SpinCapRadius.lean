module

public import Kontorovich.ApollonianLocalGlobal.CapRadius
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory

/-- A uniform cap mass estimate provides a buffered radius at each center and
scale with a boundary estimate of the same exponent. -/
theorem exists_spin_cap_radius (ν : Measure BisectorSphere) [IsFiniteMeasure ν]
    (C κ : ℝ) (_hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 2)
    (hcap : ∀ (x : BisectorSphere) (r : ℝ), 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C * r ^ κ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (x : BisectorSphere) (r : ℝ), 0 < r → r ≤ 1 →
      ∃ t ∈ Set.Icc r (2 * r), bisectorCapBoundaryBound ν D κ x t := by
  let K := max C 1 * (4 : ℝ) ^ κ
  have hK : 0 < K := by
    have hC : 0 < max C 1 := zero_lt_one.trans_le (le_max_right C 1)
    dsimp [K]
    positivity
  have hfour (x : BisectorSphere) (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) :
      (ν (bisectorCap x (4 * a))).toReal ≤ K * a ^ κ := by
    calc
      _ ≤ C * (4 * a) ^ κ := hcap x (4 * a) (by positivity) (by linarith)
      _ ≤ max C 1 * (4 * a) ^ κ :=
        mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
      _ = K * a ^ κ := by rw [Real.mul_rpow (by norm_num) ha.le, ← mul_assoc]
  refine ⟨8 * K, by positivity, ?_⟩
  intro x r hr hr₁
  let : Nonempty BisectorSphere := ⟨x⟩
  let A := bisectorCap x (4 * r)
  have hA : MeasurableSet A := measurableSet_ball
  let μ : FiniteMeasure BisectorSphere := ⟨ν.restrict A, inferInstance⟩
  let P := μ.normalize
  have hμmass : (μ.mass : ℝ) ≤ K * r ^ κ := by
    change ((ν.restrict A) Set.univ).toReal ≤ K * r ^ κ
    rw [Measure.restrict_apply' hA, Set.univ_inter]
    exact hfour x r hr hr₁
  let f (y : BisectorSphere) := dist y x / r
  have hf : Measurable f := (continuous_id.dist continuous_const).measurable.div_const r
  obtain ⟨s, hs, hsbound⟩ := exists_level_boundary_sqrt (P : Measure BisectorSphere) f hf
  let t := s * r
  have ht : t ∈ Set.Icc r (2 * r) := ⟨by dsimp [t]; nlinarith only [hs.1, hr],
    by dsimp [t]; nlinarith only [hs.2, hr]⟩
  refine ⟨t, ht, ?_⟩
  intro h hh hh₁
  let S : Set BisectorSphere := {y | |dist y x - t| ≤ h}
  by_cases hsmall : h < r
  · have hsub : S ⊆ A := by
      intro y hy
      change |dist y x - t| ≤ h at hy
      change dist y x < 4 * r
      linarith only [(abs_le.mp hy).2, ht.2, hsmall, hr]
    have hset : {y | |f y - s| ≤ h / r} = S := by
      ext y
      change |dist y x / r - s| ≤ h / r ↔ |dist y x - s * r| ≤ h
      have heq : dist y x / r - s = (dist y x - s * r) / r := by
        field_simp
      rw [heq, abs_div, abs_of_pos hr, div_le_div_iff_of_pos_right hr]
    have hP : ((P : Measure BisectorSphere) S).toReal ≤ 8 * Real.sqrt (h / r) := by
      rw [← hset]
      exact hsbound (h / r) (div_pos hh hr)
    have hpower : Real.sqrt (h / r) ≤ (h / r) ^ κ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge (div_pos hh hr)
        ((div_le_iff₀ hr).2 (by simpa using hsmall.le)) hκ₁
    have hsplit : (ν S).toReal = (μ.mass : ℝ) * ((P : Measure BisectorSphere) S).toReal := by
      have h := congrArg (fun q : NNReal => (q : ℝ)) (μ.self_eq_mass_mul_normalize S)
      change ((ν.restrict A) S).toReal = (μ.mass : ℝ) * ((P : Measure BisectorSphere) S).toReal at h
      rwa [Measure.restrict_apply' hA, Set.inter_eq_left.mpr hsub] at h
    change (ν S).toReal ≤ 8 * K * h ^ κ
    calc
      _ = (μ.mass : ℝ) * ((P : Measure BisectorSphere) S).toReal := hsplit
      _ ≤ (K * r ^ κ) * (8 * Real.sqrt (h / r)) :=
        mul_le_mul hμmass hP ENNReal.toReal_nonneg (by positivity)
      _ ≤ (K * r ^ κ) * (8 * (h / r) ^ κ) := by gcongr
      _ = _ := by
        rw [Real.div_rpow hh.le hr.le]
        have hrpow : 0 < r ^ κ := by positivity
        field_simp
  · have hsub : S ⊆ bisectorCap x (4 * h) := by
      intro y hy
      change |dist y x - t| ≤ h at hy
      change dist y x < 4 * h
      linarith only [(abs_le.mp hy).2, ht.2, le_of_not_gt hsmall, hh]
    change (ν S).toReal ≤ 8 * K * h ^ κ
    exact (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub)).trans
      ((hfour x h hh hh₁).trans (by nlinarith [mul_nonneg hK.le (Real.rpow_nonneg hh.le κ)]))

end Kontorovich.ApollonianLocalGlobal
