module

public import Kontorovich.ApollonianLocalGlobal.BisectorRadialError
public import Kontorovich.ApollonianLocalGlobal.BisectorCountRepaired
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-! The radial error for averaged coefficients in full-twist bisectors. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set
open scoped InnerProductSpace

/-- Average a vector over the compact rotations whose forward endpoint belongs to a prescribed set. -/
@[expose] def bcrAngularAverage {μ : Measure BKSpinGroup} (m : Measure bkRayleighCompactSubgroup)
    (ρ : BKUnitaryAction (SpinLp 1 μ)) (Φ : Set BisectorSphere) (v : SpinLp 1 μ) : SpinLp 1 μ :=
  ∫ k in {k : bkRayleighCompactSubgroup | bkBoundaryAction k.val bkNorthPole ∈ Φ},
    ρ.operator k⁻¹.val v ∂m

private theorem bcr_angular_average_norm {μ : Measure BKSpinGroup}
    (m : Measure bkRayleighCompactSubgroup) [IsProbabilityMeasure m]
    (ρ : BKUnitaryAction (SpinLp 1 μ)) (Φ : Set BisectorSphere) (v : SpinLp 1 μ) :
    ‖bcrAngularAverage m ρ Φ v‖ ≤ ‖v‖ := by
  unfold bcrAngularAverage
  have hn := norm_integral_le_of_norm_le
    (μ := m.restrict {k : bkRayleighCompactSubgroup | bkBoundaryAction k.val bkNorthPole ∈ Φ})
    (f := fun k : bkRayleighCompactSubgroup => ρ.operator k⁻¹.val v)
    (integrable_const ‖v‖) (Filter.Eventually.of_forall fun k => by rw [(ρ.operator _).norm_map])
  refine hn.trans ?_
  rw [integral_const, smul_eq_mul]
  have hmass : (m.restrict {k : bkRayleighCompactSubgroup |
      bkBoundaryAction k.val bkNorthPole ∈ Φ}).real univ ≤ 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    have hle : m {k : bkRayleighCompactSubgroup | bkBoundaryAction k.val bkNorthPole ∈ Φ} ≤ 1 :=
      (measure_mono (subset_univ _)).trans (by simp)
    simpa using ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hle
  simpa only [measureReal_def] using mul_le_of_le_one_left (norm_nonneg v) hmass

theorem bcr_angular_radial_error (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    ∃ (m : Measure bkRayleighCompactSubgroup) (C : ℝ), IsProbabilityMeasure m ∧
      m.IsHaarMeasure ∧ 0 < C ∧
      ∀ (A : BisectorCartan) {Φ Ψ : Set BisectorSphere}, IsOpen Φ → IsOpen Ψ →
      ∀ {s q L T : ℝ}, 1 < s → s < 2 → 0 < 2*q → 2*q < s-1 → 2 < T →
      ∀ (ρ : BKUnitaryAction (SpinLp 1 μ)) (v w : SpinLp 1 μ) (z : ℂ),
        (∀ t, 1 ≤ t →
          ‖(Real.exp ((2-s)*t) : ℂ) *
            ⟪ρ.operator (bkCartanRay t) (bcrAngularAverage m ρ Ψ v), bcrAngularAverage m ρ Φ w⟫_ℂ -
            z‖ ≤ L * Real.exp (-2*q*t)) →
        ‖(∫ g in bisectorAmbientBall A Φ Ψ T, ⟪ρ.operator g v, w⟫_ℂ ∂μ) -
          (C : ℂ) * z * ((T^s/s : ℝ) : ℂ)‖ ≤
          C * (2*Real.exp 1+6) * (‖v‖*‖w‖+L+‖z‖) * T^(s-2*q) := by
  obtain ⟨m,C,hm,hm',hC,hI⟩ := bcr_angular_integral μ
  let : IsProbabilityMeasure m := hm
  refine ⟨m,C,hm,hm',hC,?_⟩
  intro A Φ Ψ hΦ hΨ s q L T hs hs' hq hqs hT ρ v w z hz
  let uΦ := bcrAngularAverage m ρ Φ w
  let uΨ := bcrAngularAverage m ρ Ψ v
  let f := fun t : ℝ => ⟪ρ.operator (bkCartanRay t) uΨ, uΦ⟫_ℂ
  have hc : Continuous bkCartanRay := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [bisectorCartanDiagonal] <;> fun_prop
  have hf : Continuous f :=
    continuous_inner.comp (((ρ.strong_continuous uΨ).comp hc).prodMk continuous_const)
  have hb (t : ℝ) (_ : 0 ≤ t) : ‖f t‖ ≤ ‖v‖*‖w‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(ρ.operator _).norm_map]
    exact mul_le_mul (bcr_angular_average_norm m ρ Ψ v)
      (bcr_angular_average_norm m ρ Φ w) (norm_nonneg _) (norm_nonneg _)
  have ha := (hI A hΦ hΨ hT ρ v w).2
  change (∫ g in bisectorAmbientBall A Φ Ψ T, ⟪ρ.operator g v, w⟫_ℂ ∂μ) =
      (C : ℂ) * ∫ r in Ioo 2 T, f (Real.arcosh (r/2)) * (Real.sqrt (r^2-4) : ℂ) at ha
  have hr := bcr_radial_coefficient_error hs hs' hq hqs f z hf hb hz hT.le
  rw [ha, mul_assoc, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC.le]
  exact (mul_le_mul_of_nonneg_left hr hC.le).trans_eq (by ring)

end Kontorovich.ApollonianLocalGlobal
