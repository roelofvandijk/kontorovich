module

public import Kontorovich.ApollonianLocalGlobal.BisectorRadialErrorRate
public import Kontorovich.ApollonianLocalGlobal.BisectorSharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The precise angular estimate needed for the signed cap count. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set
open scoped InnerProductSpace Topology

/-- Supply the two displaced angular estimates for the smooth ground projection.
Their radial integrals give the ground hypothesis of the sharp counting argument. -/
theorem bcr_cap_rate_of_angular_ground (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (A : BisectorCartan) {δ D κ : ℝ} (hδ : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A)
    (hδ₁ : 1 < δ) (hδ₂ : δ < 2)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hν : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    (hangular : ∀ (m : Measure bkRayleighCompactSubgroup), IsProbabilityMeasure m → m.IsHaarMeasure →
      ∀ (e : SpinLp 1 μ) (d : ℝ), 0 < d → ‖e‖ = 1 →
      (∀ g, ⟪(spinRegular 1 μ).operator g e, e⟫_ℂ = bkSphericalCoefficient δ g) →
      ∀ N : ℝ, 0 < N →
      ∃ q σ M ε₀ : ℝ, 0 < 2*q ∧ 2*q < δ-1 ∧ 0 < σ ∧ 0 ≤ M ∧ 0 < ε₀ ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ K : SpinKernel μ,
        K.B = spinSmallBall ε →
        (∀ g, K.F (bkSpinEntries g) = bkSmallBump μ ε g) →
        ∀ v : SpinLp 1 μ, bkSmoothVector (spinRegular 1 μ) v →
        bkSobolevTwo (spinRegular 1 μ) v ≤ N*ε^(-(5:ℝ)) →
        (∀ g, ⟪(spinRegular 1 μ).operator g e, v⟫_ℂ =
          ∫ y, K.ψ y * ((d * ∫ ξ : BisectorSphere, psKernel δ (spinFoot y) ξ.val *
            psKernel δ (spinFoot g) (bkBoundaryAction y⁻¹ ξ).val ∂ν : ℝ) : ℂ) ∂μ) →
        v ∈ (⨆ g : BKSpinGroup, ℂ ∙ (spinRegular 1 μ).operator g e).topologicalClosure →
        ∀ (x y : BisectorSphere) (r u : ℝ),
        0 ≤ r → r ≤ 2 → 0 ≤ u → u ≤ 2 →
        bisectorCapBoundaryBound ν D κ x r → bisectorCapBoundaryBound ν D κ y u →
        ∀ h : ℝ, |h| = ε →
        ∃ z : ℂ,
          ‖z - ((d^2/(δ-1) * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal : ℝ) : ℂ)‖ ≤
            M*ε^σ ∧
          ∀ t : ℝ, 1 ≤ t →
            ‖(Real.exp ((2-δ)*t) : ℂ) *
              ⟪(spinRegular 1 μ).operator (bkCartanRay t)
                (bcrAngularAverage m (spinRegular 1 μ) (bisectorCap (sphereNeg y) (u+1200*h)) v),
                bcrAngularAverage m (spinRegular 1 μ) (bisectorCap x (r+1200*h)) v⟫_ℂ - z‖ ≤
              M*ε^(-(10:ℝ))*Real.exp (-2*q*t)) :
    Nonempty (CapRate A δ D κ ν) := by
  obtain ⟨m,C,hm,hm',hC,hRad⟩ := bcr_angular_radial_error μ
  apply bcr_cap_rate_of_smooth_ground μ A hδ hδ₁ hδ₂ ν hν
  intro e d hd he hsp N hN b hb
  obtain ⟨q,σ,M,ε₀,hq,hqs,hσ,hM,hε₀,hAng⟩ := hangular m hm hm' e d hd he hsp N hN
  let a := min b (q/10)
  have ha : 0 < a := lt_min hb (by linarith)
  have hab : a ≤ b := min_le_left _ _
  have haq : 10*a ≤ q := by
    have hh := min_le_right b (q/10)
    linarith
  let β := max (δ-2*q+10*a) (max (δ-a*σ) (δ-a))
  have hβ : β < δ := max_lt (by linarith)
    (max_lt (sub_lt_self _ (mul_pos ha hσ)) (sub_lt_self _ ha))
  let P := d^2/(δ-1)
  have hδ₀ : 0 < δ := by linarith
  have hP : 0 < P := div_pos (pow_pos hd _) (by linarith)
  let H := 4*C*(2*Real.exp 1+6)*(N*N+2*M+P)+(C/δ)*(4*M+240*P)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hhε : 0 < min ε₀ (1/160) := lt_min hε₀ (by norm_num)
  obtain ⟨T₁,hT₁⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_neg_atTop ha).eventually (gt_mem_nhds hhε))
  refine ⟨a,β,H,max 5 T₁,ha,hab,hβ,hH,(C/δ)*P,by positivity,?_⟩
  intro T hT K hK hF v hvS hvN hvpair hvcyc x y r u hr hr' hu hu' hx hy h hh
  have h5 : 5 ≤ T := (le_max_left _ _).trans hT
  have ht : 0 < T := by linarith
  let ε := T^(-a)
  have hε : 0 < ε := Real.rpow_pos_of_pos ht _
  have hε' : ε ≤ min ε₀ (1/160) := (hT₁ T ((le_max_right _ _).trans hT)).le
  have hε₀' : ε ≤ ε₀ := hε'.trans (min_le_left _ _)
  have hε₁₆₀ : ε ≤ 1/160 := hε'.trans (min_le_right _ _)
  obtain ⟨hU,_⟩ := bcr_displaced_radius h5 hε₁₆₀ hh
  obtain ⟨z,hz,hRay⟩ := hAng ε hε hε₀' K hK hF v hvS hvN hvpair hvcyc
    x y r u hr hr' hu hu' hx hy h hh
  let X := (ν (bisectorCap x r)).toReal
  let Y := (ν (bisectorCap y u)).toReal
  have hprob (S : Set BisectorSphere) : (ν S).toReal ≤ 1 := by
    have hle : ν S ≤ 1 := (measure_mono (subset_univ _)).trans (by simp)
    simpa using ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hle
  have hXY : X*Y ≤ 1 := mul_le_one₀ (hprob _) (ENNReal.toReal_nonneg) (hprob _)
  have hm₀ : 0 ≤ P*X*Y := mul_nonneg (mul_nonneg hP.le ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hm₁ : P*X*Y ≤ P := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right hP.le hXY
  let I := ∫ g in bisectorAmbientBall A (bisectorCap x (r+1200*h))
    (bisectorCap (sphereNeg y) (u+1200*h)) ((1+80*h)*T),
    ⟪(spinRegular 1 μ).operator g v, v⟫_ℂ ∂μ
  have hI := hRad A Metric.isOpen_ball Metric.isOpen_ball hδ₁ hδ₂ hq hqs hU
    (spinRegular 1 μ) v v z hRay
  have hv : ‖v‖ ≤ N*ε^(-(5:ℝ)) := by
    refine le_trans ?_ hvN
    unfold bkSobolevTwo
    have h₁ : 0 ≤ ∑ i, ‖bkKDerivative (spinRegular 1 μ) i v‖ := by positivity
    have h₂ : 0 ≤ ∑ i, ∑ j, ‖bkKDerivative (spinRegular 1 μ) i
        (bkKDerivative (spinRegular 1 μ) j v)‖ := by positivity
    linarith
  have hv₂ : ‖v‖*‖v‖ ≤ (N*ε^(-(5:ℝ)))^2 := by
    rw [pow_two]
    exact mul_le_mul hv hv (norm_nonneg _) (by positivity)
  have hI' : ‖I-(C:ℂ)*z*((((1+80*h)*T)^δ/δ : ℝ) : ℂ)‖ ≤
      C*(2*Real.exp 1+6)*((N*ε^(-(5:ℝ)))^2+M*ε^(-(10:ℝ))+‖z‖) *
        ((1+80*h)*T)^(δ-2*q) := by
    refine hI.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_)
    · exact add_le_add (add_le_add hv₂ (le_refl _)) (le_refl _)
    · exact Real.rpow_nonneg (by linarith) _
  have hfinal := bcr_displaced_ground_error I z hδ₁ hδ₂ hq hqs hσ ha h5
    hε₁₆₀ hh hC hM hN.le hm₀ hm₁ hz hI'
  change |I.re - (C/δ)*P*X*Y*T^δ| ≤ H*T^β
  rw [show (C/δ)*P*X*Y*T^δ = (C/δ)*(P*X*Y)*T^δ by ring]
  exact hfinal

end Kontorovich.ApollonianLocalGlobal
