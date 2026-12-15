module

public import Kontorovich.ApollonianLocalGlobal.BisectorAngular
import Kontorovich.ApollonianLocalGlobal.BisectorEndpoint
import Kontorovich.ApollonianLocalGlobal.BisectorModelDensity
import Kontorovich.ApollonianLocalGlobal.BisectorOrbitDense
import Kontorovich.ApollonianLocalGlobal.SpinHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! BK (4.10), signed level one and full twist. Apply the spherical model
to the projection of the two bumps in Lemma 5.1. The error on the ground
summand comes from the quantitative kernel limit and the two boundary
strips. The faster decay on its orthogonal complement uses (4.8). -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

theorem bcr_complete_caps (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] (A : BisectorCartan)
    {δ D κ : ℝ} (hδ : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A)
    (hs : 1 < δ) (hs' : δ < 2)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hν : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν) (hκ : 0 < κ) :
    Nonempty (CapRate A δ D κ ν) := by
  apply bcr_cap_rate_of_angular_ground μ A hδ hs hs' ν hν
  intro m hm hm' e d hd he hcoeff N hN
  obtain ⟨B,hB,hmodel⟩ := bcr_smooth_model hs hs'
  obtain ⟨q,C,hq,hq',hC,hpair⟩ := bcr_angular_real (μ := μ) hs hs' m
  obtain ⟨ε₀,L,hε₀,hL,hcap⟩ := bcr_endpoint_cap_approx (μ := μ) (s := δ) (D₀ := D) (κ := κ) hd ν
  let M := max (L*(2*d+L)/(δ-1)) (C*(B*N)*(B*N))
  refine ⟨q,min κ 1,M,min ε₀ 1,hq,hq',lt_min hκ one_pos,
    le_trans (by positivity) (le_max_right _ _),lt_min hε₀ one_pos,?_⟩
  intro ε hε heps K hK _ v hsm hsize htest hcyc x y r u _ _ _ _ hx hy h hh
  obtain ⟨F,hF,hF'⟩ := hmodel (spinRegular 1 μ) e he hcoeff v hcyc hsm
  have ha := bcr_model_test_all (spinRegular 1 μ) hs hs' (bcr_orbit_dense hs hs') hcoeff hF K ν d htest
  obtain ⟨hr,him⟩ := bcr_model_test_real hs hs' K ν d ha
  have hc := hcap ε hε (le_min_iff.mp heps).1 K hK (fun z => (bcrRiesz δ F z).re)
    (Complex.continuous_re.comp (bcrRiesz_continuous hs hs' F.continuous))
    (fun f hf => hr ⟨f,hf⟩)
  let X := ∫ z in bisectorCap x (r+1200*h), (bcrRiesz δ F z).re ∂bkSphereArea
  let Y := ∫ z in bisectorCap y (u+1200*h), (bcrRiesz δ F z).re ∂bkSphereArea
  have hprob (S : Set BisectorSphere) : (ν S).toReal ≤ 1 := by
    have hle : ν S ≤ 1 := (measure_mono (subset_univ _)).trans (by simp)
    simpa using ENNReal.toReal_mono (by simp : (1:ENNReal) ≠ ⊤) hle
  refine ⟨(X:ℂ) * conj (Y:ℂ) / ((δ-1:ℝ):ℂ),?_,fun t ht => ?_⟩
  · have hσ : 0 ≤ ε ^ min κ 1 := Real.rpow_nonneg hε.le _
    exact (bcr_mass_product hs hd hL ENNReal.toReal_nonneg (hprob _) ENNReal.toReal_nonneg
      (hprob _) hσ (Real.rpow_le_one hε.le (le_min_iff.mp heps).2 (le_min hκ.le zero_le_one))
      (hc x r hx h hh) (hc y u hy h hh)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ)
  · refine (hpair e v F hcoeff hF him x y _ _ t ht).trans ?_
    have hf : ‖F‖ ≤ B*N*ε^(-(5:ℝ)) :=
      hF'.trans ((mul_le_mul_of_nonneg_left hsize hB.le).trans_eq (mul_assoc _ _ _).symm)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    calc
      _ ≤ C*(B*N*ε^(-(5:ℝ)))*(B*N*ε^(-(5:ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hf hC.le) hf (norm_nonneg _) (by positivity)
      _ = C*(B*N)*(B*N)*ε^(-(10:ℝ)) := by
        rw [show -(10:ℝ) = -5 + -5 by norm_num,Real.rpow_add hε]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- BK Theorem 4.5 in the signed level-one, full-twist case used in
Lemma 5.4. The proof uses the smoothing in Lemma 5.1 and the spherical
model of (4.7). The input (4.8) is used only on the ground complement.
Both central lifts are counted. -/
theorem inverse_endpoint_bisector_count (A : BisectorCartan)
    (δ D κ : ℝ) (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hδ : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hδ₁ : 1 < δ) (hδ₂ : δ < 2)
    (hν : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν) (hκ : 0 < κ) :
    ∃ c θ B T₀ : ℝ, 0 < c ∧ 0 < θ ∧ θ < δ ∧ 0 ≤ B ∧ 2 ≤ T₀ ∧
    ∀ (x y : BisectorSphere) (r u : ℝ),
      0 ≤ r → r ≤ 2 → 0 ≤ u → u ≤ 2 →
      bisectorCapBoundaryBound ν D κ x r → bisectorCapBoundaryBound ν D κ y u →
      ∀ T : ℝ, T₀ ≤ T →
      |((bisectorBall (bkAppendixH3Subgroup 1) A (bisectorCap x r) (bisectorCap y u) bisectorFullArc T).ncard : ℝ) -
        c * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal * bisectorFullArc.length * T^δ| ≤ B * T^θ := by
  obtain ⟨μ,hμ⟩ := spin_haar_exists
  obtain ⟨R⟩ := bcr_complete_caps μ A (D := D) hδ hδ₁ hδ₂ ν hν hκ
  exact ⟨R.c,R.θ,R.B,R.T₀,R.hc,R.hθ,R.lt,R.hB,R.hT,R.count⟩

/-- Subtract the counts at the two Frobenius-squared cutoffs while retaining
the error at each endpoint. The only analytic input is the cap specialization. -/
theorem vinogradov_bisector_shells (A : BisectorCartan)
    (δ D κ : ℝ) (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hfinite : ∀ T : ℝ, {g : BisectorSL2 | g ∈ (bkAppendixH3Subgroup 1) ∧ bisectorFrobeniusSq g < T}.Finite)
    (hδ : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hδ₁ : 1 < δ) (hδ₂ : δ < 2)
    (hν : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν) (hκ : 0 < κ) :
    ∃ c θ B T₀ : ℝ, 0 < c ∧ 0 < θ ∧ θ < δ ∧ 0 ≤ B ∧ 2 ≤ T₀ ∧
    ∀ (x y : BisectorSphere) (r u : ℝ),
      0 ≤ r → r ≤ 2 → 0 ≤ u → u ≤ 2 →
      bisectorCapBoundaryBound ν D κ x r → bisectorCapBoundaryBound ν D κ y u →
      ∀ R T : ℝ, T₀ ≤ R → R ≤ T →
      |((bisectorShell (bkAppendixH3Subgroup 1) A (bisectorCap x r) (bisectorCap y u) bisectorFullArc R T).ncard : ℝ) -
        c * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal * bisectorFullArc.length *
          (T^δ - R^δ)| ≤ B * (T^θ + R^θ) := by
  obtain ⟨c, θ, B, T₀, hc, hθ, hθδ, hB, hT₀, hcount⟩ :=
    inverse_endpoint_bisector_count A δ D κ ν hδ hδ₁ hδ₂ hν hκ
  let b : CapRate A δ D κ ν := ⟨c, θ, B, T₀, hc, hθ, hθδ, hB, hT₀, hcount⟩
  exact ⟨c, θ, B, T₀, hc, hθ, hθδ, hB, hT₀, b.shells hfinite⟩

end Kontorovich.ApollonianLocalGlobal
