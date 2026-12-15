module

public import Kontorovich.ApollonianLocalGlobal.MixingDefinitions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! Compact averaging in the spherical spectral support argument. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

local instance rayleighRealNormedSpace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] : NormedSpace ℝ V :=
  NormedSpace.restrictScalars ℝ ℂ V

section

variable {H V : Type*} [Group H] [TopologicalSpace H] [CompactSpace H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [Group H] in
private theorem rayleigh_integrable_compact {E : Type*} [NormedAddCommGroup E]
    (μ : Measure H) [IsFiniteMeasure μ] {f : H → E} (hf : Continuous f) : Integrable f μ := by
  simpa only [integrableOn_univ] using hf.continuousOn.integrableOn_compact (μ := μ) isCompact_univ

def bkRayleighAverage (ρ : BKUnitaryAction V) (ι : H →* BKSpinGroup)
    (μ : Measure H) (v : V) : V := ∫ a, ρ.operator (ι a) v ∂μ

theorem bk_rayleigh_average_fixed [MeasurableMul H] (ρ : BKUnitaryAction V)
    (ι : H →* BKSpinGroup) (hι : Continuous ι) (μ : Measure H)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (v : V) (k : H) :
    ρ.operator (ι k) (bkRayleighAverage ρ ι μ v) = bkRayleighAverage ρ ι μ v := by
  have hi := rayleigh_integrable_compact μ ((ρ.strong_continuous v).comp hι)
  let T := (ρ.operator (ι k)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  change T (∫ a, ρ.operator (ι a) v ∂μ) = ∫ a, ρ.operator (ι a) v ∂μ
  erw [← T.integral_comp_comm hi]
  change (∫ a, ρ.operator (ι k) (ρ.operator (ι a) v) ∂μ) = ∫ a, ρ.operator (ι a) v ∂μ
  simpa only [map_mul, ρ.map_mul] using integral_mul_left_eq_self (μ := μ) (fun a => ρ.operator (ι a) v) k

theorem bk_rayleigh_fell_compact_fixed [MeasurableMul H] (ρ : BKUnitaryAction V)
    (ι : H →* BKSpinGroup) (hι : Continuous ι) (μ : Measure H)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (s : ℝ)
    (hbi : ∀ a b : H, ∀ g, bkSphericalCoefficient s ((ι b)⁻¹*g*ι a) = bkSphericalCoefficient s g)
    (hweak : bkWeaklyContainsSpherical ρ s) (K : Set BKSpinGroup) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (u : Fin m → V),
      (∀ j a, ρ.operator (ι a) (u j) = u j) ∧
      ∀ g ∈ K, ‖bkSphericalCoefficient s g - ∑ j, ⟪ρ.operator g (u j), u j⟫_ℂ‖ < ε := by
  let S := (fun p : H × BKSpinGroup × H => (ι p.1)⁻¹ * p.2.1 * ι p.2.2) ''
    (Set.univ ×ˢ (K ×ˢ Set.univ))
  have hS : IsCompact S := (isCompact_univ.prod (hK.prod isCompact_univ)).image <|
    (((hι.comp continuous_fst).inv).mul (continuous_fst.comp continuous_snd)).mul
      (hι.comp (continuous_snd.comp continuous_snd))
  obtain ⟨m, v, hv⟩ := hweak S hS (ε/2) (by linarith)
  let u (j : Fin m) := bkRayleighAverage ρ ι μ (v j)
  refine ⟨m, u, fun j a => bk_rayleigh_average_fixed ρ ι hι μ (v j) a, ?_⟩
  intro g hg
  let B (a : H) := ∑ j, ⟪ρ.operator g (ρ.operator (ι a) (v j)), u j⟫_ℂ
  let C (a b : H) := ∑ j, ⟪ρ.operator g (ρ.operator (ι a) (v j)), ρ.operator (ι b) (v j)⟫_ℂ
  have hi (j : Fin m) := rayleigh_integrable_compact μ ((ρ.strong_continuous (v j)).comp hι)
  have hB (a : H) : B a = ∫ b, C a b ∂μ := by
    rw [show (fun b => C a b) = (fun b => ∑ j,
      ⟪ρ.operator g (ρ.operator (ι a) (v j)), ρ.operator (ι b) (v j)⟫_ℂ) from rfl]
    rw [integral_finsetSum Finset.univ (fun j _ => (hi j).const_inner _)]
    exact Finset.sum_congr rfl fun j _ => (integral_inner (hi j) _).symm
  let T := (ρ.operator g).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hT (j : Fin m) : (∫ a, ρ.operator g (ρ.operator (ι a) (v j)) ∂μ) = ρ.operator g (u j) :=
    T.integral_comp_comm (hi j)
  have hi' (j : Fin m) : Integrable (fun a => ρ.operator g (ρ.operator (ι a) (v j))) μ :=
    T.integrable_comp (hi j)
  have hinnerI (j : Fin m) :
      Integrable (fun a => ⟪ρ.operator g (ρ.operator (ι a) (v j)), u j⟫_ℂ) μ :=
    (hi' j).inner_const (u j)
  have hint (j : Fin m) : (∫ a, ⟪ρ.operator g (ρ.operator (ι a) (v j)), u j⟫_ℂ ∂μ) =
      ⟪ρ.operator g (u j), u j⟫_ℂ := by
    calc
      _ = ∫ a, conj ⟪u j, ρ.operator g (ρ.operator (ι a) (v j))⟫_ℂ ∂μ := by
        simp only [inner_conj_symm]
      _ = _ := by rw [integral_conj, integral_inner (hi' j), hT j, inner_conj_symm]
  have hSumB : (∫ a, B a ∂μ) = ∑ j, ⟪ρ.operator g (u j), u j⟫_ℂ := by
    simp only [B, integral_finsetSum Finset.univ (fun j _ => hinnerI j), hint]
  have hiB : Integrable B μ := integrable_finsetSum Finset.univ fun j _ => hinnerI j
  have hiC (a) : Integrable (C a) μ := integrable_finsetSum Finset.univ fun j _ => (hi j).const_inner _
  let p := bkSphericalCoefficient s g
  have hC (a b : H) : ‖p - C a b‖ ≤ ε/2 := by
    have hs : (ι b)⁻¹*g*ι a ∈ S := ⟨(b,g,a), ⟨Set.mem_univ _, hg, Set.mem_univ _⟩, rfl⟩
    have hc (j : Fin m) : ⟪ρ.operator g (ρ.operator (ι a) (v j)), ρ.operator (ι b) (v j)⟫_ℂ =
        ⟪ρ.operator ((ι b)⁻¹*g*ι a) (v j), v j⟫_ℂ := by
      have hcancel : ρ.operator (ι b)⁻¹ (ρ.operator (ι b) (v j)) = v j := by
        rw [← ρ.map_mul, inv_mul_cancel, ρ.map_one]
      calc
        _ = ⟪ρ.operator (ι b)⁻¹ (ρ.operator g (ρ.operator (ι a) (v j))),
            ρ.operator (ι b)⁻¹ (ρ.operator (ι b) (v j))⟫_ℂ :=
          ((ρ.operator (ι b)⁻¹).inner_map_map _ _).symm
        _ = _ := by simp only [ρ.map_mul, hcancel]
    simpa only [C, p, hc, hbi] using (hv ((ι b)⁻¹*g*ι a) hs).le
  have hb (a : H) : ‖p - B a‖ ≤ ε/2 := by
    rw [hB a]
    have hp : (∫ _ : H, p ∂μ) = p := by simp
    rw [← hp, ← integral_sub (integrable_const _) (hiC a)]
    simpa [integral_const, Measure.real_def] using
      norm_integral_le_of_norm_le (μ := μ) (integrable_const _) (Filter.Eventually.of_forall (hC a))
  have hn : ‖p - ∫ a, B a ∂μ‖ ≤ ε/2 := by
    have hp : (∫ _ : H, p ∂μ) = p := by simp
    rw [← hp, ← integral_sub (integrable_const _) hiB]
    simpa [integral_const, Measure.real_def] using
      norm_integral_le_of_norm_le (μ := μ) (integrable_const _) (Filter.Eventually.of_forall hb)
  rw [hSumB] at hn
  exact hn.trans_lt (by linarith)

end

end Kontorovich.ApollonianLocalGlobal
