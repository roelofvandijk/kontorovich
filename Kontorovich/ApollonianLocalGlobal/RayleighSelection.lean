module

public import Kontorovich.ApollonianLocalGlobal.CoverGapDefinitions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ContDiff
open MeasureTheory

private theorem rayleigh_h3_open : IsOpen bkH3 :=
  isOpen_lt continuous_const continuous_snd

theorem bk_rayleigh_scale (D : Set BKH3Coordinates) (hD : MeasurableSet D)
    (hDH : D ⊆ bkH3) (f φ : BKH3Coordinates → ℝ) (c : ℝ)
    (hf : ContDiffOn ℝ ∞ f bkH3)
    (hN : IntegrableOn (fun z => f z * f z / z.2^3) D)
    (hE : IntegrableOn (bkH3EnergyDensity f) D) :
    IntegrableOn (fun z => (c * f z) * (c * f z) / z.2^3) D ∧
    IntegrableOn (bkH3EnergyDensity (fun z => c * f z)) D ∧
    bkH3ScalarProduct D (fun z => c * f z) φ = c * bkH3ScalarProduct D f φ ∧
    bkH3ScalarProduct D (fun z => c * f z) (fun z => c * f z) =
      c^2 * bkH3ScalarProduct D f f ∧
    (∫ z in D, bkH3EnergyDensity (fun z => c * f z) z) =
      c^2 * ∫ z in D, bkH3EnergyDensity f z := by
  have hn (z : BKH3Coordinates) :
      (c * f z) * (c * f z) / z.2^3 = c^2 * (f z * f z / z.2^3) := by ring
  have ho (z : BKH3Coordinates) :
      (c * f z) * φ z / z.2^3 = c * (f z * φ z / z.2^3) := by ring
  have he : bkH3EnergyDensity (fun z => c * f z) =ᵐ[volume.restrict D]
      fun z => c^2 * bkH3EnergyDensity f z := by
    filter_upwards [ae_restrict_mem hD] with z hz
    have hd : DifferentiableAt ℝ f z :=
      (hf.differentiableOn (by simp) z (hDH hz)).differentiableAt
        (rayleigh_h3_open.mem_nhds (hDH hz))
    have hj (j : Fin 3) : bkH3Partial j (fun z => c * f z) z = c * bkH3Partial j f z := by
      unfold bkH3Partial
      change fderiv ℝ (fun z => c • f z) z (bkH3Basis j) = _
      rw [fderiv_fun_const_smul hd]
      rfl
    simp only [bkH3EnergyDensity, hj, mul_pow, ← Finset.mul_sum]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [IntegrableOn, hn, smul_eq_mul] using hN.fun_smul (c^2)
  · exact (hE.fun_smul (c^2)).congr he.symm
  · simp only [bkH3ScalarProduct, ho, integral_const_mul]
  · simp only [bkH3ScalarProduct, hn, integral_const_mul]
  · exact (integral_congr_ae he).trans (integral_const_mul _ _)

/-- A strict aggregate Rayleigh bound selects a positive-mass component.
Zero-mass tests require only nonnegativity of their energy. -/
theorem bk_rayleigh_of_real_family {ι : Type*} [Fintype ι]
    (q : ℕ) (D : Set BKH3Coordinates) (hD : MeasurableSet D) (hDH : D ⊆ bkH3)
    (φ : BKH3Coordinates → ℝ) (Q : ℝ) (f : ι → BKH3Coordinates → ℝ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) bkH3)
    (hinv : ∀ i, bkH3Invariant (bkAppendixH3Subgroup q) (f i))
    (hN : ∀ i, IntegrableOn (fun z => f i z * f i z / z.2^3) D)
    (hE : ∀ i, IntegrableOn (bkH3EnergyDensity (f i)) D)
    (ho : ∀ i, bkH3ScalarProduct D (f i) φ = 0)
    (hQ : (∑ i, ∫ z in D, bkH3EnergyDensity (f i) z) <
      Q * ∑ i, bkH3ScalarProduct D (f i) (f i)) :
    ∃ F : BKH3Coordinates → ℝ,
      ContDiffOn ℝ ∞ F bkH3 ∧ bkH3Invariant (bkAppendixH3Subgroup q) F ∧
      IntegrableOn (fun z => F z * F z / z.2^3) D ∧
      IntegrableOn (bkH3EnergyDensity F) D ∧
      bkH3ScalarProduct D F φ = 0 ∧ bkH3ScalarProduct D F F = 1 ∧
      (∫ z in D, bkH3EnergyDensity F z) ≤ Q := by
  let N (i : ι) := bkH3ScalarProduct D (f i) (f i)
  let E (i : ι) := ∫ z in D, bkH3EnergyDensity (f i) z
  have hn (i : ι) : 0 ≤ N i := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hD] with z hz
    change 0 ≤ f i z * f i z / z.2^3
    exact div_nonneg (mul_self_nonneg _) (pow_nonneg (show 0 ≤ z.2 from (hDH hz).le) _)
  have he (i : ι) : 0 ≤ E i := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hD] with z hz
    exact div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (show 0 ≤ z.2 from (hDH hz).le)
  have hchoose : ∃ i, 0 < N i ∧ E i < Q * N i := by
    by_contra! h
    have hi (i : ι) : Q * N i ≤ E i := by
      by_cases hp : 0 < N i
      · exact h i hp
      · have hz : N i = 0 := le_antisymm (le_of_not_gt hp) (hn i)
        simpa only [hz, mul_zero] using he i
    have hh : Q * (∑ i, N i) ≤ ∑ i, E i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hi i
    exact (not_lt_of_ge hh) hQ
  obtain ⟨i, hi, hEi⟩ := hchoose
  let c := (Real.sqrt (N i))⁻¹
  have hc : c^2 * N i = 1 := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt hi.le, inv_mul_cancel₀ hi.ne']
  obtain ⟨hN', hE', ho', hn', he'⟩ :=
    bk_rayleigh_scale D hD hDH (f i) φ c (hf i) (hN i) (hE i)
  refine ⟨fun z => c * f i z, (hf i).const_smul c, ?_, hN', hE', ?_, hn'.trans hc, ?_⟩
  · intro γ z hz
    exact congrArg (c * ·) (hinv i γ z hz)
  · rw [ho', ho i, mul_zero]
  · rw [he']
    calc
      c^2 * E i ≤ c^2 * (Q * N i) := mul_le_mul_of_nonneg_left hEi.le (sq_nonneg c)
      _ = Q * (c^2 * N i) := by ring
      _ = Q := by rw [hc, mul_one]

/-- The two real-valued projections of a complex scalar test. -/
def bkRayleighComponent (b : Bool) : ℂ →L[ℝ] ℝ :=
  if b then Complex.imCLM else Complex.reCLM

def bkH3ComplexEnergyDensity (f : BKH3Coordinates → ℂ) (z : BKH3Coordinates) : ℝ :=
  (∑ j, Complex.normSq (fderiv ℝ f z (bkH3Basis j))) / z.2

theorem bk_rayleigh_complex_mass_split (f : BKH3Coordinates → ℂ) (z : BKH3Coordinates) :
    (∑ b : Bool, (bkRayleighComponent b (f z)) * (bkRayleighComponent b (f z)) / z.2^3) =
      Complex.normSq (f z) / z.2^3 := by
  rw [← Finset.sum_div]
  simp [bkRayleighComponent, Complex.normSq_apply, add_comm]

theorem bk_rayleigh_complex_energy_split (f : BKH3Coordinates → ℂ) (z : BKH3Coordinates)
    (hf : DifferentiableAt ℝ f z) :
    (∑ b : Bool, bkH3EnergyDensity (bkRayleighComponent b ∘ f) z) =
      bkH3ComplexEnergyDensity f z := by
  have h (b : Bool) (j : Fin 3) : bkH3Partial j (bkRayleighComponent b ∘ f) z =
      bkRayleighComponent b (fderiv ℝ f z (bkH3Basis j)) := by
    rw [bkH3Partial, fderiv_comp _ (bkRayleighComponent b).differentiableAt hf,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  simp only [bkH3EnergyDensity, bkH3ComplexEnergyDensity, h, ← Finset.sum_div]
  apply congrArg (fun x : ℝ => x / z.2)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [bkRayleighComponent, Complex.normSq_apply, pow_two, add_comm]

theorem bk_rayleigh_complex_pairing_split (D : Set BKH3Coordinates)
    (f : BKH3Coordinates → ℂ) (φ : BKH3Coordinates → ℝ)
    (hI : IntegrableOn (fun z => f z * (φ z : ℂ) / (↑(z.2^3) : ℂ)) D)
    (ho : (∫ z in D, f z * (φ z : ℂ) / (↑(z.2^3) : ℂ)) = 0) :
    ∀ b : Bool, bkH3ScalarProduct D (bkRayleighComponent b ∘ f) φ = 0 := by
  intro b
  have h := (bkRayleighComponent b).integral_comp_comm (μ := volume.restrict D) hI
  rw [ho, map_zero] at h
  have hpoint (z : BKH3Coordinates) :
      bkRayleighComponent b (f z * (φ z : ℂ) / (↑(z.2^3) : ℂ)) =
        bkRayleighComponent b (f z) * φ z / z.2^3 := by
    cases b
    · change (f z * (φ z : ℂ) / (↑(z.2^3) : ℂ)).re = _
      rw [Complex.div_ofReal_re]
      simp [bkRayleighComponent, Complex.mul_re]
    · change (f z * (φ z : ℂ) / (↑(z.2^3) : ℂ)).im = _
      rw [Complex.div_ofReal_im]
      simp [bkRayleighComponent, Complex.mul_im]
  simpa only [hpoint, bkH3ScalarProduct, Function.comp_apply] using h

/-- Splitting a smooth complex test preserves its total mass and energy. -/
theorem bk_rayleigh_complex_integrals_split (D : Set BKH3Coordinates)
    (hD : MeasurableSet D) (hDH : D ⊆ bkH3) (f : BKH3Coordinates → ℂ)
    (hf : ContDiffOn ℝ ∞ f bkH3)
    (hN : IntegrableOn (fun z => Complex.normSq (f z) / z.2^3) D)
    (hE : IntegrableOn (bkH3ComplexEnergyDensity f) D) :
    let F (b : Bool) := bkRayleighComponent b ∘ f
    (∀ b, IntegrableOn (fun z => F b z * F b z / z.2^3) D) ∧
    (∀ b, IntegrableOn (bkH3EnergyDensity (F b)) D) ∧
    (∑ b, bkH3ScalarProduct D (F b) (F b)) = (∫ z in D, Complex.normSq (f z) / z.2^3) ∧
    (∑ b, ∫ z in D, bkH3EnergyDensity (F b) z) = ∫ z in D, bkH3ComplexEnergyDensity f z := by
  intro F
  let N (b : Bool) (z : BKH3Coordinates) := F b z * F b z / z.2^3
  let E (b : Bool) := bkH3EnergyDensity (F b)
  have hF (b) : ContDiffOn ℝ ∞ (F b) bkH3 :=
    (bkRayleighComponent b).contDiff.comp_contDiffOn hf
  have hNd (b) (z : BKH3Coordinates) (hz : z ∈ D) : 0 ≤ N b z :=
    div_nonneg (mul_self_nonneg _) (pow_nonneg (show 0 ≤ z.2 from (hDH hz).le) _)
  have hEd (b) (z : BKH3Coordinates) (hz : z ∈ D) : 0 ≤ E b z :=
    div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (show 0 ≤ z.2 from (hDH hz).le)
  have hNeq (z : BKH3Coordinates) : (∑ b, N b z) = Complex.normSq (f z) / z.2^3 :=
    bk_rayleigh_complex_mass_split f z
  have hEeq (z : BKH3Coordinates) (hz : z ∈ D) :
      (∑ b, E b z) = bkH3ComplexEnergyDensity f z :=
    bk_rayleigh_complex_energy_split f z <|
      (hf.differentiableOn (by simp) z (hDH hz)).differentiableAt
        (rayleigh_h3_open.mem_nhds (hDH hz))
  have hNi (b) : IntegrableOn (N b) D := by
    have hc : ContinuousOn (N b) D :=
      (((hF b).continuousOn.mul (hF b).continuousOn).div (continuous_snd.continuousOn.pow 3)
        (fun z hz => pow_ne_zero _ (show 0 < z.2 from hz).ne')).mono hDH
    apply hN.mono' (hc.aestronglyMeasurable hD)
    filter_upwards [ae_restrict_mem hD] with z hz
    rw [Real.norm_of_nonneg (hNd b z hz), ← hNeq z]
    exact Finset.single_le_sum (fun j _ => hNd j z hz) (Finset.mem_univ b)
  have hEi (b) : IntegrableOn (E b) D := by
    have hp (j : Fin 3) : ContinuousOn (bkH3Partial j (F b)) bkH3 :=
      ((hF b).continuousOn_fderiv_of_isOpen rayleigh_h3_open (by simp)).clm_apply
        continuousOn_const
    have hc : ContinuousOn (E b) D := by
      apply ContinuousOn.mono _ hDH
      change ContinuousOn (fun z => (∑ j, bkH3Partial j (F b) z ^ 2) / z.2) bkH3
      simp_rw [Fin.sum_univ_three]
      exact ((((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)).div
        continuous_snd.continuousOn (fun z hz => (show 0 < z.2 from hz).ne')
    apply hE.mono' (hc.aestronglyMeasurable hD)
    filter_upwards [ae_restrict_mem hD] with z hz
    rw [Real.norm_of_nonneg (hEd b z hz), ← hEeq z hz]
    exact Finset.single_le_sum (fun j _ => hEd j z hz) (Finset.mem_univ b)
  refine ⟨hNi, hEi, ?_, ?_⟩
  · change (∑ b, ∫ z in D, N b z) = _
    rw [← integral_finsetSum Finset.univ (fun b _ => hNi b)]
    exact integral_congr_ae (Filter.Eventually.of_forall hNeq)
  · change (∑ b, ∫ z in D, E b z) = _
    rw [← integral_finsetSum Finset.univ (fun b _ => hEi b)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD] with z hz using hEeq z hz

/-- A finite family of smooth complex tests with a strict aggregate Rayleigh
bound yields one unit real test, with the original ground orthogonality. -/
theorem bk_rayleigh_of_complex_family {ι : Type*} [Fintype ι]
    (q : ℕ) (D : Set BKH3Coordinates)
    (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup q) D)
    (φ : BKH3Coordinates → ℝ) (Q : ℝ) (f : ι → BKH3Coordinates → ℂ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) bkH3)
    (hinv : ∀ i (γ : bkAppendixH3Subgroup q) z, z ∈ bkH3 → f i (bkH3Act γ z) = f i z)
    (hN : ∀ i, IntegrableOn (fun z => Complex.normSq (f i z) / z.2^3) D)
    (hE : ∀ i, IntegrableOn (bkH3ComplexEnergyDensity (f i)) D)
    (hI : ∀ i, IntegrableOn (fun z => f i z * (φ z : ℂ) / (↑(z.2^3) : ℂ)) D)
    (ho : ∀ i, (∫ z in D, f i z * (φ z : ℂ) / (↑(z.2^3) : ℂ)) = 0)
    (hQ : (∑ i, ∫ z in D, bkH3ComplexEnergyDensity (f i) z) <
      Q * ∑ i, ∫ z in D, Complex.normSq (f i z) / z.2^3) :
    ∃ F : BKH3Coordinates → ℝ,
      ContDiffOn ℝ ∞ F bkH3 ∧ bkH3Invariant (bkAppendixH3Subgroup q) F ∧
      IntegrableOn (fun z => F z * F z / z.2^3) D ∧
      IntegrableOn (bkH3EnergyDensity F) D ∧
      bkH3ScalarProduct D F φ = 0 ∧ bkH3ScalarProduct D F F = 1 ∧
      (∫ z in D, bkH3EnergyDensity F z) ≤ Q := by
  let F (i : ι × Bool) := bkRayleighComponent i.2 ∘ f i.1
  have H (i : ι) := bk_rayleigh_complex_integrals_split D hD.1 hD.2.1 (f i) (hf i) (hN i) (hE i)
  have hn (i : ι) : (∑ b, bkH3ScalarProduct D (F (i,b)) (F (i,b))) =
      ∫ z in D, Complex.normSq (f i z) / z.2^3 := (H i).2.2.1
  have he (i : ι) : (∑ b, ∫ z in D, bkH3EnergyDensity (F (i,b)) z) =
      ∫ z in D, bkH3ComplexEnergyDensity (f i) z := (H i).2.2.2
  refine bk_rayleigh_of_real_family q D hD.1 hD.2.1 φ Q F ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    exact (bkRayleighComponent i.2).contDiff.comp_contDiffOn (hf i.1)
  · intro i γ z hz
    exact congrArg (bkRayleighComponent i.2) (hinv i.1 γ z hz)
  · exact fun i => (H i.1).1 i.2
  · exact fun i => (H i.1).2.1 i.2
  · exact fun i => bk_rayleigh_complex_pairing_split D (f i.1) φ (hI i.1) (ho i.1) i.2
  · simpa only [Fintype.sum_prod_type, hn, he] using hQ

end Kontorovich.ApollonianLocalGlobal
