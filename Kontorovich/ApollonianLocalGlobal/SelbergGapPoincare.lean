module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Poincaré Series, Laplacian PDE, Cusp Hardy Inequality, and Modified Bessel Kernel

Develops the spectral/analytic building blocks of Selberg's `1965` Poincaré-series proof for
`Γ(N) ≤ SL(2, ℤ)`:

1. **Modified Bessel function `K_ν(x)` (`0 < x`)**: integral representation, positivity,
   exponential decay for `x ≥ 1`, and second-order modified Bessel ODE (`besselK_ode`).
2. **2D cusp Hardy inequality**: `(1 / 4) ∫∫ g² / y² ≤ ∫∫ ((∂_x g)² + (∂_y g)²)` on cusp strips
   `[0, N] × [Y₀, R]` for `C¹` functions vanishing at `y = Y₀`.
3. **Hyperbolic Laplacian & Poincaré series on `Γ(N) \ ℍ²`**: the seed PDE
   `(Δ - w (1 - w)) (y^w e^{2π i α z}) = 4 π α w * y^{w+1} e^{2π i α z}`, absolute convergence
   of `poincareSeries N m w` for `1 < Re(w)`, and `Γ(N)`-invariance.
-/

@[expose] public section

namespace Kontorovich.ApollonianLocalGlobal

open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped BigOperators MatrixGroups Real Topology

noncomputable section

/-! ### 1. Modified Bessel Function `K_ν(x)` -/

/-- Modified Bessel function of the second kind `K_ν(x) = ∫₀^∞ exp(-x cosh t) cosh(ν t) dt`
for `ν : ℝ` and `x > 0`. -/
def besselK (ν x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)

private lemma sq_div_four_le_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 / 4 ≤ Real.exp t := by
  have h1 : t / 2 + 1 ≤ Real.exp (t / 2) := Real.add_one_le_exp (t / 2)
  have h2 : (t / 2 + 1) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  have hexp : (Real.exp (t / 2)) ^ 2 = Real.exp t := by
    rw [pow_two, ← Real.exp_add, add_halves]
  have hsq : t ^ 2 / 4 ≤ (t / 2 + 1) ^ 2 := by nlinarith
  linarith

private lemma cosh_abs_le_exp (u : ℝ) : Real.cosh u ≤ Real.exp |u| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
  have h2 : Real.exp (-u) ≤ Real.exp |u| := Real.exp_le_exp.mpr (neg_le_abs u)
  linarith

private lemma besselK_kernel_bound {x : ℝ} (hx : 0 < x) (ν : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ n * Real.cosh (ν * t)‖ ≤
      Real.exp (((n : ℝ) + |ν| + 1) ^ 2 / (x / 2)) * Real.exp (-t) := by
  have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
  have hcosh_nu : 0 < Real.cosh (ν * t) := Real.cosh_pos (ν * t)
  rw [Real.norm_of_nonneg (by positivity)]
  have hcosh_lb : t ^ 2 / 8 ≤ Real.cosh t := by
    have h1 : Real.exp t / 2 ≤ Real.cosh t := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-t)]
    have h2 : t ^ 2 / 4 ≤ Real.exp t := sq_div_four_le_exp_of_nonneg ht
    linarith
  have hpow_ub : (Real.cosh t) ^ n ≤ Real.exp ((n : ℝ) * t) := by
    have hle : Real.cosh t ≤ Real.exp t := by
      simpa [abs_of_nonneg ht] using cosh_abs_le_exp t
    calc
      (Real.cosh t) ^ n ≤ (Real.exp t) ^ n := pow_le_pow_left₀ hcosh_pos.le hle n
      _ = Real.exp ((n : ℝ) * t) := by rw [← Real.exp_nat_mul]
  have hnu_ub : Real.cosh (ν * t) ≤ Real.exp (|ν| * t) := by
    have habs : |ν * t| = |ν| * t := by rw [abs_mul, abs_of_nonneg ht]
    simpa [habs] using cosh_abs_le_exp (ν * t)
  let B : ℝ := (n : ℝ) + |ν| + 1
  have hquad : -x * Real.cosh t + (n : ℝ) * t + |ν| * t ≤ B ^ 2 / (x / 2) - t := by
    have hcomp : B * t - (x / 8) * t ^ 2 ≤ B ^ 2 / (x / 2) := by
      have hsq : 0 ≤ (x / 8) * (t - 4 * B / x) ^ 2 := by positivity
      have hexp : B ^ 2 / (x / 2) - (B * t - (x / 8) * t ^ 2) =
          (x / 8) * (t - 4 * B / x) ^ 2 := by
        field_simp [hx.ne']
        ring
      linarith
    have hxcosh : (x / 8) * t ^ 2 ≤ x * Real.cosh t := by nlinarith
    dsimp [B] at hcomp ⊢
    linarith
  calc
    Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ n * Real.cosh (ν * t)
        ≤ Real.exp (-x * Real.cosh t) * Real.exp ((n : ℝ) * t) * Real.exp (|ν| * t) := by
          gcongr
    _ = Real.exp (-x * Real.cosh t + (n : ℝ) * t + |ν| * t) := by
          rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (B ^ 2 / (x / 2) - t) := Real.exp_le_exp.mpr hquad
    _ = Real.exp (B ^ 2 / (x / 2)) * Real.exp (-t) := by
          rw [sub_eq_add_neg, Real.exp_add]

private lemma integrableOn_besselK_pow {x : ℝ} (hx : 0 < x) (ν : ℝ) (n : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ n * Real.cosh (ν * t))
      (Ioi 0) := by
  have hint : IntegrableOn (fun t : ℝ =>
      Real.exp (((n : ℝ) + |ν| + 1) ^ 2 / (x / 2)) * Real.exp (-t)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi (0 : ℝ)).const_mul _
  refine hint.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact besselK_kernel_bound hx ν n (le_of_lt ht)

private lemma integrableOn_besselK_sinh {x : ℝ} (hx : 0 < x) (ν : ℝ) (n : ℕ) :
    IntegrableOn (fun t : ℝ =>
      Real.exp (-x * Real.cosh t) * Real.sinh t * (Real.cosh t) ^ n * Real.sinh (ν * t))
      (Ioi 0) := by
  have hmaj := integrableOn_besselK_pow hx ν (n + 1)
  have hint : IntegrableOn (fun t : ℝ =>
      Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ (n + 1) * Real.cosh (ν * t)) (Ioi 0) := hmaj
  refine hint.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hsinh1 : |Real.sinh t| ≤ Real.cosh t := by
    rw [Real.sinh_eq, Real.cosh_eq, abs_le]
    constructor <;> linarith [Real.exp_pos t, Real.exp_pos (-t)]
  have hsinh2 : |Real.sinh (ν * t)| ≤ Real.cosh (ν * t) := by
    rw [Real.sinh_eq, Real.cosh_eq, abs_le]
    constructor <;> linarith [Real.exp_pos (ν * t), Real.exp_pos (-(ν * t))]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (pow_nonneg (Real.cosh_pos t).le n)]
  calc
    Real.exp (-x * Real.cosh t) * |Real.sinh t| * (Real.cosh t) ^ n * |Real.sinh (ν * t)|
        ≤ Real.exp (-x * Real.cosh t) * Real.cosh t * (Real.cosh t) ^ n * Real.cosh (ν * t) := by
          gcongr
    _ = Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ (n + 1) * Real.cosh (ν * t) := by
          rw [pow_succ']; ring

/-- Positivity `K_ν(x) > 0` for every `ν : ℝ` and `x > 0`. -/
theorem besselK_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) : 0 < besselK ν x := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) (Ioi 0) := by
    simpa using integrableOn_besselK_pow hx ν 0
  have hint_sub : IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) (Ioc 0 1) :=
    hint.mono_set Ioc_subset_Ioi_self
  let c : ℝ := Real.exp (-x * Real.cosh 1)
  have hc_pos : 0 < c := Real.exp_pos _
  have hmono : ∫ _t in Ioc (0 : ℝ) 1, c ≤
      ∫ t in Ioc (0 : ℝ) 1, Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_sub
      measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 ≤ t := ht.1.le
    have hcosh_le : Real.cosh t ≤ Real.cosh 1 := by
      have hsub : Real.cosh t - Real.cosh 1 ≤ 0 := by
        rw [Real.cosh_eq, Real.cosh_eq]
        have he1 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.2
        have he2 : Real.exp (-1) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (neg_le_neg ht.2)
        have hsum : Real.exp t + Real.exp (-t) ≤ Real.exp 1 + Real.exp (-1) := by
          have : (Real.exp 1 - Real.exp t) * (1 - Real.exp (-(t + 1))) ≥ 0 := by
            have h1 : 0 ≤ Real.exp 1 - Real.exp t := sub_nonneg.mpr he1
            have h2 : 0 ≤ 1 - Real.exp (-(t + 1)) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
            exact mul_nonneg h1 h2
          have hmul : Real.exp (-(t + 1)) * Real.exp 1 = Real.exp (-t) := by
            rw [← Real.exp_add]; ring_nf
          have hmul2 : Real.exp (-(t + 1)) * Real.exp t = Real.exp (-1) := by
            rw [← Real.exp_add]; ring_nf
          nlinarith
        linarith
      linarith
    have hexp_ge : c ≤ Real.exp (-x * Real.cosh t) := Real.exp_le_exp.mpr (by nlinarith)
    have hnu_ge : 1 ≤ Real.cosh (ν * t) := Real.one_le_cosh _
    nlinarith [hc_pos]
  have hsub_le : ∫ t in Ioc (0 : ℝ) 1, Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) ≤ besselK ν x := by
    refine setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall fun _ ht => Ioc_subset_Ioi_self ht)
    exact Filter.Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
  have hconst : (∫ _t in Ioc (0 : ℝ) 1, c) = c := by simp
  linarith

/-- Exponential decay bound for `K_ν(x)` on `x ≥ 1`. -/
theorem besselK_le_exp_mul (ν : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    besselK ν x ≤ Real.exp (-x / 2) * besselK ν (1 / 2) := by
  have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) (Ioi 0) := by
    simpa using integrableOn_besselK_pow (by linarith : 0 < x) ν 0
  have hint_half : IntegrableOn (fun t : ℝ =>
      Real.exp (-(1 / 2 : ℝ) * Real.cosh t) * Real.cosh (ν * t)) (Ioi 0) := by
    simpa using integrableOn_besselK_pow (by positivity : (0 : ℝ) < 1 / 2) ν 0
  have hint2 : IntegrableOn (fun t : ℝ => Real.exp (-x / 2) *
      (Real.exp (-(1 / 2 : ℝ) * Real.cosh t) * Real.cosh (ν * t))) (Ioi 0) :=
    hint_half.const_mul _
  calc
    besselK ν x
        ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-x / 2) *
            (Real.exp (-(1 / 2 : ℝ) * Real.cosh t) * Real.cosh (ν * t)) := by
          refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun t _ => ?_
          have h1c : 1 ≤ Real.cosh t := Real.one_le_cosh t
          have hexp : -x * Real.cosh t ≤ -x / 2 + -(1 / 2 : ℝ) * Real.cosh t := by nlinarith
          have hexp2 : Real.exp (-x * Real.cosh t) ≤
              Real.exp (-x / 2) * Real.exp (-(1 / 2 : ℝ) * Real.cosh t) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp
          have hnu : 0 ≤ Real.cosh (ν * t) := (Real.cosh_pos _).le
          nlinarith
    _ = Real.exp (-x / 2) * besselK ν (1 / 2) := integral_const_mul _ _

private lemma hasDerivAt_besselK (ν : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt (besselK ν)
      (- ∫ t in Ioi (0 : ℝ), Real.exp (-x₀ * Real.cosh t) * Real.cosh t * Real.cosh (ν * t)) x₀ := by
  let δ : ℝ := x₀ / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℝ → ℝ → ℝ := fun x t => Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)
  let F' : ℝ → ℝ → ℝ := fun x t => -(Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (ν * t))
  let bound : ℝ → ℝ := fun t => Real.exp (-δ * Real.cosh t) * Real.cosh t * Real.cosh (ν * t)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ := by
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hx₀] with x _
    exact (by fun_prop : Continuous (F x)).aestronglyMeasurable
  have hF_int : Integrable (F x₀) μ := by
    change IntegrableOn (F x₀) (Ioi 0)
    dsimp [F]
    exact integrableOn_besselK_pow hx₀ ν 0 |>.congr (Filter.Eventually.of_forall fun t => by simp)
  have hF'_meas : AEStronglyMeasurable (F' x₀) μ :=
    (by fun_prop : Continuous (F' x₀)).aestronglyMeasurable
  have hbound_int : Integrable bound μ := by
    change IntegrableOn bound (Ioi 0)
    dsimp [bound]
    exact (integrableOn_besselK_pow hδ ν 1).congr (Filter.Eventually.of_forall fun t => by simp [pow_one])
  have h_bound : ∀ᵐ t ∂μ, ∀ x ∈ Metric.ball x₀ δ, ‖F' x t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ x hx
    have hx_ge : δ ≤ x := by
      have := abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hx)
      dsimp [δ] at *; linarith
    have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
    have hnu_pos : 0 < Real.cosh (ν * t) := Real.cosh_pos (ν * t)
    change |F' x t| ≤ bound t
    dsimp [F', bound]
    rw [abs_neg, abs_of_nonneg (by positivity)]
    have hexp : Real.exp (-x * Real.cosh t) ≤ Real.exp (-δ * Real.cosh t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    gcongr
  have h_diff : ∀ᵐ t ∂μ, ∀ x ∈ Metric.ball x₀ δ, HasDerivAt (F · t) (F' x t) x := by
    refine Filter.Eventually.of_forall fun t x _ => ?_
    have hd : HasDerivAt (fun z : ℝ => Real.exp (-z * Real.cosh t))
        (Real.exp (-x * Real.cosh t) * (-Real.cosh t)) x := by
      have hlin : HasDerivAt (fun z : ℝ => -z * Real.cosh t) (-Real.cosh t) x := by
        simpa using ((hasDerivAt_id x).neg.mul_const (Real.cosh t))
      exact hlin.exp
    exact (hd.mul_const (Real.cosh (ν * t))).congr_deriv (by dsimp [F']; ring)
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ hδ) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  refine hparam.congr_deriv ?_
  dsimp [F']
  rw [integral_neg]

private lemma hasDerivAt_deriv_besselK (ν : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt (deriv (besselK ν))
      (∫ t in Ioi (0 : ℝ), Real.exp (-x₀ * Real.cosh t) * (Real.cosh t) ^ 2 * Real.cosh (ν * t)) x₀ := by
  let δ : ℝ := x₀ / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let G : ℝ → ℝ → ℝ := fun x t => -(Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (ν * t))
  let G' : ℝ → ℝ → ℝ := fun x t => Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ 2 * Real.cosh (ν * t)
  let bound : ℝ → ℝ := fun t => Real.exp (-δ * Real.cosh t) * (Real.cosh t) ^ 2 * Real.cosh (ν * t)
  have hG_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (G x) μ := by
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hx₀] with x _
    exact (by fun_prop : Continuous (G x)).aestronglyMeasurable
  have hG_int : Integrable (G x₀) μ := by
    change IntegrableOn (G x₀) (Ioi 0)
    dsimp [G]
    exact (integrableOn_besselK_pow hx₀ ν 1).neg.congr (Filter.Eventually.of_forall fun t => by simp [pow_one])
  have hG'_meas : AEStronglyMeasurable (G' x₀) μ :=
    (by fun_prop : Continuous (G' x₀)).aestronglyMeasurable
  have hbound_int : Integrable bound μ := by
    change IntegrableOn bound (Ioi 0)
    exact integrableOn_besselK_pow hδ ν 2
  have h_bound : ∀ᵐ t ∂μ, ∀ x ∈ Metric.ball x₀ δ, ‖G' x t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ x hx
    have hx_ge : δ ≤ x := by
      have := abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hx)
      dsimp [δ] at *; linarith
    have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
    have hnu_pos : 0 < Real.cosh (ν * t) := Real.cosh_pos (ν * t)
    change |G' x t| ≤ bound t
    dsimp [G', bound]
    rw [abs_of_nonneg (by positivity)]
    have hexp : Real.exp (-x * Real.cosh t) ≤ Real.exp (-δ * Real.cosh t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    gcongr
  have h_diff : ∀ᵐ t ∂μ, ∀ x ∈ Metric.ball x₀ δ, HasDerivAt (G · t) (G' x t) x := by
    refine Filter.Eventually.of_forall fun t x _ => ?_
    have hd : HasDerivAt (fun z : ℝ => Real.exp (-z * Real.cosh t))
        (Real.exp (-x * Real.cosh t) * (-Real.cosh t)) x := by
      have hlin : HasDerivAt (fun z : ℝ => -z * Real.cosh t) (-Real.cosh t) x := by
        simpa using ((hasDerivAt_id x).neg.mul_const (Real.cosh t))
      exact hlin.exp
    exact ((hd.mul_const (Real.cosh t)).mul_const (Real.cosh (ν * t))).neg.congr_deriv
      (by dsimp [G']; ring)
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ hδ) hG_meas hG_int hG'_meas h_bound hbound_int h_diff).2
  have heq : deriv (besselK ν) =ᶠ[𝓝 x₀] fun x => ∫ t, G x t ∂μ := by
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hx₀] with x hx
    dsimp [G]
    rw [integral_neg]
    exact (hasDerivAt_besselK ν hx).deriv
  exact hparam.congr_of_eventuallyEq heq

/-- Modified Bessel ODE `x² K_ν''(x) + x K_ν'(x) - (x² + ν²) K_ν(x) = 0` for `x > 0`. -/
theorem besselK_ode (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (besselK ν)) x + x * deriv (besselK ν) x -
      (x ^ 2 + ν ^ 2) * besselK ν x = 0 := by
  have hd1 : deriv (besselK ν) x =
      - ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (ν * t) :=
    (hasDerivAt_besselK ν hx).deriv
  have hd2 : deriv (deriv (besselK ν)) x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ 2 * Real.cosh (ν * t) :=
    (hasDerivAt_deriv_besselK ν hx).deriv
  have hint0 : IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) (Ioi 0) := by
    simpa using integrableOn_besselK_pow hx ν 0
  have hint1 : IntegrableOn (fun t : ℝ =>
      Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (ν * t)) (Ioi 0) := by
    simpa [pow_one] using integrableOn_besselK_pow hx ν 1
  have hint2 : IntegrableOn (fun t : ℝ =>
      Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ 2 * Real.cosh (ν * t)) (Ioi 0) :=
    integrableOn_besselK_pow hx ν 2
  have hint_sinh0 : IntegrableOn (fun t : ℝ =>
      Real.exp (-x * Real.cosh t) * Real.sinh t * Real.sinh (ν * t)) (Ioi 0) := by
    simpa using integrableOn_besselK_sinh hx ν 0
  let g₁ : ℝ → ℝ := fun t => -x * Real.sinh t * Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)
  let g₁' : ℝ → ℝ := fun t =>
    (x ^ 2 * (Real.sinh t) ^ 2 - x * Real.cosh t) * Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) -
      x * ν * (Real.exp (-x * Real.cosh t) * Real.sinh t * Real.sinh (ν * t))
  have hg₁_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g₁ (g₁' t) t := by
    intro t _
    have hs : HasDerivAt (fun u : ℝ => -x * Real.sinh u) (-x * Real.cosh t) t := by
      simpa using (Real.hasDerivAt_sinh t).const_mul (-x)
    have he : HasDerivAt (fun u : ℝ => Real.exp (-x * Real.cosh u))
        (Real.exp (-x * Real.cosh t) * (-x * Real.sinh t)) t :=
      ((Real.hasDerivAt_cosh t).const_mul (-x)).exp
    have hc : HasDerivAt (fun u : ℝ => Real.cosh (ν * u)) (Real.sinh (ν * t) * ν) t := by
      have hlin : HasDerivAt (fun u : ℝ => ν * u) ν t := by
        simpa using (hasDerivAt_id t).const_mul ν
      exact (Real.hasDerivAt_cosh (ν * t)).comp t hlin
    exact ((hs.mul he).mul hc).congr_deriv (by dsimp [g₁']; ring)
  have hg₁_int : IntegrableOn g₁' (Ioi 0) volume := by
    have hsub1 : IntegrableOn (fun t : ℝ =>
        (x ^ 2 * (Real.sinh t) ^ 2 - x * Real.cosh t) * Real.exp (-x * Real.cosh t) * Real.cosh (ν * t))
        (Ioi 0) := by
      have ha := hint2.const_mul (x ^ 2)
      have hb := hint1.const_mul x
      have hc := hint0.const_mul (x ^ 2)
      refine ((ha.sub hb).sub hc).congr (Filter.Eventually.of_forall fun t => ?_)
      have hcs : (Real.sinh t) ^ 2 = (Real.cosh t) ^ 2 - 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq t]
      dsimp
      rw [hcs]; ring
    have hsub2 : IntegrableOn (fun t : ℝ =>
        x * ν * (Real.exp (-x * Real.cosh t) * Real.sinh t * Real.sinh (ν * t))) (Ioi 0) :=
      hint_sinh0.const_mul _
    exact hsub1.sub hsub2
  have hg₁_tend : Tendsto g₁ atTop (𝓝 0) := by
    let C₁ : ℝ := Real.exp (((1 : ℕ) + |ν| + 1) ^ 2 / (x / 2))
    have htend₁ : Tendsto (fun t : ℝ => x * (C₁ * Real.exp (-t))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C₁).const_mul x
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds htend₁ (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_)
    refine eventually_atTop.mpr ⟨0, fun t ht => ?_⟩
    have hsinh1 : |Real.sinh t| ≤ Real.cosh t := by
      rw [Real.sinh_eq, Real.cosh_eq, abs_le]
      constructor <;> linarith [Real.exp_pos t, Real.exp_pos (-t)]
    have hbd := besselK_kernel_bound hx ν 1 ht
    rw [Real.norm_of_nonneg (by positivity)] at hbd
    dsimp [g₁, C₁]
    simp only [abs_mul, abs_neg, abs_of_pos hx,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.cosh_pos _)]
    calc
      x * |Real.sinh t| * Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)
          ≤ x * (Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ 1 * Real.cosh (ν * t)) := by
            rw [pow_one]
            have hexp_nn : 0 ≤ Real.exp (-x * Real.cosh t) := (Real.exp_pos _).le
            have hnu_nn : 0 ≤ Real.cosh (ν * t) := (Real.cosh_pos _).le
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsinh1 hx.le) hexp_nn) hnu_nn |>.trans_eq
              (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left hbd hx.le
  have hibp1 := integral_Ioi_of_hasDerivAt_of_tendsto' hg₁_deriv hg₁_int hg₁_tend
  have hg₁_0 : g₁ 0 = 0 := by simp [g₁]
  rw [hg₁_0, sub_zero] at hibp1
  let g₂ : ℝ → ℝ := fun t => Real.exp (-x * Real.cosh t) * Real.sinh (ν * t)
  let g₂' : ℝ → ℝ := fun t =>
    -(x * (Real.exp (-x * Real.cosh t) * Real.sinh t * Real.sinh (ν * t))) +
      ν * (Real.exp (-x * Real.cosh t) * Real.cosh (ν * t))
  have hg₂_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g₂ (g₂' t) t := by
    intro t _
    have he : HasDerivAt (fun u : ℝ => Real.exp (-x * Real.cosh u))
        (Real.exp (-x * Real.cosh t) * (-x * Real.sinh t)) t :=
      ((Real.hasDerivAt_cosh t).const_mul (-x)).exp
    have hs : HasDerivAt (fun u : ℝ => Real.sinh (ν * u)) (Real.cosh (ν * t) * ν) t := by
      have hlin : HasDerivAt (fun u : ℝ => ν * u) ν t := by
        simpa using (hasDerivAt_id t).const_mul ν
      exact (Real.hasDerivAt_sinh (ν * t)).comp t hlin
    exact (he.mul hs).congr_deriv (by dsimp [g₂']; ring)
  have hg₂_int : IntegrableOn g₂' (Ioi 0) :=
    (hint_sinh0.const_mul x).neg.add (hint0.const_mul ν)
  have hg₂_tend : Tendsto g₂ atTop (𝓝 0) := by
    let C₂ : ℝ := Real.exp (((0 : ℕ) + |ν| + 1) ^ 2 / (x / 2))
    have htend₂ : Tendsto (fun t : ℝ => C₂ * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C₂
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds htend₂ (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_)
    refine eventually_atTop.mpr ⟨0, fun t ht => ?_⟩
    have hsinh2 : |Real.sinh (ν * t)| ≤ Real.cosh (ν * t) := by
      rw [Real.sinh_eq, Real.cosh_eq, abs_le]
      constructor <;> linarith [Real.exp_pos (ν * t), Real.exp_pos (-(ν * t))]
    have hbd := besselK_kernel_bound hx ν 0 ht
    rw [Real.norm_of_nonneg (by positivity)] at hbd
    dsimp [g₂, C₂]
    simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-x * Real.cosh t) * |Real.sinh (ν * t)|
          ≤ Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ 0 * Real.cosh (ν * t) := by
            rw [pow_zero, mul_one]
            exact mul_le_mul_of_nonneg_left hsinh2 (Real.exp_pos _).le
      _ ≤ _ := hbd
  have hibp2 := integral_Ioi_of_hasDerivAt_of_tendsto' hg₂_deriv hg₂_int hg₂_tend
  have hg₂_0 : g₂ 0 = 0 := by simp [g₂]
  rw [hg₂_0, sub_zero] at hibp2
  have hibp2_eq : x * ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.sinh t * Real.sinh (ν * t) =
      ν * besselK ν x := by
    have hsplit : (∫ t in Ioi (0 : ℝ), g₂' t) =
        -(x * ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.sinh t * Real.sinh (ν * t)) +
          ν * besselK ν x := by
      have hadd := integral_add (hint_sinh0.const_mul x).neg (hint0.const_mul ν)
      dsimp [g₂', besselK] at hadd ⊢
      rw [integral_neg, integral_const_mul, integral_const_mul] at hadd
      exact hadd
    linarith [hibp2]
  have hibp1_eq : (∫ t in Ioi (0 : ℝ),
      (x ^ 2 * (Real.sinh t) ^ 2 - x * Real.cosh t) * Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) =
      ν * (x * ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.sinh t * Real.sinh (ν * t)) := by
    have hsub1 : IntegrableOn (fun t : ℝ =>
        (x ^ 2 * (Real.sinh t) ^ 2 - x * Real.cosh t) * Real.exp (-x * Real.cosh t) * Real.cosh (ν * t))
        (Ioi 0) := by
      have ha := hint2.const_mul (x ^ 2)
      have hb := hint1.const_mul x
      have hc := hint0.const_mul (x ^ 2)
      refine ((ha.sub hb).sub hc).congr (Filter.Eventually.of_forall fun t => ?_)
      have hcs : (Real.sinh t) ^ 2 = (Real.cosh t) ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
      dsimp; rw [hcs]; ring
    have hsub2 : IntegrableOn (fun t : ℝ =>
        x * ν * (Real.exp (-x * Real.cosh t) * Real.sinh t * Real.sinh (ν * t))) (Ioi 0) :=
      hint_sinh0.const_mul _
    have hsub := integral_sub hsub1 hsub2
    dsimp [g₁'] at hibp1
    rw [integral_const_mul] at hsub
    linarith [hibp1, hsub]
  have hlhs : (∫ t in Ioi (0 : ℝ),
      (x ^ 2 * (Real.sinh t) ^ 2 - x * Real.cosh t) * Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) =
      x ^ 2 * deriv (deriv (besselK ν)) x + x * deriv (besselK ν) x - x ^ 2 * besselK ν x := by
    have hcong : (∫ t in Ioi (0 : ℝ),
        (x ^ 2 * (Real.sinh t) ^ 2 - x * Real.cosh t) * Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) =
        ∫ t in Ioi (0 : ℝ),
          (x ^ 2 * (Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ 2 * Real.cosh (ν * t)) -
            x * (Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (ν * t)) -
            x ^ 2 * (Real.exp (-x * Real.cosh t) * Real.cosh (ν * t))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      have hcs : (Real.sinh t) ^ 2 = (Real.cosh t) ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
      rw [hcs]; ring
    have hsub12 := integral_sub ((hint2.const_mul (x ^ 2)).sub (hint1.const_mul x)) (hint0.const_mul (x ^ 2))
    have hsub1 := integral_sub (hint2.const_mul (x ^ 2)) (hint1.const_mul x)
    dsimp at hsub12 hsub1
    rw [hcong, hsub12, hsub1, integral_const_mul, integral_const_mul, integral_const_mul, hd1, hd2]
    dsimp [besselK]
    ring
  grind only

/-! ### 2. 1D and 2D Cusp Hardy Inequality -/

/-- One-dimensional weighted cusp Hardy inequality on `[Y₀, R]` for `0 < Y₀ ≤ R`:
`∫_{Y₀}^R g(y)² / y² dy ≤ 4 ∫_{Y₀}^R g'(y)² dy` whenever `g Y₀ = 0`. -/
theorem hardy_oneD_Icc {Y₀ R : ℝ} (hY₀ : 0 < Y₀) (hR : Y₀ ≤ R)
    {g g' : ℝ → ℝ} (hg : ∀ y ∈ Icc Y₀ R, HasDerivAt g (g' y) y)
    (h0 : g Y₀ = 0) (hint_g' : ContinuousOn g' (Icc Y₀ R)) :
    (∫ y in Y₀..R, g y ^ 2 / y ^ 2) ≤ 4 * ∫ y in Y₀..R, g' y ^ 2 := by
  have hcont_g : ContinuousOn g (Icc Y₀ R) := fun y hy => (hg y hy).continuousAt.continuousWithinAt
  have hint_deriv : IntervalIntegrable (fun y => g y ^ 2 / y ^ 2 - 2 * (g y / y) * g' y) volume Y₀ R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hR]
    have hy0 : ∀ y ∈ Icc Y₀ R, y ≠ 0 := fun y hy => (hY₀.trans_le hy.1).ne'
    exact ((hcont_g.pow 2).div (continuousOn_id.pow 2) fun y hy => pow_ne_zero 2 (hy0 y hy)).sub
      (((hcont_g.div continuousOn_id hy0).const_mul 2).mul hint_g')
  have hftc : (∫ y in Y₀..R, (g y ^ 2 / y ^ 2 - 2 * (g y / y) * g' y)) =
      -(g R ^ 2 / R) - (-(g Y₀ ^ 2 / Y₀)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => -(g y ^ 2 / y))
      (fun y hy => ?_) hint_deriv
    rw [uIcc_of_le hR] at hy
    have hy_ne : y ≠ 0 := (hY₀.trans_le hy.1).ne'
    have hd := ((hg y hy).pow 2).div (hasDerivAt_id y) hy_ne
    refine hd.neg.congr_deriv ?_
    have hd_simp : (2 : ℕ) - 1 = 1 := rfl
    field_simp [hy_ne]
    ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); ring)
  rw [h0, zero_pow two_ne_zero, zero_div, neg_zero, sub_zero] at hftc
  have hint1 : IntervalIntegrable (fun y => g y ^ 2 / y ^ 2) volume Y₀ R := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hR]
    exact ((hcont_g.pow 2).div (continuousOn_id.pow 2) fun y hy =>
      pow_ne_zero 2 (hY₀.trans_le hy.1).ne').integrableOn_compact isCompact_Icc
  have hint2 : IntervalIntegrable (fun y => 2 * (g y / y) * g' y) volume Y₀ R := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hR]
    exact (((hcont_g.div continuousOn_id fun y hy => (hY₀.trans_le hy.1).ne').const_mul 2).mul
      hint_g').integrableOn_compact isCompact_Icc
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  have hR_pos : 0 < R := hY₀.trans_le hR
  have hle_cross : (∫ y in Y₀..R, g y ^ 2 / y ^ 2) ≤ ∫ y in Y₀..R, 2 * (g y / y) * g' y := by
    have hnonpos : -(g R ^ 2 / R) ≤ 0 := neg_nonpos.mpr (by positivity)
    linarith
  have hint_rhs : IntervalIntegrable (fun y => (1 / 2 : ℝ) * (g y ^ 2 / y ^ 2) + 2 * g' y ^ 2) volume Y₀ R := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hR]
    have h1 := ((hcont_g.pow 2).div (continuousOn_id.pow 2) fun y hy =>
      pow_ne_zero 2 (hY₀.trans_le hy.1).ne').const_mul (1 / 2 : ℝ)
    have h2 := (hint_g'.pow 2).const_mul 2
    exact (h1.add h2).integrableOn_compact isCompact_Icc
  have hpt : (∫ y in Y₀..R, 2 * (g y / y) * g' y) ≤
      ∫ y in Y₀..R, ((1 / 2 : ℝ) * (g y ^ 2 / y ^ 2) + 2 * g' y ^ 2) := by
    refine intervalIntegral.integral_mono_on hR hint2 hint_rhs fun y _ => ?_
    rw [← div_pow]
    nlinarith [sq_nonneg (g y / y - 2 * g' y)]
  have hint_g2 : IntervalIntegrable (fun y => g' y ^ 2) volume Y₀ R := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hR]
    exact (hint_g'.pow 2).integrableOn_compact isCompact_Icc
  rw [intervalIntegral.integral_add (hint1.const_mul _) (hint_g2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hpt
  linarith

/-- Two-dimensional cusp Hardy inequality on `[0, N] × [Y₀, R]` for `0 ≤ N` and `0 < Y₀ ≤ R`:
`∫₀^N ∫_{Y₀}^R g(x, y)² / y² dy dx ≤ 4 ∫₀^N ∫_{Y₀}^R ((∂_x g)² + (∂_y g)²) dy dx`
whenever `g x Y₀ = 0` for all `x ∈ [0, N]`. -/
theorem hardy_cusp_twoD_Icc {N Y₀ R : ℝ} (hN : 0 ≤ N) (hY₀ : 0 < Y₀) (hR : Y₀ ≤ R)
    {g gx gy : ℝ → ℝ → ℝ}
    (hgy : ∀ x ∈ Icc 0 N, ∀ y ∈ Icc Y₀ R, HasDerivAt (g x) (gy x y) y)
    (h0 : ∀ x ∈ Icc 0 N, g x Y₀ = 0)
    (hcont_g : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc 0 N ×ˢ Icc Y₀ R))
    (hcont_gx : ContinuousOn (fun p : ℝ × ℝ => gx p.1 p.2) (Icc 0 N ×ˢ Icc Y₀ R))
    (hcont_gy : ContinuousOn (fun p : ℝ × ℝ => gy p.1 p.2) (Icc 0 N ×ˢ Icc Y₀ R)) :
    (∫ x in 0..N, ∫ y in Y₀..R, g x y ^ 2 / y ^ 2) ≤
      4 * ∫ x in 0..N, ∫ y in Y₀..R, (gx x y ^ 2 + gy x y ^ 2) := by
  have hint_L : IntervalIntegrable (fun x => ∫ y in Y₀..R, g x y ^ 2 / y ^ 2) volume 0 N := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hN]
    have hcont_f : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2 ^ 2 / p.2 ^ 2) (Icc 0 N ×ˢ Icc Y₀ R) :=
      (hcont_g.pow 2).div ((continuous_snd.pow 2).continuousOn)
        fun p hp => pow_ne_zero 2 (hY₀.trans_le hp.2.1).ne'
    have hint_prod : Integrable (fun p : ℝ × ℝ => g p.1 p.2 ^ 2 / p.2 ^ 2)
        ((volume.restrict (Ioc 0 N)).prod (volume.restrict (Ioc Y₀ R))) := by
      rw [Measure.prod_restrict]
      exact (hcont_f.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have h2 : IntegrableOn (fun x => ∫ y in Ioc Y₀ R, g x y ^ 2 / y ^ 2) (Ioc 0 N) :=
      hint_prod.integral_prod_left
    have hIcc : IntegrableOn (fun x => ∫ y in Y₀..R, g x y ^ 2 / y ^ 2) (Ioc 0 N) :=
      h2.congr (Filter.Eventually.of_forall fun x => (intervalIntegral.integral_of_le hR).symm)
    exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr hIcc
  have hint_R : IntervalIntegrable
      (fun x => 4 * ∫ y in Y₀..R, (gx x y ^ 2 + gy x y ^ 2)) volume 0 N := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hN]
    have hcont_f : ContinuousOn (fun p : ℝ × ℝ => gx p.1 p.2 ^ 2 + gy p.1 p.2 ^ 2)
        (Icc 0 N ×ˢ Icc Y₀ R) :=
      (hcont_gx.pow 2).add (hcont_gy.pow 2)
    have hint_prod : Integrable (fun p : ℝ × ℝ => gx p.1 p.2 ^ 2 + gy p.1 p.2 ^ 2)
        ((volume.restrict (Ioc 0 N)).prod (volume.restrict (Ioc Y₀ R))) := by
      rw [Measure.prod_restrict]
      exact (hcont_f.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have h2 : IntegrableOn (fun x => ∫ y in Ioc Y₀ R, (gx x y ^ 2 + gy x y ^ 2)) (Ioc 0 N) :=
      hint_prod.integral_prod_left
    have hIcc : IntegrableOn (fun x => 4 * ∫ y in Y₀..R, (gx x y ^ 2 + gy x y ^ 2)) (Ioc 0 N) :=
      (h2.const_mul 4).congr (Filter.Eventually.of_forall fun x =>
        congrArg (4 * ·) (intervalIntegral.integral_of_le hR).symm)
    exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr hIcc
  have hmono : (∫ x in 0..N, ∫ y in Y₀..R, g x y ^ 2 / y ^ 2) ≤
      ∫ x in 0..N, 4 * ∫ y in Y₀..R, (gx x y ^ 2 + gy x y ^ 2) := by
    refine intervalIntegral.integral_mono_on hN hint_L hint_R fun x hx => ?_
    have hcont_gy_x : ContinuousOn (gy x) (Icc Y₀ R) :=
      hcont_gy.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩
    have h1d := hardy_oneD_Icc hY₀ hR (hgy x hx) (h0 x hx) hcont_gy_x
    have hcont_gx_x : ContinuousOn (gx x) (Icc Y₀ R) :=
      hcont_gx.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩
    have hint1 : IntervalIntegrable (fun y => gy x y ^ 2) volume Y₀ R := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hR]
      exact (hcont_gy_x.pow 2).integrableOn_compact isCompact_Icc
    have hint2 : IntervalIntegrable (fun y => gx x y ^ 2 + gy x y ^ 2) volume Y₀ R := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hR]
      exact ((hcont_gx_x.pow 2).add (hcont_gy_x.pow 2)).integrableOn_compact isCompact_Icc
    have hle : (∫ y in Y₀..R, gy x y ^ 2) ≤ ∫ y in Y₀..R, (gx x y ^ 2 + gy x y ^ 2) :=
      intervalIntegral.integral_mono_on hR hint1 hint2 fun y _ => by linarith [sq_nonneg (gx x y)]
    linarith
  simpa [intervalIntegral.integral_const_mul] using hmono

/-! ### 3. Hyperbolic Laplacian and Poincaré Series on `Γ(N) \ ℍ²` -/

/-- The Poincaré seed `y^w * exp(2 π i α (x + i y))` as a function of `(x, y)`. -/
def poincareSeedXY (α : ℝ) (w : ℂ) (x y : ℝ) : ℂ :=
  (y : ℂ) ^ w * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + y * Complex.I))

/-- Hyperbolic Laplacian `-y² (∂_x² + ∂_y²)` on `ℝ × ℝ → ℂ`. -/
def uhpLaplacianXY (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  -(y : ℂ) ^ 2 *
    (deriv (fun t : ℝ => deriv (fun u : ℝ => f u y) t) x +
      deriv (fun s : ℝ => deriv (fun v : ℝ => f x v) s) y)

private lemma poincareSeedXY_hasDerivAt_x (α : ℝ) (w : ℂ) (y : ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => poincareSeedXY α w u y)
      (2 * Real.pi * Complex.I * (α : ℂ) * poincareSeedXY α w t y) t := by
  let c : ℂ := 2 * Real.pi * Complex.I * (α : ℂ)
  have hlin : HasDerivAt (fun u : ℝ => c * ((u : ℂ) + y * Complex.I)) c t := by
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa using (h1.add_const (y * Complex.I)).const_mul c
  have hexp : HasDerivAt (fun u : ℝ => Complex.exp (c * ((u : ℂ) + y * Complex.I)))
      (Complex.exp (c * ((t : ℂ) + y * Complex.I)) * c) t := hlin.cexp
  simpa [poincareSeedXY, c, mul_comm, mul_assoc, mul_left_comm] using hexp.const_mul ((y : ℂ) ^ w)

private lemma poincareSeedXY_hasDerivAt_y (α : ℝ) (w : ℂ) (x : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun v : ℝ => poincareSeedXY α w x v)
      ((w * (s : ℂ) ^ (w - 1) + 2 * Real.pi * Complex.I * (α : ℂ) * Complex.I * (s : ℂ) ^ w) *
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + s * Complex.I))) s := by
  let c : ℂ := 2 * Real.pi * Complex.I * (α : ℂ)
  have hp : HasDerivAt (fun v : ℝ => (v : ℂ) ^ w) (w * (s : ℂ) ^ (w - 1) * 1) s :=
    (HasDerivAt.cpow_const (hasDerivAt_id (s : ℂ)) (by simp [hs])).comp_ofReal
  have hlin : HasDerivAt (fun v : ℝ => c * ((x : ℂ) + v * Complex.I)) (c * Complex.I) s := by
    have hcast : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    simpa using ((hcast.mul_const Complex.I).const_add (x : ℂ)).const_mul c
  have he : HasDerivAt (fun v : ℝ => Complex.exp (c * ((x : ℂ) + v * Complex.I)))
      (Complex.exp (c * ((x : ℂ) + s * Complex.I)) * (c * Complex.I)) s := hlin.cexp
  exact (hp.mul he).congr_deriv (by dsimp [c]; ring)

/-- Explicit PDE for the Poincaré seed:
`(Δ - w (1 - w)) (y^w e^{2π i α z}) = 4 π α w * y^{w+1} e^{2π i α z}` for `y > 0`. -/
theorem uhpLaplacianXY_poincareSeedXY (α : ℝ) (w : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    uhpLaplacianXY (poincareSeedXY α w) x y - w * (1 - w) * poincareSeedXY α w x y =
      4 * Real.pi * α * w * poincareSeedXY α (w + 1) x y := by
  let c : ℂ := 2 * Real.pi * Complex.I * (α : ℂ)
  have hx2 : deriv (fun t : ℝ => deriv (fun u : ℝ => poincareSeedXY α w u y) t) x =
      c ^ 2 * poincareSeedXY α w x y := by
    have hfn : (fun t : ℝ => deriv (fun u : ℝ => poincareSeedXY α w u y) t) =
        fun t : ℝ => c * poincareSeedXY α w t y :=
      funext fun t => (poincareSeedXY_hasDerivAt_x α w y t).deriv
    rw [hfn]
    exact ((poincareSeedXY_hasDerivAt_x α w y x).const_mul c).deriv.trans (by ring)
  have hy2 : deriv (fun s : ℝ => deriv (fun v : ℝ => poincareSeedXY α w x v) s) y =
      (w * (w - 1) * (y : ℂ) ^ (w - 2) + 2 * c * Complex.I * w * (y : ℂ) ^ (w - 1) +
        (c * Complex.I) ^ 2 * (y : ℂ) ^ w) *
        Complex.exp (c * ((x : ℂ) + y * Complex.I)) := by
    have heq : (fun s : ℝ => deriv (fun v : ℝ => poincareSeedXY α w x v) s) =ᶠ[𝓝 y]
        fun s : ℝ => (w * (s : ℂ) ^ (w - 1) + c * Complex.I * (s : ℂ) ^ w) *
          Complex.exp (c * ((x : ℂ) + s * Complex.I)) := by
      filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) continuous_id).mem_nhds hy]
        with s hs
      exact (poincareSeedXY_hasDerivAt_y α w x hs).deriv
    have hp1 : HasDerivAt (fun v : ℝ => (v : ℂ) ^ (w - 1)) ((w - 1) * (y : ℂ) ^ (w - 2)) y := by
      have h := ((hasDerivAt_id (y : ℂ)).cpow_const (c := w - 1) (by simp [hy])).comp_ofReal
      have hexp_eq : w - 1 - 1 = w - 2 := by ring
      simpa [hexp_eq, mul_one] using h
    have hp0 : HasDerivAt (fun v : ℝ => (v : ℂ) ^ w) (w * (y : ℂ) ^ (w - 1)) y := by
      simpa [mul_one] using ((hasDerivAt_id (y : ℂ)).cpow_const (c := w) (by simp [hy])).comp_ofReal
    have hcoef : HasDerivAt (fun v : ℝ => w * (v : ℂ) ^ (w - 1) + c * Complex.I * (v : ℂ) ^ w)
        (w * ((w - 1) * (y : ℂ) ^ (w - 2)) + c * Complex.I * (w * (y : ℂ) ^ (w - 1))) y :=
      (hp1.const_mul w).add (hp0.const_mul (c * Complex.I))
    have hlin : HasDerivAt (fun v : ℝ => c * ((x : ℂ) + v * Complex.I)) (c * Complex.I) y := by
      have hcast : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      simpa using ((hcast.mul_const Complex.I).const_add (x : ℂ)).const_mul c
    have he : HasDerivAt (fun v : ℝ => Complex.exp (c * ((x : ℂ) + v * Complex.I)))
        (Complex.exp (c * ((x : ℂ) + y * Complex.I)) * (c * Complex.I)) y := hlin.cexp
    have hprod : HasDerivAt
        (fun v : ℝ => (w * (v : ℂ) ^ (w - 1) + c * Complex.I * (v : ℂ) ^ w) *
          Complex.exp (c * ((x : ℂ) + v * Complex.I)))
        ((w * (w - 1) * (y : ℂ) ^ (w - 2) + 2 * c * Complex.I * w * (y : ℂ) ^ (w - 1) +
          (c * Complex.I) ^ 2 * (y : ℂ) ^ w) *
          Complex.exp (c * ((x : ℂ) + y * Complex.I))) y :=
      (hcoef.mul he).congr_deriv (by ring)
    exact (hprod.congr_of_eventuallyEq heq).deriv
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hp_w2 : (y : ℂ) ^ 2 * (y : ℂ) ^ (w - 2) = (y : ℂ) ^ w := by
    rw [← Complex.cpow_natCast (y : ℂ) 2, ← Complex.cpow_add _ _ hyC]
    simp
  have hp_w1 : (y : ℂ) ^ 2 * (y : ℂ) ^ (w - 1) = (y : ℂ) ^ (w + 1) := by
    rw [← Complex.cpow_natCast (y : ℂ) 2, ← Complex.cpow_add _ _ hyC]
    congr 1; ring
  have hcI_sq : c ^ 2 + (c * Complex.I) ^ 2 = 0 := by
    have hfac : c ^ 2 + (c * Complex.I) ^ 2 = c ^ 2 * (1 + Complex.I ^ 2) := by ring
    rw [hfac, Complex.I_sq]; ring
  have h2cI : -2 * c * Complex.I = 4 * (Real.pi : ℂ) * (α : ℂ) := by
    dsimp [c]
    rw [show -2 * (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ)) * Complex.I =
      -4 * (Real.pi : ℂ) * (α : ℂ) * Complex.I ^ 2 by ring, Complex.I_sq]
    ring
  rw [uhpLaplacianXY, hx2, hy2]
  dsimp [poincareSeedXY]
  calc
    -(y : ℂ) ^ 2 * (c ^ 2 * ((y : ℂ) ^ w * Complex.exp (c * ((x : ℂ) + y * Complex.I))) +
        (w * (w - 1) * (y : ℂ) ^ (w - 2) + 2 * c * Complex.I * w * (y : ℂ) ^ (w - 1) +
          (c * Complex.I) ^ 2 * (y : ℂ) ^ w) * Complex.exp (c * ((x : ℂ) + y * Complex.I))) -
        w * (1 - w) * ((y : ℂ) ^ w * Complex.exp (c * ((x : ℂ) + y * Complex.I)))
        = -((c ^ 2 + (c * Complex.I) ^ 2) * (y : ℂ) ^ 2 * (y : ℂ) ^ w +
            w * (w - 1) * ((y : ℂ) ^ 2 * (y : ℂ) ^ (w - 2)) +
            2 * c * Complex.I * w * ((y : ℂ) ^ 2 * (y : ℂ) ^ (w - 1))) *
            Complex.exp (c * ((x : ℂ) + y * Complex.I)) -
          w * (1 - w) * ((y : ℂ) ^ w * Complex.exp (c * ((x : ℂ) + y * Complex.I))) := by
            ring
    _ = -(w * (w - 1) * (y : ℂ) ^ w + 2 * c * Complex.I * w * (y : ℂ) ^ (w + 1)) *
            Complex.exp (c * ((x : ℂ) + y * Complex.I)) -
          w * (1 - w) * ((y : ℂ) ^ w * Complex.exp (c * ((x : ℂ) + y * Complex.I))) := by
            rw [hcI_sq, zero_mul, zero_mul, zero_add, hp_w2, hp_w1]
    _ = (-2 * c * Complex.I) * w * ((y : ℂ) ^ (w + 1) * Complex.exp (c * ((x : ℂ) + y * Complex.I))) := by
            ring
    _ = 4 * Real.pi * α * w * ((y : ℂ) ^ (w + 1) * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + y * Complex.I))) := by
            rw [h2cI]

/-- Left coset equivalence relation on `CongruenceSubgroup.Gamma N` modulo `⟨T^N⟩`. -/
def gammaInfSetoid (N : ℕ) : Setoid (CongruenceSubgroup.Gamma N) where
  r γ₁ γ₂ := ∃ k : ℤ, (γ₁ : SL(2, ℤ)) = ModularGroup.T ^ ((N : ℤ) * k) * (γ₂ : SL(2, ℤ))
  iseqv :=
    { refl := fun γ => ⟨0, by simp⟩
      symm := by
        rintro γ₁ γ₂ ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        rw [hk, ← mul_assoc, ← zpow_add]
        simp
      trans := by
        rintro γ₁ γ₂ γ₃ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
        refine ⟨k₁ + k₂, ?_⟩
        rw [hk₁, hk₂, ← mul_assoc, ← zpow_add]
        congr 2; ring }

/-- Congruence Poincaré seed `((γ • z).im)^w * exp(2π i (m / N) (γ • z))`, invariant under
left multiplication of `γ` by `T^(N k)`. -/
def poincareCosetTerm (N m : ℕ) (w : ℂ) (z : ℍ) (q : Quotient (gammaInfSetoid N)) : ℂ :=
  Quotient.liftOn q
    (fun γ : CongruenceSubgroup.Gamma N =>
      let gz : ℍ := (γ : SL(2, ℤ)) • z
      ((gz.im : ℝ) : ℂ) ^ w *
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / N) * (gz : ℂ)))
    (by
      intro γ₁ γ₂ ⟨k, hk⟩
      have hact : (γ₁ : SL(2, ℤ)) • z = (ModularGroup.T ^ ((N : ℤ) * k)) • ((γ₂ : SL(2, ℤ)) • z) := by
        rw [← mul_smul, ← hk]
      dsimp only
      rw [hact]
      have hz_eq : ((ModularGroup.T ^ ((N : ℤ) * k) • ((γ₂ : SL(2, ℤ)) • z) : ℍ) : ℂ) =
          (((γ₂ : SL(2, ℤ)) • z : ℍ) : ℂ) + ((N : ℤ) * k : ℤ) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]
        simp [ModularGroup.coe_T_zpow, -map_zpow]
      have him_eq : (ModularGroup.T ^ ((N : ℤ) * k) • ((γ₂ : SL(2, ℤ)) • z)).im =
          ((γ₂ : SL(2, ℤ)) • z).im := by
        have him := congrArg Complex.im hz_eq
        simpa [UpperHalfPlane.coe_im] using him
      rw [him_eq, hz_eq]
      by_cases hN0 : (N : ℂ) = 0
      · simp [hN0]
      · have hexp : Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / N) *
            ((((γ₂ : SL(2, ℤ)) • z : ℍ) : ℂ) + (((N : ℤ) * k : ℤ) : ℂ))) =
            Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / N) *
              (((γ₂ : SL(2, ℤ)) • z : ℍ) : ℂ)) := by
          have hadd : 2 * Real.pi * Complex.I * ((m : ℂ) / N) *
              ((((γ₂ : SL(2, ℤ)) • z : ℍ) : ℂ) + (((N : ℤ) * k : ℤ) : ℂ)) =
              2 * Real.pi * Complex.I * ((m : ℂ) / N) * (((γ₂ : SL(2, ℤ)) • z : ℍ) : ℂ) +
                ((m : ℤ) * k : ℤ) * (2 * Real.pi * Complex.I) := by
            push_cast
            field_simp [hN0]
          rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [hexp])

/-- Congruence Poincaré series `U_m(z, w)` on `Γ(N) \ ℍ²`. -/
def poincareSeries (N m : ℕ) (w : ℂ) (z : ℍ) : ℂ :=
  ∑' q : Quotient (gammaInfSetoid N), poincareCosetTerm N m w z q

lemma gammaInfSetoid_bottom_row_injective (N : ℕ) :
    Function.Injective (fun q : Quotient (gammaInfSetoid N) =>
      Quotient.liftOn q (fun γ : CongruenceSubgroup.Gamma N => ![((γ : SL(2, ℤ)) 1 0), ((γ : SL(2, ℤ)) 1 1)])
        (by
          rintro γ₁ γ₂ ⟨k, hk⟩
          have hcoe := congrArg (fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) hk
          simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow] at hcoe
          ext i
          fin_cases i
          · change (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
            rw [hcoe]; simp [Matrix.mul_apply, Fin.sum_univ_two]
          · change (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
            rw [hcoe]; simp [Matrix.mul_apply, Fin.sum_univ_two])) := by
  intro q₁ q₂ hq
  induction q₁ using Quotient.inductionOn with | h γ₁ =>
  induction q₂ using Quotient.inductionOn with | h γ₂ =>
  apply Quotient.sound
  have hc : (γ₁ : SL(2, ℤ)) 1 0 = (γ₂ : SL(2, ℤ)) 1 0 := congrFun hq 0
  have hd : (γ₁ : SL(2, ℤ)) 1 1 = (γ₂ : SL(2, ℤ)) 1 1 := congrFun hq 1
  have hmul : (γ₁ : SL(2, ℤ)) * (γ₂ : SL(2, ℤ))⁻¹ ∈ CongruenceSubgroup.Gamma N :=
    (CongruenceSubgroup.Gamma N).mul_mem γ₁.2 ((CongruenceSubgroup.Gamma N).inv_mem γ₂.2)
  have hinv : (((γ₂ : SL(2, ℤ))⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![(γ₂ : SL(2, ℤ)) 1 1, -(γ₂ : SL(2, ℤ)) 0 1],
        ![-(γ₂ : SL(2, ℤ)) 1 0, (γ₂ : SL(2, ℤ)) 0 0]] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have h10 : ((γ₁ : SL(2, ℤ)) * (γ₂ : SL(2, ℤ))⁻¹) 1 0 = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, hinv, Matrix.mul_apply, Fin.sum_univ_two]
    simp [hc, hd]; ring
  have h11 : ((γ₁ : SL(2, ℤ)) * (γ₂ : SL(2, ℤ))⁻¹) 1 1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, hinv, Matrix.mul_apply, Fin.sum_univ_two]
    have hdet := (γ₂ : SL(2, ℤ)).property
    rw [Matrix.det_fin_two] at hdet
    simp [hc, hd]; linarith
  have h00 : ((γ₁ : SL(2, ℤ)) * (γ₂ : SL(2, ℤ))⁻¹) 0 0 = 1 := by
    have hdet := ((γ₁ : SL(2, ℤ)) * (γ₂ : SL(2, ℤ))⁻¹).property
    rw [Matrix.det_fin_two, h10, h11] at hdet
    linarith
  have hN01 : (N : ℤ) ∣ ((γ₁ : SL(2, ℤ)) * (γ₂ : SL(2, ℤ))⁻¹) 0 1 := by
    rw [CongruenceSubgroup.Gamma_mem] at hmul
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmul.2.1
  rcases hN01 with ⟨k, hk⟩
  refine ⟨k, eq_mul_of_mul_inv_eq ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, h00, hk, h10, h11]

/-- Absolute convergence of `poincareSeries N m w z` for `1 < w.re` (`1 ≤ N`). -/
theorem poincareSeries_summable {N : ℕ} (hN : 1 ≤ N) (m : ℕ) {w : ℂ} (hw : 1 < w.re) (z : ℍ) :
    Summable (poincareCosetTerm N m w z) := by
  let rowMap : Quotient (gammaInfSetoid N) → (Fin 2 → ℤ) := fun q =>
    Quotient.liftOn q (fun γ : CongruenceSubgroup.Gamma N => ![((γ : SL(2, ℤ)) 1 0), ((γ : SL(2, ℤ)) 1 1)])
      (by
        rintro γ₁ γ₂ ⟨k, hk⟩
        have hcoe := congrArg (fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) hk
        simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow] at hcoe
        ext i; fin_cases i
        · change (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
          rw [hcoe]; simp [Matrix.mul_apply, Fin.sum_univ_two]
        · change (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
          rw [hcoe]; simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hinj : Function.Injective rowMap := gammaInfSetoid_bottom_row_injective N
  have hsum_maj : Summable (fun x : Fin 2 → ℤ =>
      (z.im ^ w.re) * (EisensteinSeries.r z * (‖x‖ : ℝ)) ^ (-2 * w.re)) := by
    have hr_pos : 0 < EisensteinSeries.r z := EisensteinSeries.r_pos z
    have hnorm : Summable (fun x : Fin 2 → ℤ => (‖x‖ : ℝ) ^ (-2 * w.re)) := by
      have h2k : 2 < 2 * w.re := by linarith
      simpa [Real.rpow_neg (Nat.cast_nonneg _), one_div] using
        EisensteinSeries.summable_one_div_norm_rpow h2k
    have hpow : (fun x : Fin 2 → ℤ => (z.im ^ w.re) * (EisensteinSeries.r z * (‖x‖ : ℝ)) ^ (-2 * w.re)) =
        fun x => (z.im ^ w.re * (EisensteinSeries.r z) ^ (-2 * w.re)) * (‖x‖ : ℝ) ^ (-2 * w.re) := by
      ext x
      rw [Real.mul_rpow hr_pos.le (by positivity)]
      ring
    rw [hpow]
    exact hnorm.mul_left _
  have hsum_q : Summable (fun q : Quotient (gammaInfSetoid N) =>
      (z.im ^ w.re) * (EisensteinSeries.r z * (‖rowMap q‖ : ℝ)) ^ (-2 * w.re)) :=
    hsum_maj.comp_injective hinj
  refine Summable.of_norm_bounded hsum_q fun q => ?_
  induction q using Quotient.inductionOn with | h γ =>
  dsimp [poincareCosetTerm, rowMap]
  let gz : ℍ := (γ : SL(2, ℤ)) • z
  have hgz_pos : 0 < gz.im := gz.im_pos
  have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / N) * (gz : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * ((m : ℂ) / N) * (gz : ℂ)).re =
        -2 * Real.pi * ((m : ℝ) / N) * gz.im := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        UpperHalfPlane.coe_im]
    rw [hre, Real.exp_le_one_iff]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have : 0 ≤ 2 * Real.pi * ((m : ℝ) / N) * gz.im := by positivity
    linarith
  have hrow_ne : ![((γ : SL(2, ℤ)) 1 0), ((γ : SL(2, ℤ)) 1 1)] ≠ 0 := by
    intro h0
    have hc : (γ : SL(2, ℤ)) 1 0 = 0 := congrFun h0 0
    have hd : (γ : SL(2, ℤ)) 1 1 = 0 := congrFun h0 1
    have hdet := (γ : SL(2, ℤ)).property
    rw [Matrix.det_fin_two, hc, hd] at hdet
    norm_num at hdet
  have hden_lb : EisensteinSeries.r z * (‖![((γ : SL(2, ℤ)) 1 0), ((γ : SL(2, ℤ)) 1 1)]‖ : ℝ) ≤
      ‖(((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℤ)‖ := by
    simpa using EisensteinSeries.r_mul_max_le hrow_ne (z := z)
  have hden_pos : 0 < EisensteinSeries.r z * (‖![((γ : SL(2, ℤ)) 1 0), ((γ : SL(2, ℤ)) 1 1)]‖ : ℝ) := by
    have : 0 < ‖![((γ : SL(2, ℤ)) 1 0), ((γ : SL(2, ℤ)) 1 1)]‖ := norm_pos_iff.mpr hrow_ne
    exact mul_pos (EisensteinSeries.r_pos z) (by exact_mod_cast this)
  have him_eq : gz.im = z.im / ‖(((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℤ)‖ ^ 2 := by
    have h1 := UpperHalfPlane.im_smul_eq_div_normSq (g := ((γ : SL(2, ℤ)) : Matrix.GeneralLinearGroup (Fin 2) ℝ)) z
    simpa [gz, UpperHalfPlane.denom, Complex.normSq_eq_norm_sq, sq] using h1
  have him_le : gz.im ≤ z.im * (EisensteinSeries.r z * (‖![((γ : SL(2, ℤ)) 1 0), ((γ : SL(2, ℤ)) 1 1)]‖ : ℝ)) ^ (-2 : ℝ) := by
    rw [him_eq, Real.rpow_neg (le_of_lt hden_pos), Real.rpow_two, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ z.im_pos.le
    exact inv_anti₀ (pow_pos hden_pos 2) (pow_le_pow_left₀ hden_pos.le hden_lb 2)
  have hpow_le : gz.im ^ w.re ≤
      z.im ^ w.re * (EisensteinSeries.r z * (‖![((γ : SL(2, ℤ)) 1 0), ((γ : SL(2, ℤ)) 1 1)]‖ : ℝ)) ^ (-2 * w.re) := by
    have h1 : gz.im ^ w.re ≤ (z.im * (EisensteinSeries.r z * (‖![((γ : SL(2, ℤ)) 1 0), ((γ : SL(2, ℤ)) 1 1)]‖ : ℝ)) ^ (-2 : ℝ)) ^ w.re :=
      Real.rpow_le_rpow hgz_pos.le him_le (by linarith)
    refine h1.trans_eq ?_
    rw [Real.mul_rpow z.im_pos.le (Real.rpow_nonneg hden_pos.le _), ← Real.rpow_mul hden_pos.le]
  calc
    ‖((gz.im : ℝ) : ℂ) ^ w * Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / N) * (gz : ℂ))‖
        = gz.im ^ w.re * ‖Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / N) * (gz : ℂ))‖ := by
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hgz_pos]
    _ ≤ gz.im ^ w.re * 1 := mul_le_mul_of_nonneg_left hexp_norm (Real.rpow_nonneg hgz_pos.le _)
    _ ≤ _ := by simpa using hpow_le

/-- `Γ(N)`-invariance of the Poincaré series `poincareSeries N m w`. -/
theorem poincareSeries_invariant (N m : ℕ) (w : ℂ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma N) (z : ℍ) :
    poincareSeries N m w (γ • z) = poincareSeries N m w z := by
  let δ : CongruenceSubgroup.Gamma N := ⟨γ, hγ⟩
  let mulRight : Quotient (gammaInfSetoid N) ≃ Quotient (gammaInfSetoid N) :=
    { toFun := Quotient.map (fun α => α * δ) (by
        rintro α₁ α₂ ⟨k, hk⟩
        refine ⟨k, ?_⟩
        change (α₁ : SL(2, ℤ)) * γ = ModularGroup.T ^ ((N : ℤ) * k) * ((α₂ : SL(2, ℤ)) * γ)
        rw [hk, mul_assoc])
      invFun := Quotient.map (fun α => α * δ⁻¹) (by
        rintro α₁ α₂ ⟨k, hk⟩
        refine ⟨k, ?_⟩
        change (α₁ : SL(2, ℤ)) * γ⁻¹ = ModularGroup.T ^ ((N : ℤ) * k) * ((α₂ : SL(2, ℤ)) * γ⁻¹)
        rw [hk, mul_assoc])
      left_inv := fun q => by
        induction q using Quotient.inductionOn with | h α =>
        simp [Quotient.map_mk]
      right_inv := fun q => by
        induction q using Quotient.inductionOn with | h α =>
        simp [Quotient.map_mk] }
  unfold poincareSeries
  trans ∑' q : Quotient (gammaInfSetoid N), poincareCosetTerm N m w z (mulRight q)
  · refine tsum_congr fun q => ?_
    induction q using Quotient.inductionOn with | h α =>
    simp [mulRight, poincareCosetTerm, δ, mul_smul]
  · exact mulRight.tsum_eq (poincareCosetTerm N m w z)

end

end Kontorovich.ApollonianLocalGlobal