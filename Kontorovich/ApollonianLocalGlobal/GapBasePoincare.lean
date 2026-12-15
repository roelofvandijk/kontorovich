module

public import Kontorovich.ApollonianLocalGlobal.GapGroundEnergy
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Neumann Poincaré inequalities on boxes in H³ and connected finite covers
by boxes. Harnack bounds control the variation of the ground-state weight.
These estimates enter `bk_scalar_gap_of_expansion` in GapBaseMain. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set Filter
open scoped BigOperators Classical ContDiff Topology

/-! ### Section 1: General weighted variance, Cauchy–Schwarz, and double-integral identities -/

/-- Weighted Cauchy–Schwarz for nonnegative measurable weights on a set. -/
private theorem setIntegral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) {w a b : α → ℝ}
    (hw : ∀ z ∈ S, 0 ≤ w z)
    (ha : IntegrableOn (fun z => w z * a z ^ 2) S μ)
    (hb : IntegrableOn (fun z => w z * b z ^ 2) S μ)
    (hab : IntegrableOn (fun z => w z * (a z * b z)) S μ) :
    (∫ z in S, w z * (a z * b z) ∂μ) ^ 2 ≤
      (∫ z in S, w z * a z ^ 2 ∂μ) * (∫ z in S, w z * b z ^ 2 ∂μ) := by
  set A := ∫ z in S, w z * a z ^ 2 ∂μ
  set B := ∫ z in S, w z * b z ^ 2 ∂μ
  set C := ∫ z in S, w z * (a z * b z) ∂μ
  have hB_nn : 0 ≤ B := setIntegral_nonneg hS (fun z hz => mul_nonneg (hw z hz) (sq_nonneg _))
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * C + t ^ 2 * B := by
    intro t
    have hnn : 0 ≤ ∫ z in S, w z * (a z - t * b z) ^ 2 ∂μ :=
      setIntegral_nonneg hS (fun z hz => mul_nonneg (hw z hz) (sq_nonneg _))
    have hf : (fun z => w z * (a z - t * b z) ^ 2) =
        fun z => (w z * a z ^ 2 - 2 * t * (w z * (a z * b z))) + t ^ 2 * (w z * b z ^ 2) := by
      funext z; ring
    have hsub : IntegrableOn (fun z => w z * a z ^ 2 - 2 * t * (w z * (a z * b z))) S μ :=
      ha.sub (hab.const_mul (2 * t))
    rw [hf, integral_add hsub (hb.const_mul (t ^ 2)),
      integral_sub ha (hab.const_mul (2 * t)), integral_const_mul, integral_const_mul] at hnn
    exact hnn
  rcases eq_or_lt_of_le hB_nn with hB0 | hBpos
  · by_cases hC : C = 0
    · simp [hC, ← hB0]
    · have h := hquad ((A + 1) / (2 * C))
      rw [← hB0, mul_zero, add_zero] at h
      have hsimp : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by field_simp [hC]
      linarith
  · have h := hquad (C / B)
    have hsimp : -2 * (C / B) * C + (C / B) ^ 2 * B = -(C ^ 2 / B) := by
      field_simp [hBpos.ne']; ring
    have hdiv : C ^ 2 / B ≤ A := by linarith
    exact (div_le_iff₀ hBpos).mp hdiv

/-- Exact quadratic shift identity for a weighted `L²` variance around the weighted mean. -/
theorem weighted_variance_shift {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (_hS : MeasurableSet S) {w u : α → ℝ}
    (hwI : IntegrableOn w S μ)
    (hwu : IntegrableOn (fun z => w z * u z) S μ)
    (hwu2 : IntegrableOn (fun z => w z * u z ^ 2) S μ)
    (hW : 0 < ∫ z in S, w z ∂μ) (c : ℝ) :
    let W := ∫ z in S, w z ∂μ
    let avg := (∫ z in S, w z * u z ∂μ) / W
    (∫ z in S, w z * (u z - c) ^ 2 ∂μ) =
      (∫ z in S, w z * (u z - avg) ^ 2 ∂μ) + W * (c - avg) ^ 2 := by
  intro W avg
  have hWne : W ≠ 0 := ne_of_gt hW
  have hexp : ∀ a : ℝ, (∫ z in S, w z * (u z - a) ^ 2 ∂μ) =
      (∫ z in S, w z * u z ^ 2 ∂μ) - 2 * a * (∫ z in S, w z * u z ∂μ) + a ^ 2 * W := by
    intro a
    have hfun : (fun z => w z * (u z - a) ^ 2) =
        fun z => (w z * u z ^ 2 - 2 * a * (w z * u z)) + a ^ 2 * w z := by
      funext z; ring
    rw [hfun]; erw [integral_add (hwu2.sub (hwu.const_mul (2 * a))) (hwI.const_mul (a ^ 2)),
      integral_sub hwu2 (hwu.const_mul (2 * a)), integral_const_mul, integral_const_mul]
  rw [hexp c, hexp avg]
  have havg : ∫ z in S, w z * u z ∂μ = W * avg := by
    dsimp [avg]; field_simp [hWne]
  rw [havg]
  ring

/-- The weighted mean minimizes the weighted `L²` distance to constants. -/
theorem weighted_variance_le_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) {w u : α → ℝ}
    (hwI : IntegrableOn w S μ)
    (hwu : IntegrableOn (fun z => w z * u z) S μ)
    (hwu2 : IntegrableOn (fun z => w z * u z ^ 2) S μ)
    (hW : 0 < ∫ z in S, w z ∂μ) (c : ℝ) :
    (∫ z in S, w z * (u z - (∫ z in S, w z * u z ∂μ) / (∫ z in S, w z ∂μ)) ^ 2 ∂μ) ≤
      ∫ z in S, w z * (u z - c) ^ 2 ∂μ := by
  rw [weighted_variance_shift hS hwI hwu hwu2 hW c]
  have hnn : 0 ≤ (∫ z in S, w z ∂μ) * (c - (∫ z in S, w z * u z ∂μ) / (∫ z in S, w z ∂μ)) ^ 2 :=
    mul_nonneg hW.le (sq_nonneg _)
  linarith

/-- Unweighted double-integral formula for the variance on a set of finite positive measure. -/
theorem unweighted_variance_eq_double_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (_hS : MeasurableSet S) {u : α → ℝ}
    (hfin : μ S < ⊤) (hpos : 0 < μ.real S)
    (hu : IntegrableOn u S μ) (hu2 : IntegrableOn (fun z => u z ^ 2) S μ) :
    let avg := (∫ z in S, u z ∂μ) / μ.real S
    (∫ z in S, (u z - avg) ^ 2 ∂μ) =
      (1 / (2 * μ.real S)) * ∫ x in S, ∫ y in S, (u x - u y) ^ 2 ∂μ ∂μ := by
  intro avg
  have h1 : IntegrableOn (fun _ : α => (1 : ℝ)) S μ := integrableOn_const hfin.ne
  have hW : (∫ _ in S, (1 : ℝ) ∂μ) = μ.real S := by
    simp [Measure.real]
  have hinner : ∀ x, (∫ y in S, (u x - u y) ^ 2 ∂μ) =
      u x ^ 2 * μ.real S - 2 * u x * (∫ y in S, u y ∂μ) + ∫ y in S, u y ^ 2 ∂μ := by
    intro x
    have hfun : (fun y => (u x - u y) ^ 2) =
        fun y => (u x ^ 2 * (1 : ℝ) - 2 * u x * u y) + u y ^ 2 := by
      funext y; ring
    rw [hfun]; erw [integral_add ((h1.const_mul _).sub (hu.const_mul _)) hu2,
      integral_sub (h1.const_mul _) (hu.const_mul _),
      integral_const_mul, integral_const_mul, hW]
  simp_rw [hinner]
  have houter : (∫ x in S, (u x ^ 2 * μ.real S - 2 * u x * (∫ y in S, u y ∂μ) +
      ∫ y in S, u y ^ 2 ∂μ) ∂μ) =
      2 * μ.real S * (∫ x in S, u x ^ 2 ∂μ) - 2 * (∫ x in S, u x ∂μ) ^ 2 := by
    have hA : IntegrableOn (fun x => u x ^ 2 * μ.real S) S μ := hu2.mul_const _
    have hB : IntegrableOn (fun x => 2 * u x * (∫ y in S, u y ∂μ)) S μ :=
      (hu.const_mul 2).mul_const _
    have hC : IntegrableOn (fun _ : α => ∫ y in S, u y ^ 2 ∂μ) S μ :=
      integrableOn_const hfin.ne
    erw [integral_add (hA.sub hB) hC, integral_sub hA hB,
      integral_mul_const, integral_mul_const, integral_const_mul,
      setIntegral_const, smul_eq_mul]
    ring
  rw [houter]
  have hvar : (∫ z in S, (u z - avg) ^ 2 ∂μ) =
      (∫ z in S, u z ^ 2 ∂μ) - (∫ z in S, u z ∂μ) ^ 2 / μ.real S := by
    have hfun : (fun z => (u z - avg) ^ 2) =
        fun z => (u z ^ 2 - 2 * avg * u z) + avg ^ 2 * (1 : ℝ) := by
      funext z; ring
    rw [hfun]; erw [integral_add (hu2.sub (hu.const_mul _)) (h1.const_mul _),
      integral_sub hu2 (hu.const_mul _), integral_const_mul, integral_const_mul, hW]
    dsimp [avg]
    field_simp [hpos.ne']
    ring
  rw [hvar]
  field_simp [hpos.ne']

/-! ### Section 2: Explicit 1D interval Neumann Poincaré inequality -/

/-- Elementary 1D Cauchy–Schwarz on `[x, y]` for continuous functions. -/
private theorem intervalIntegral_sq_le_mul_integral_sq {x y : ℝ} (hxy : x ≤ y)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc x y)) :
    (∫ t in x..y, g t) ^ 2 ≤ (y - x) * ∫ t in x..y, g t ^ 2 := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have hpos : 0 < y - x := sub_pos.mpr hlt
  have hgI : IntervalIntegrable g volume x y := hg.intervalIntegrable_of_Icc hxy
  have hg2I : IntervalIntegrable (fun t => g t ^ 2) volume x y :=
    (hg.pow 2).intervalIntegrable_of_Icc hxy
  set I := ∫ t in x..y, g t
  set c := I / (y - x)
  have hnonneg : 0 ≤ ∫ t in x..y, (g t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hxy (fun _ _ => sq_nonneg _)
  have hexp : (∫ t in x..y, (g t - c) ^ 2) =
      (∫ t in x..y, g t ^ 2) - 2 * c * I + c ^ 2 * (y - x) := by
    have hfun : (fun t => (g t - c) ^ 2) = fun t => (g t ^ 2 - 2 * c * g t) + c ^ 2 := by
      funext t; ring
    rw [hfun, intervalIntegral.integral_add (hg2I.sub (hgI.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hg2I (hgI.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hexp] at hnonneg
  have hsimp : -2 * c * I + c ^ 2 * (y - x) = -(I ^ 2 / (y - x)) := by
    dsimp [c]; field_simp [hpos.ne']; ring
  have hdiv : I ^ 2 / (y - x) ≤ ∫ t in x..y, g t ^ 2 := by linarith
  rw [mul_comm]
  exact (div_le_iff₀ hpos).mp hdiv

/-- Pointwise oscillation bound on `[a, b]` from the fundamental theorem of calculus. -/
private theorem sub_sq_le_of_hasDerivAt_Icc {a b : ℝ} (_hab : a ≤ b)
    {u u' : ℝ → ℝ} (hderiv : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hu' : ContinuousOn u' (Icc a b)) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (u x - u y) ^ 2 ≤ (b - a) * ∫ t in Icc a b, u' t ^ 2 := by
  have hle : ∀ p q, p ∈ Icc a b → q ∈ Icc a b → p ≤ q →
      (u q - u p) ^ 2 ≤ (b - a) * ∫ t in Icc a b, u' t ^ 2 := by
    intro p q hp hq hpq
    have hsub : Icc p q ⊆ Icc a b := Icc_subset_Icc hp.1 hq.2
    have hu'pq : ContinuousOn u' (Icc p q) := hu'.mono hsub
    have hftc : ∫ t in p..q, u' t = u q - u p :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hderiv t (hsub (by rwa [uIcc_of_le hpq] at ht)))
        (hu'pq.intervalIntegrable_of_Icc hpq)
    have hcs := intervalIntegral_sq_le_mul_integral_sq hpq hu'pq
    rw [hftc] at hcs
    have hint_le : (∫ t in p..q, u' t ^ 2) ≤ ∫ t in Icc a b, u' t ^ 2 := by
      rw [intervalIntegral.integral_of_le hpq,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact setIntegral_mono_set
        (((hu'.pow 2).integrableOn_Icc))
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall hsub)
    have hlen : q - p ≤ b - a := by linarith [hp.1, hq.2]
    have hnn : 0 ≤ ∫ t in Icc a b, u' t ^ 2 :=
      setIntegral_nonneg measurableSet_Icc (fun _ _ => sq_nonneg _)
    calc
      (u q - u p) ^ 2 ≤ (q - p) * ∫ t in p..q, u' t ^ 2 := hcs
      _ ≤ (q - p) * ∫ t in Icc a b, u' t ^ 2 :=
        mul_le_mul_of_nonneg_left hint_le (sub_nonneg.mpr hpq)
      _ ≤ (b - a) * ∫ t in Icc a b, u' t ^ 2 :=
        mul_le_mul_of_nonneg_right hlen hnn
  rcases le_total x y with hxy | hyx
  · rw [show (u x - u y) ^ 2 = (u y - u x) ^ 2 by ring]
    exact hle x y hx hy hxy
  · exact hle y x hy hx hyx

/-- Double-integral oscillation bound on `[a, b]`. -/
private theorem double_integral_sub_sq_Icc_le {a b : ℝ} (hab : a ≤ b)
    {u u' : ℝ → ℝ} (hderiv : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hu' : ContinuousOn u' (Icc a b)) :
    (∫ x in Icc a b, ∫ y in Icc a b, (u x - u y) ^ 2) ≤
      (b - a) ^ 3 * ∫ t in Icc a b, u' t ^ 2 := by
  have hcont : ContinuousOn u (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hvol : (volume.real (Icc a b)) = b - a := by
    rw [Real.volume_real_Icc_of_le hab]
  set E := ∫ t in Icc a b, u' t ^ 2
  have hinner : ∀ x ∈ Icc a b, (∫ y in Icc a b, (u x - u y) ^ 2) ≤ (b - a) ^ 2 * E := by
    intro x hx
    have hint1 : IntegrableOn (fun y => (u x - u y) ^ 2) (Icc a b) :=
      ((continuousOn_const.sub hcont).pow 2).integrableOn_Icc
    have hint2 : IntegrableOn (fun _ : ℝ => (b - a) * E) (Icc a b) :=
      integrableOn_const (measure_Icc_lt_top.ne)
    calc
      (∫ y in Icc a b, (u x - u y) ^ 2)
          ≤ ∫ _ in Icc a b, (b - a) * E :=
        setIntegral_mono_on hint1 hint2 measurableSet_Icc (fun y hy =>
          sub_sq_le_of_hasDerivAt_Icc hab hderiv hu' hx hy)
      _ = (b - a) ^ 2 * E := by
        rw [setIntegral_const, smul_eq_mul, hvol]; ring
  have houter_int : IntegrableOn (fun x => ∫ y in Icc a b, (u x - u y) ^ 2) (Icc a b) := by
    have huI : IntegrableOn u (Icc a b) := hcont.integrableOn_Icc
    have hu2I : IntegrableOn (fun y => u y ^ 2) (Icc a b) := (hcont.pow 2).integrableOn_Icc
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc a b) :=
      integrableOn_const measure_Icc_lt_top.ne
    have hEq : ∀ x, (∫ y in Icc a b, (u x - u y) ^ 2) =
        u x ^ 2 * (b - a) - 2 * u x * (∫ y in Icc a b, u y) + ∫ y in Icc a b, u y ^ 2 := by
      intro x
      have hfun : (fun y => (u x - u y) ^ 2) =
          fun y => (u x ^ 2 * (1 : ℝ) - 2 * u x * u y) + u y ^ 2 := by
        funext y; ring
      have hsub : IntegrableOn (fun y => u x ^ 2 * (1 : ℝ) - 2 * u x * u y) (Icc a b) :=
        (h1.const_mul (u x ^ 2)).sub (huI.const_mul (2 * u x))
      rw [hfun, integral_add hsub hu2I,
        integral_sub (h1.const_mul (u x ^ 2)) (huI.const_mul (2 * u x)),
        integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, hvol]
      ring
    simp_rw [hEq]
    exact ((hu2I.mul_const _).sub ((huI.const_mul 2).mul_const _)).add
      (integrableOn_const measure_Icc_lt_top.ne)
  calc
    (∫ x in Icc a b, ∫ y in Icc a b, (u x - u y) ^ 2)
        ≤ ∫ _ in Icc a b, (b - a) ^ 2 * E :=
      setIntegral_mono_on houter_int (integrableOn_const measure_Icc_lt_top.ne)
        measurableSet_Icc hinner
    _ = (b - a) ^ 3 * E := by
      rw [setIntegral_const, smul_eq_mul, hvol]; ring

/-- Explicit 1D Neumann Poincaré inequality on `[a, b]` with constant `(b - a)^2 / 2`. -/
theorem poincare_1d_Icc {a b : ℝ} (hab : a < b)
    {u u' : ℝ → ℝ} (hderiv : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hu' : ContinuousOn u' (Icc a b)) :
    (∫ x in Icc a b, (u x - (∫ t in Icc a b, u t) / (b - a)) ^ 2) ≤
      ((b - a) ^ 2 / 2) * ∫ t in Icc a b, u' t ^ 2 := by
  have hcont : ContinuousOn u (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hvol : volume.real (Icc a b) = b - a := Real.volume_real_Icc_of_le hab.le
  have hpos : 0 < volume.real (Icc a b) := by rw [hvol]; linarith
  have hvar := unweighted_variance_eq_double_integral measurableSet_Icc
    measure_Icc_lt_top hpos hcont.integrableOn_Icc (hcont.pow 2).integrableOn_Icc
  dsimp only at hvar
  rw [hvol] at hvar
  rw [hvar]
  have hdbl := double_integral_sub_sq_Icc_le hab.le hderiv hu'
  have hfac : 0 ≤ 1 / (2 * (b - a)) := by positivity
  calc
    1 / (2 * (b - a)) * (∫ x in Icc a b, ∫ y in Icc a b, (u x - u y) ^ 2)
        ≤ 1 / (2 * (b - a)) * ((b - a) ^ 3 * ∫ t in Icc a b, u' t ^ 2) :=
      mul_le_mul_of_nonneg_left hdbl hfac
    _ = ((b - a) ^ 2 / 2) * ∫ t in Icc a b, u' t ^ 2 := by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      field_simp [hne]

/-- Explicit 1D Neumann Poincaré inequality stated directly with `deriv u`. -/
theorem poincare_1d_Icc_deriv {a b : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ u t)
    (hderiv_cont : ContinuousOn (deriv u) (Icc a b)) :
    (∫ x in Icc a b, (u x - (∫ t in Icc a b, u t) / (b - a)) ^ 2) ≤
      ((b - a) ^ 2 / 2) * ∫ t in Icc a b, deriv u t ^ 2 :=
  poincare_1d_Icc hab (fun t ht => (hdiff t ht).hasDerivAt) hderiv_cont

/-! ### Section 3: 3D axis-aligned boxes in `BKH3Coordinates` and box Poincaré inequalities -/

/-- A closed 3D coordinate box `[a₁, b₁] × [a₂, b₂] × [a₃, b₃]` strictly inside `bkH3`. -/
structure BKH3Box where
  a₁ : ℝ
  b₁ : ℝ
  a₂ : ℝ
  b₂ : ℝ
  a₃ : ℝ
  b₃ : ℝ
  h₁ : a₁ < b₁
  h₂ : a₂ < b₂
  h₃ : a₃ < b₃
  hpos : 0 < a₃

namespace BKH3Box

def toSet (B : BKH3Box) : Set BKH3Coordinates :=
  {z | z.1.re ∈ Icc B.a₁ B.b₁ ∧ z.1.im ∈ Icc B.a₂ B.b₂ ∧ z.2 ∈ Icc B.a₃ B.b₃}

def len₁ (B : BKH3Box) : ℝ := B.b₁ - B.a₁
def len₂ (B : BKH3Box) : ℝ := B.b₂ - B.a₂
def len₃ (B : BKH3Box) : ℝ := B.b₃ - B.a₃
def vol (B : BKH3Box) : ℝ := B.len₁ * B.len₂ * B.len₃
def diamSq (B : BKH3Box) : ℝ := B.len₁ ^ 2 + B.len₂ ^ 2 + B.len₃ ^ 2

theorem len₁_pos (B : BKH3Box) : 0 < B.len₁ := sub_pos.mpr B.h₁
theorem len₂_pos (B : BKH3Box) : 0 < B.len₂ := sub_pos.mpr B.h₂
theorem len₃_pos (B : BKH3Box) : 0 < B.len₃ := sub_pos.mpr B.h₃
theorem vol_pos (B : BKH3Box) : 0 < B.vol :=
  mul_pos (mul_pos B.len₁_pos B.len₂_pos) B.len₃_pos
theorem diamSq_pos (B : BKH3Box) : 0 < B.diamSq := by
  unfold diamSq
  have h1 := sq_pos_of_pos B.len₁_pos
  have h2 := sq_nonneg B.len₂
  have h3 := sq_nonneg B.len₃
  linarith

theorem b₃_pos (B : BKH3Box) : 0 < B.b₃ := lt_trans B.hpos B.h₃

theorem subset_bkH3 (B : BKH3Box) : B.toSet ⊆ bkH3 :=
  fun _ hz => lt_of_lt_of_le B.hpos hz.2.2.1

theorem nonempty (B : BKH3Box) : B.toSet.Nonempty :=
  ⟨(⟨B.a₁, B.a₂⟩, B.a₃), ⟨left_mem_Icc.mpr B.h₁.le, left_mem_Icc.mpr B.h₂.le,
    left_mem_Icc.mpr B.h₃.le⟩⟩

def coordProdSet (B : BKH3Box) : Set ((ℝ × ℝ) × ℝ) :=
  (Icc B.a₁ B.b₁ ×ˢ Icc B.a₂ B.b₂) ×ˢ Icc B.a₃ B.b₃

theorem isCompact (B : BKH3Box) : IsCompact B.toSet := by
  let e : BKH3Coordinates ≃ₜ (ℝ × ℝ) × ℝ :=
    Complex.equivRealProdCLM.toHomeomorph.prodCongr (Homeomorph.refl ℝ)
  have hpre : B.toSet = e ⁻¹' B.coordProdSet := by
    ext z
    simp [e, toSet, coordProdSet, Prod.le_def, and_assoc]
    tauto
  rw [hpre]
  exact e.isCompact_preimage.mpr ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)

theorem measurableSet (B : BKH3Box) : MeasurableSet B.toSet :=
  B.isCompact.measurableSet

/-- Explicit weighted hyperbolic Poincaré constant on a single box `B` with ground-state bounds
`0 < m_φ ≤ φ ≤ M_φ`. -/
def weightedPoincareConst (B : BKH3Box) (m_φ M_φ : ℝ) : ℝ :=
  (3 / 2) * (M_φ / m_φ) ^ 2 * (B.b₃ / B.a₃ ^ 3) * B.diamSq

theorem weightedPoincareConst_pos (B : BKH3Box) {m_φ M_φ : ℝ} (hm : 0 < m_φ) (hM : 0 < M_φ) :
    0 < B.weightedPoincareConst m_φ M_φ := by
  unfold weightedPoincareConst
  have h1 : 0 < B.b₃ := B.b₃_pos
  have h2 : 0 < B.a₃ := B.hpos
  have h3 : 0 < B.diamSq := B.diamSq_pos
  positivity

end BKH3Box

/-- Volume-preserving measurable equivalence `BKH3Coordinates ≃ᵐ (ℝ × ℝ) × ℝ`. -/
def bkH3CoordEquiv : BKH3Coordinates ≃ᵐ (ℝ × ℝ) × ℝ :=
  Complex.measurableEquivRealProd.prodCongr (MeasurableEquiv.refl ℝ)

private theorem bkH3CoordEquiv_measurePreserving :
    MeasurePreserving bkH3CoordEquiv volume volume := by
  change MeasurePreserving (Complex.measurableEquivRealProd.prodCongr (MeasurableEquiv.refl ℝ))
    (volume.prod volume) (volume.prod volume)
  exact Complex.volume_preserving_equiv_real_prod.prod (MeasurePreserving.id volume)

private theorem bkH3Box_preimage (B : BKH3Box) :
    bkH3CoordEquiv ⁻¹' B.coordProdSet = B.toSet := by
  ext z
  simp [bkH3CoordEquiv, BKH3Box.toSet, BKH3Box.coordProdSet, Prod.le_def, and_assoc]
  tauto

private theorem complex_mk_continuous : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := by
  have h : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) = Complex.equivRealProdCLM.symm := by
    funext p; apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  rw [h]
  exact Complex.equivRealProdCLM.symm.continuous

private theorem continuousOn_fin3_sum {X : Type*} [TopologicalSpace X] {S : Set X}
    {f : Fin 3 → X → ℝ} (hf : ∀ j, ContinuousOn (f j) S) :
    ContinuousOn (fun z => ∑ j : Fin 3, f j z) S := by
  have h : (fun z => ∑ j : Fin 3, f j z) = fun z => f 0 z + f 1 z + f 2 z := by
    funext z; exact Fin.sum_univ_three _
  rw [h]
  exact ((hf 0).add (hf 1)).add (hf 2)

private theorem bkH3Box_integrableOn_coord (B : BKH3Box) {F : BKH3Coordinates → ℝ}
    (hF : IntegrableOn F B.toSet) :
    IntegrableOn (fun p : (ℝ × ℝ) × ℝ => F (bkH3CoordEquiv.symm p)) B.coordProdSet := by
  have hiff := bkH3CoordEquiv_measurePreserving.integrableOn_comp_preimage
    bkH3CoordEquiv.measurableEmbedding (f := fun p => F (bkH3CoordEquiv.symm p)) (s := B.coordProdSet)
  rw [bkH3Box_preimage] at hiff
  have hcomp : (fun z => F (bkH3CoordEquiv.symm (bkH3CoordEquiv z))) = F := by
    funext z; simp
  exact hiff.mp (by simpa [Function.comp_def, hcomp] using hF)

/-- Fubini reduction in `(x₁, x₂, x₃)` order over a 3D box in `BKH3Coordinates`. -/
private theorem bkH3_setIntegral_box (B : BKH3Box) {F : BKH3Coordinates → ℝ}
    (hF : IntegrableOn F B.toSet) :
    (∫ z in B.toSet, F z) =
      ∫ x₁ in Icc B.a₁ B.b₁, ∫ x₂ in Icc B.a₂ B.b₂, ∫ x₃ in Icc B.a₃ B.b₃,
        F (⟨x₁, x₂⟩, x₃) := by
  let G : (ℝ × ℝ) × ℝ → ℝ := fun p => F (bkH3CoordEquiv.symm p)
  have hcomp : ∀ z, G (bkH3CoordEquiv z) = F z := fun z => by simp [G]
  have hmp := bkH3CoordEquiv_measurePreserving.setIntegral_preimage_emb
    bkH3CoordEquiv.measurableEmbedding G B.coordProdSet
  simp_rw [hcomp, bkH3Box_preimage] at hmp
  rw [hmp]
  have hGint : IntegrableOn G B.coordProdSet := bkH3Box_integrableOn_coord B hF
  rw [BKH3Box.coordProdSet, Measure.volume_eq_prod, setIntegral_prod G hGint]
  have hG2 : IntegrableOn (fun q : ℝ × ℝ => ∫ x₃ in Icc B.a₃ B.b₃, G (q, x₃))
      (Icc B.a₁ B.b₁ ×ˢ Icc B.a₂ B.b₂) := by
    have hprod : Integrable G ((volume.restrict (Icc B.a₁ B.b₁ ×ˢ Icc B.a₂ B.b₂)).prod
        (volume.restrict (Icc B.a₃ B.b₃))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hprod.integral_prod_left
  rw [Measure.volume_eq_prod, setIntegral_prod _ hG2]
  rfl

/-- Euclidean volume of a 3D box in `BKH3Coordinates`. -/
private theorem bkH3Box_volume_real (B : BKH3Box) : volume.real B.toSet = B.vol := by
  have h1 := bkH3_setIntegral_box B (integrableOn_const B.isCompact.measure_lt_top.ne : IntegrableOn (fun _ => (1 : ℝ)) B.toSet)
  rw [setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [h1]
  simp only [setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le B.h₁.le, Real.volume_real_Icc_of_le B.h₂.le,
    Real.volume_real_Icc_of_le B.h₃.le, BKH3Box.vol, BKH3Box.len₁, BKH3Box.len₂, BKH3Box.len₃]
  ring

private theorem bkH3Box_volume_lt_top (B : BKH3Box) : volume B.toSet < ⊤ :=
  B.isCompact.measure_lt_top

/-- Coordinate derivatives along the three axes match `bkH3Partial`. -/
private theorem hasDerivAt_bkH3_slice_0 {u : BKH3Coordinates → ℝ}
    {x₁ x₂ x₃ : ℝ} (hd : DifferentiableAt ℝ u (⟨x₁, x₂⟩, x₃)) :
    HasDerivAt (fun t => u (⟨t, x₂⟩, x₃)) (bkH3Partial 0 u (⟨x₁, x₂⟩, x₃)) x₁ := by
  have hline : HasDerivAt (fun t : ℝ => ((⟨t, x₂⟩ : ℂ), x₃)) (bkH3Basis 0) x₁ := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (x₂ : ℂ) * Complex.I) (1 : ℂ) x₁ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x₁)).add_const ((x₂ : ℂ) * Complex.I)
    have heq : (fun t : ℝ => ((⟨t, x₂⟩ : ℂ), x₃)) =
        fun t : ℝ => ((t : ℂ) + (x₂ : ℂ) * Complex.I, x₃) := by
      funext t; exact Prod.ext (by apply Complex.ext <;> simp) rfl
    rw [heq]
    simpa [bkH3Basis] using h1.prodMk (hasDerivAt_const x₁ x₃)
  exact hd.hasFDerivAt.comp_hasDerivAt x₁ hline

private theorem hasDerivAt_bkH3_slice_1 {u : BKH3Coordinates → ℝ}
    {x₁ x₂ x₃ : ℝ} (hd : DifferentiableAt ℝ u (⟨x₁, x₂⟩, x₃)) :
    HasDerivAt (fun t => u (⟨x₁, t⟩, x₃)) (bkH3Partial 1 u (⟨x₁, x₂⟩, x₃)) x₂ := by
  have hline : HasDerivAt (fun t : ℝ => ((⟨x₁, t⟩ : ℂ), x₃)) (bkH3Basis 1) x₂ := by
    have h1 : HasDerivAt (fun t : ℝ => (x₁ : ℂ) + (t : ℂ) * Complex.I) Complex.I x₂ := by
      have hm := (Complex.ofRealCLM.hasDerivAt (x := x₂)).mul_const Complex.I
      simpa using hm.const_add (x₁ : ℂ)
    have heq : (fun t : ℝ => ((⟨x₁, t⟩ : ℂ), x₃)) =
        fun t : ℝ => ((x₁ : ℂ) + (t : ℂ) * Complex.I, x₃) := by
      funext t; exact Prod.ext (by apply Complex.ext <;> simp) rfl
    rw [heq]
    simpa [bkH3Basis] using h1.prodMk (hasDerivAt_const x₂ x₃)
  exact hd.hasFDerivAt.comp_hasDerivAt x₂ hline

private theorem hasDerivAt_bkH3_slice_2 {u : BKH3Coordinates → ℝ}
    {x₁ x₂ x₃ : ℝ} (hd : DifferentiableAt ℝ u (⟨x₁, x₂⟩, x₃)) :
    HasDerivAt (fun t => u (⟨x₁, x₂⟩, t)) (bkH3Partial 2 u (⟨x₁, x₂⟩, x₃)) x₃ := by
  have hline : HasDerivAt (fun t : ℝ => ((⟨x₁, x₂⟩ : ℂ), t)) (bkH3Basis 2) x₃ := by
    simpa [bkH3Basis] using (hasDerivAt_const x₃ (⟨x₁, x₂⟩ : ℂ)).prodMk (hasDerivAt_id x₃)
  exact hd.hasFDerivAt.comp_hasDerivAt x₃ hline

private theorem bkH3_contDiffOn_one_partial {u : BKH3Coordinates → ℝ} (j : Fin 3)
    (hu : ContDiffOn ℝ 1 u bkH3) : ContinuousOn (bkH3Partial j u) bkH3 := by
  have hfd : ContinuousOn (fderiv ℝ u) bkH3 :=
    hu.continuousOn_fderiv_of_isOpen bkH3_isOpen le_rfl
  exact hfd.clm_apply continuousOn_const

/-- Fubini reduction in `(x₃, x₁, x₂)` order over a 3D box in `BKH3Coordinates`. -/
private theorem bkH3_setIntegral_box_312 (B : BKH3Box) {F : BKH3Coordinates → ℝ}
    (hF : IntegrableOn F B.toSet) :
    (∫ z in B.toSet, F z) =
      ∫ x₃ in Icc B.a₃ B.b₃, ∫ x₁ in Icc B.a₁ B.b₁, ∫ x₂ in Icc B.a₂ B.b₂,
        F (⟨x₁, x₂⟩, x₃) := by
  let G : (ℝ × ℝ) × ℝ → ℝ := fun p => F (bkH3CoordEquiv.symm p)
  have hcomp : ∀ z, G (bkH3CoordEquiv z) = F z := fun z => by simp [G]
  have hmp := bkH3CoordEquiv_measurePreserving.setIntegral_preimage_emb
    bkH3CoordEquiv.measurableEmbedding G B.coordProdSet
  simp_rw [hcomp, bkH3Box_preimage] at hmp
  rw [hmp]
  have hGint : IntegrableOn G B.coordProdSet := bkH3Box_integrableOn_coord B hF
  have hprod : Integrable G ((volume.restrict (Icc B.a₁ B.b₁ ×ˢ Icc B.a₂ B.b₂)).prod
      (volume.restrict (Icc B.a₃ B.b₃))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [BKH3Box.coordProdSet, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm G hprod]
  refine integral_congr_ae ?_
  filter_upwards [hprod.prod_left_ae] with x₃ hx₃
  rw [Measure.volume_eq_prod, setIntegral_prod _ hx₃]
  rfl

/-- Fubini reduction in `(x₃, x₂, x₁)` order over a 3D box in `BKH3Coordinates`. -/
private theorem bkH3_setIntegral_box_321 (B : BKH3Box) {F : BKH3Coordinates → ℝ}
    (hF : IntegrableOn F B.toSet) :
    (∫ z in B.toSet, F z) =
      ∫ x₃ in Icc B.a₃ B.b₃, ∫ x₂ in Icc B.a₂ B.b₂, ∫ x₁ in Icc B.a₁ B.b₁,
        F (⟨x₁, x₂⟩, x₃) := by
  let G : (ℝ × ℝ) × ℝ → ℝ := fun p => F (bkH3CoordEquiv.symm p)
  have hcomp : ∀ z, G (bkH3CoordEquiv z) = F z := fun z => by simp [G]
  have hmp := bkH3CoordEquiv_measurePreserving.setIntegral_preimage_emb
    bkH3CoordEquiv.measurableEmbedding G B.coordProdSet
  simp_rw [hcomp, bkH3Box_preimage] at hmp
  rw [hmp]
  have hGint : IntegrableOn G B.coordProdSet := bkH3Box_integrableOn_coord B hF
  have hprod : Integrable G ((volume.restrict (Icc B.a₁ B.b₁ ×ˢ Icc B.a₂ B.b₂)).prod
      (volume.restrict (Icc B.a₃ B.b₃))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [BKH3Box.coordProdSet, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm G hprod]
  refine integral_congr_ae ?_
  filter_upwards [hprod.prod_left_ae] with x₃ hx₃
  have hx₃' : Integrable (fun q => G (q, x₃))
      ((volume.restrict (Icc B.a₁ B.b₁)).prod (volume.restrict (Icc B.a₂ B.b₂))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hx₃']
  rfl

/-- Double-integral bound along axis 0 on a 3D box. -/
private theorem box_double_integral_axis0 (B : BKH3Box) {u : BKH3Coordinates → ℝ}
    (hu : ContDiffOn ℝ 1 u bkH3) :
    (∫ z in B.toSet, ∫ w in B.toSet, (u z - u (⟨w.1.re, z.1.im⟩, z.2)) ^ 2) ≤
      B.vol * B.len₁ ^ 2 * ∫ z in B.toSet, bkH3Partial 0 u z ^ 2 := by
  have huC : ContinuousOn u B.toSet := hu.continuousOn.mono B.subset_bkH3
  have hP0 : ContinuousOn (bkH3Partial 0 u) B.toSet :=
    (bkH3_contDiffOn_one_partial 0 hu).mono B.subset_bkH3
  have hdiff : ∀ z ∈ B.toSet, DifferentiableAt ℝ u z := fun z hz =>
    (hu.differentiableOn one_ne_zero z (B.subset_bkH3 hz)).differentiableAt
      (bkH3_isOpen.mem_nhds (B.subset_bkH3 hz))
  let R : BKH3Coordinates → ℝ := fun z =>
    B.vol * B.len₁ * ∫ t in Icc B.a₁ B.b₁, bkH3Partial 0 u (⟨t, z.1.im⟩, z.2) ^ 2
  have hinner : ∀ z ∈ B.toSet,
      (∫ w in B.toSet, (u z - u (⟨w.1.re, z.1.im⟩, z.2)) ^ 2) ≤ R z := by
    intro z hz
    have hmap : ContinuousOn (fun w : BKH3Coordinates => ((⟨w.1.re, z.1.im⟩ : ℂ), z.2)) B.toSet :=
      ((complex_mk_continuous.comp
        ((Complex.continuous_re.comp continuous_fst).prodMk continuous_const)).prodMk
        continuous_const).continuousOn
    have hI1 : IntegrableOn (fun w => (u z - u (⟨w.1.re, z.1.im⟩, z.2)) ^ 2) B.toSet :=
      ((continuousOn_const.sub (huC.comp hmap (fun w hw => ⟨hw.1, hz.2.1, hz.2.2⟩))).pow 2).integrableOn_compact B.isCompact
    have hpt : ∀ w ∈ B.toSet, (u z - u (⟨w.1.re, z.1.im⟩, z.2)) ^ 2 ≤
        B.len₁ * ∫ t in Icc B.a₁ B.b₁, bkH3Partial 0 u (⟨t, z.1.im⟩, z.2) ^ 2 := by
      intro w hw
      simpa [BKH3Box.len₁] using sub_sq_le_of_hasDerivAt_Icc B.h₁.le
        (fun t ht => hasDerivAt_bkH3_slice_0 (hdiff _ ⟨ht, hz.2.1, hz.2.2⟩))
        (hP0.comp ((complex_mk_continuous.comp (continuous_id.prodMk continuous_const)).prodMk
          continuous_const).continuousOn (fun t ht => ⟨ht, hz.2.1, hz.2.2⟩))
        hz.1 hw.1
    calc
      (∫ w in B.toSet, (u z - u (⟨w.1.re, z.1.im⟩, z.2)) ^ 2)
          ≤ ∫ _ in B.toSet, B.len₁ * ∫ t in Icc B.a₁ B.b₁, bkH3Partial 0 u (⟨t, z.1.im⟩, z.2) ^ 2 :=
        setIntegral_mono_on hI1 (integrableOn_const (bkH3Box_volume_lt_top B).ne)
          B.measurableSet hpt
      _ = R z := by
        rw [setIntegral_const, smul_eq_mul, bkH3Box_volume_real]; dsimp [R]; ring
  have hLHS_I : IntegrableOn (fun z => ∫ w in B.toSet, (u z - u (⟨w.1.re, z.1.im⟩, z.2)) ^ 2) B.toSet := by
    have hm1 : ContinuousOn (fun p : BKH3Coordinates × BKH3Coordinates =>
        ((⟨p.2.1.re, p.1.1.im⟩ : ℂ), p.1.2)) (B.toSet ×ˢ B.toSet) :=
      ((complex_mk_continuous.comp
        ((Complex.continuous_re.comp (continuous_fst.comp continuous_snd)).prodMk
          (Complex.continuous_im.comp (continuous_fst.comp continuous_fst)))).prodMk
        (continuous_snd.comp continuous_fst)).continuousOn
    have hjoint : IntegrableOn (fun p : BKH3Coordinates × BKH3Coordinates =>
        (u p.1 - u (⟨p.2.1.re, p.1.1.im⟩, p.1.2)) ^ 2) (B.toSet ×ˢ B.toSet) :=
      (((huC.comp continuousOn_fst (fun p (hp : p ∈ B.toSet ×ˢ B.toSet) => hp.1)).sub
        (huC.comp hm1 (fun p hp => ⟨hp.2.1, hp.1.2.1, hp.1.2.2⟩))).pow 2).integrableOn_compact
        (B.isCompact.prod B.isCompact)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hjoint
    exact hjoint.integral_prod_left
  have hR_I : IntegrableOn R B.toSet := by
    have hmR : ContinuousOn (fun p : BKH3Coordinates × ℝ => ((⟨p.2, p.1.1.im⟩ : ℂ), p.1.2))
        (B.toSet ×ˢ Icc B.a₁ B.b₁) :=
      ((complex_mk_continuous.comp
        (continuous_snd.prodMk (Complex.continuous_im.comp (continuous_fst.comp continuous_fst)))).prodMk
        (continuous_snd.comp continuous_fst)).continuousOn
    have hjoint : IntegrableOn (fun p : BKH3Coordinates × ℝ =>
        bkH3Partial 0 u (⟨p.2, p.1.1.im⟩, p.1.2) ^ 2) (B.toSet ×ˢ Icc B.a₁ B.b₁) :=
      ((hP0.comp hmR (fun p hp => ⟨hp.2, hp.1.2.1, hp.1.2.2⟩)).pow 2).integrableOn_compact
        (B.isCompact.prod isCompact_Icc)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hjoint
    exact hjoint.integral_prod_left.const_mul (B.vol * B.len₁)
  have hR_eval : (∫ z in B.toSet, R z) = B.vol * B.len₁ ^ 2 * ∫ z in B.toSet, bkH3Partial 0 u z ^ 2 := by
    have hP0sq : IntegrableOn (fun z => bkH3Partial 0 u z ^ 2) B.toSet :=
      (hP0.pow 2).integrableOn_compact B.isCompact
    rw [bkH3_setIntegral_box_321 B hR_I, bkH3_setIntegral_box_321 B hP0sq]
    dsimp [R]
    simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le B.h₁.le,
      integral_const_mul, BKH3Box.len₁]
    ring
  calc
    (∫ z in B.toSet, ∫ w in B.toSet, (u z - u (⟨w.1.re, z.1.im⟩, z.2)) ^ 2)
        ≤ ∫ z in B.toSet, R z := setIntegral_mono_on hLHS_I hR_I B.measurableSet hinner
    _ = B.vol * B.len₁ ^ 2 * ∫ z in B.toSet, bkH3Partial 0 u z ^ 2 := hR_eval

/-- Double-integral bound along axis 1 on a 3D box. -/
private theorem box_double_integral_axis1 (B : BKH3Box) {u : BKH3Coordinates → ℝ}
    (hu : ContDiffOn ℝ 1 u bkH3) :
    (∫ z in B.toSet, ∫ w in B.toSet,
        (u (⟨w.1.re, z.1.im⟩, z.2) - u (⟨w.1.re, w.1.im⟩, z.2)) ^ 2) ≤
      B.vol * B.len₂ ^ 2 * ∫ z in B.toSet, bkH3Partial 1 u z ^ 2 := by
  have huC : ContinuousOn u B.toSet := hu.continuousOn.mono B.subset_bkH3
  have hP1 : ContinuousOn (bkH3Partial 1 u) B.toSet :=
    (bkH3_contDiffOn_one_partial 1 hu).mono B.subset_bkH3
  have hdiff : ∀ z ∈ B.toSet, DifferentiableAt ℝ u z := fun z hz =>
    (hu.differentiableOn one_ne_zero z (B.subset_bkH3 hz)).differentiableAt
      (bkH3_isOpen.mem_nhds (B.subset_bkH3 hz))
  let Q : BKH3Coordinates → BKH3Coordinates → ℝ := fun z w =>
    B.len₂ * ∫ t in Icc B.a₂ B.b₂, bkH3Partial 1 u (⟨w.1.re, t⟩, z.2) ^ 2
  have hQ_int : ∀ z ∈ B.toSet, IntegrableOn (Q z) B.toSet := fun z hz => by
    have hm : ContinuousOn (fun p : BKH3Coordinates × ℝ => ((⟨p.1.1.re, p.2⟩ : ℂ), z.2))
        (B.toSet ×ˢ Icc B.a₂ B.b₂) :=
      ((complex_mk_continuous.comp
        ((Complex.continuous_re.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)).prodMk
        continuous_const).continuousOn
    have hjoint : IntegrableOn (fun p : BKH3Coordinates × ℝ =>
        bkH3Partial 1 u (⟨p.1.1.re, p.2⟩, z.2) ^ 2) (B.toSet ×ˢ Icc B.a₂ B.b₂) :=
      ((hP1.comp hm (fun p hp => ⟨hp.1.1, hp.2, hz.2.2⟩)).pow 2).integrableOn_compact
        (B.isCompact.prod isCompact_Icc)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hjoint
    exact hjoint.integral_prod_left.const_mul B.len₂
  let R : BKH3Coordinates → ℝ := fun z =>
    B.len₂ ^ 2 * B.len₃ * ∫ y₁ in Icc B.a₁ B.b₁, ∫ t in Icc B.a₂ B.b₂,
      bkH3Partial 1 u (⟨y₁, t⟩, z.2) ^ 2
  have hinner : ∀ z ∈ B.toSet,
      (∫ w in B.toSet, (u (⟨w.1.re, z.1.im⟩, z.2) - u (⟨w.1.re, w.1.im⟩, z.2)) ^ 2) ≤ R z := by
    intro z hz
    have hm1 : ContinuousOn (fun w : BKH3Coordinates => ((⟨w.1.re, z.1.im⟩ : ℂ), z.2)) B.toSet :=
      ((complex_mk_continuous.comp
        ((Complex.continuous_re.comp continuous_fst).prodMk continuous_const)).prodMk
        continuous_const).continuousOn
    have hm2 : ContinuousOn (fun w : BKH3Coordinates => ((⟨w.1.re, w.1.im⟩ : ℂ), z.2)) B.toSet :=
      ((complex_mk_continuous.comp
        ((Complex.continuous_re.comp continuous_fst).prodMk
          (Complex.continuous_im.comp continuous_fst))).prodMk
        continuous_const).continuousOn
    have hI1 : IntegrableOn (fun w =>
        (u (⟨w.1.re, z.1.im⟩, z.2) - u (⟨w.1.re, w.1.im⟩, z.2)) ^ 2) B.toSet :=
      (((huC.comp hm1 (fun w hw => ⟨hw.1, hz.2.1, hz.2.2⟩)).sub
        (huC.comp hm2 (fun w hw => ⟨hw.1, hw.2.1, hz.2.2⟩))).pow 2).integrableOn_compact B.isCompact
    have hpt : ∀ w ∈ B.toSet,
        (u (⟨w.1.re, z.1.im⟩, z.2) - u (⟨w.1.re, w.1.im⟩, z.2)) ^ 2 ≤ Q z w := by
      intro w hw
      simpa [Q, BKH3Box.len₂] using sub_sq_le_of_hasDerivAt_Icc B.h₂.le
        (fun t ht => hasDerivAt_bkH3_slice_1 (hdiff _ ⟨hw.1, ht, hz.2.2⟩))
        (hP1.comp ((complex_mk_continuous.comp (continuous_const.prodMk continuous_id)).prodMk
          continuous_const).continuousOn (fun t ht => ⟨hw.1, ht, hz.2.2⟩))
        hz.2.1 hw.2.1
    have hQ_eval : (∫ w in B.toSet, Q z w) = R z := by
      rw [bkH3_setIntegral_box B (hQ_int z hz)]
      dsimp [Q, R]
      simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le B.h₂.le,
        Real.volume_real_Icc_of_le B.h₃.le, integral_const_mul, BKH3Box.len₂, BKH3Box.len₃]
      ring
    exact (setIntegral_mono_on hI1 (hQ_int z hz) B.measurableSet hpt).trans_eq hQ_eval
  have hLHS_I : IntegrableOn (fun z => ∫ w in B.toSet,
      (u (⟨w.1.re, z.1.im⟩, z.2) - u (⟨w.1.re, w.1.im⟩, z.2)) ^ 2) B.toSet := by
    have hm1 : ContinuousOn (fun p : BKH3Coordinates × BKH3Coordinates =>
        ((⟨p.2.1.re, p.1.1.im⟩ : ℂ), p.1.2)) (B.toSet ×ˢ B.toSet) :=
      ((complex_mk_continuous.comp
        ((Complex.continuous_re.comp (continuous_fst.comp continuous_snd)).prodMk
          (Complex.continuous_im.comp (continuous_fst.comp continuous_fst)))).prodMk
        (continuous_snd.comp continuous_fst)).continuousOn
    have hm2 : ContinuousOn (fun p : BKH3Coordinates × BKH3Coordinates =>
        ((⟨p.2.1.re, p.2.1.im⟩ : ℂ), p.1.2)) (B.toSet ×ˢ B.toSet) :=
      ((complex_mk_continuous.comp
        ((Complex.continuous_re.comp (continuous_fst.comp continuous_snd)).prodMk
          (Complex.continuous_im.comp (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_snd.comp continuous_fst)).continuousOn
    have hjoint : IntegrableOn (fun p : BKH3Coordinates × BKH3Coordinates =>
        (u (⟨p.2.1.re, p.1.1.im⟩, p.1.2) - u (⟨p.2.1.re, p.2.1.im⟩, p.1.2)) ^ 2)
        (B.toSet ×ˢ B.toSet) :=
      (((huC.comp hm1 (fun p hp => ⟨hp.2.1, hp.1.2.1, hp.1.2.2⟩)).sub
        (huC.comp hm2 (fun p hp => ⟨hp.2.1, hp.2.2.1, hp.1.2.2⟩))).pow 2).integrableOn_compact
        (B.isCompact.prod B.isCompact)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hjoint
    exact hjoint.integral_prod_left
  have hR_I : IntegrableOn R B.toSet := by
    have hmR : ContinuousOn (fun p : BKH3Coordinates × (ℝ × ℝ) => ((⟨p.2.1, p.2.2⟩ : ℂ), p.1.2))
        (B.toSet ×ˢ (Icc B.a₁ B.b₁ ×ˢ Icc B.a₂ B.b₂)) :=
      ((complex_mk_continuous.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)).continuousOn
    have hjoint : IntegrableOn (fun p : BKH3Coordinates × (ℝ × ℝ) =>
        bkH3Partial 1 u (⟨p.2.1, p.2.2⟩, p.1.2) ^ 2)
        (B.toSet ×ˢ (Icc B.a₁ B.b₁ ×ˢ Icc B.a₂ B.b₂)) :=
      ((hP1.comp hmR (fun p hp => ⟨hp.2.1, hp.2.2, hp.1.2.2⟩)).pow 2).integrableOn_compact
        (B.isCompact.prod (isCompact_Icc.prod isCompact_Icc))
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hjoint
    have hleft : IntegrableOn (fun z => B.len₂ ^ 2 * B.len₃ *
        ∫ y in Icc B.a₁ B.b₁ ×ˢ Icc B.a₂ B.b₂, bkH3Partial 1 u (⟨y.1, y.2⟩, z.2) ^ 2) B.toSet :=
      hjoint.integral_prod_left.const_mul (B.len₂ ^ 2 * B.len₃)
    refine hleft.congr_fun (fun z hz => ?_) B.measurableSet
    dsimp [R]
    congr 1
    have h2C : ContinuousOn (fun q : ℝ × ℝ => bkH3Partial 1 u (⟨q.1, q.2⟩, z.2) ^ 2)
        (Icc B.a₁ B.b₁ ×ˢ Icc B.a₂ B.b₂) :=
      ((hP1.comp ((complex_mk_continuous.comp continuous_id).prodMk continuous_const).continuousOn
        (fun q (hq : q ∈ Icc B.a₁ B.b₁ ×ˢ Icc B.a₂ B.b₂) => ⟨hq.1, hq.2, hz.2.2⟩)).pow 2)
    rw [Measure.volume_eq_prod,
      setIntegral_prod _ (h2C.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
  have hR_eval : (∫ z in B.toSet, R z) = B.vol * B.len₂ ^ 2 * ∫ z in B.toSet, bkH3Partial 1 u z ^ 2 := by
    have hP1sq : IntegrableOn (fun z => bkH3Partial 1 u z ^ 2) B.toSet :=
      (hP1.pow 2).integrableOn_compact B.isCompact
    rw [bkH3_setIntegral_box_312 B hR_I, bkH3_setIntegral_box_312 B hP1sq]
    dsimp [R]
    simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le B.h₁.le,
      Real.volume_real_Icc_of_le B.h₂.le, integral_const_mul, BKH3Box.vol,
      BKH3Box.len₁, BKH3Box.len₂, BKH3Box.len₃]
    ring
  calc
    (∫ z in B.toSet, ∫ w in B.toSet,
        (u (⟨w.1.re, z.1.im⟩, z.2) - u (⟨w.1.re, w.1.im⟩, z.2)) ^ 2)
        ≤ ∫ z in B.toSet, R z := setIntegral_mono_on hLHS_I hR_I B.measurableSet hinner
    _ = B.vol * B.len₂ ^ 2 * ∫ z in B.toSet, bkH3Partial 1 u z ^ 2 := hR_eval

/-- Double-integral bound along axis 2 on a 3D box. -/
private theorem box_double_integral_axis2 (B : BKH3Box) {u : BKH3Coordinates → ℝ}
    (hu : ContDiffOn ℝ 1 u bkH3) :
    (∫ z in B.toSet, ∫ w in B.toSet, (u (⟨w.1.re, w.1.im⟩, z.2) - u w) ^ 2) ≤
      B.vol * B.len₃ ^ 2 * ∫ z in B.toSet, bkH3Partial 2 u z ^ 2 := by
  have huC : ContinuousOn u B.toSet := hu.continuousOn.mono B.subset_bkH3
  have hP2 : ContinuousOn (bkH3Partial 2 u) B.toSet :=
    (bkH3_contDiffOn_one_partial 2 hu).mono B.subset_bkH3
  have hdiff : ∀ z ∈ B.toSet, DifferentiableAt ℝ u z := fun z hz =>
    (hu.differentiableOn one_ne_zero z (B.subset_bkH3 hz)).differentiableAt
      (bkH3_isOpen.mem_nhds (B.subset_bkH3 hz))
  let Q : BKH3Coordinates → ℝ := fun w =>
    B.len₃ * ∫ t in Icc B.a₃ B.b₃, bkH3Partial 2 u (⟨w.1.re, w.1.im⟩, t) ^ 2
  have hQ_I : IntegrableOn Q B.toSet := by
    have hm : ContinuousOn (fun p : BKH3Coordinates × ℝ => ((⟨p.1.1.re, p.1.1.im⟩ : ℂ), p.2))
        (B.toSet ×ˢ Icc B.a₃ B.b₃) :=
      ((complex_mk_continuous.comp
        ((Complex.continuous_re.comp (continuous_fst.comp continuous_fst)).prodMk
          (Complex.continuous_im.comp (continuous_fst.comp continuous_fst)))).prodMk
        continuous_snd).continuousOn
    have hjoint : IntegrableOn (fun p : BKH3Coordinates × ℝ =>
        bkH3Partial 2 u (⟨p.1.1.re, p.1.1.im⟩, p.2) ^ 2) (B.toSet ×ˢ Icc B.a₃ B.b₃) :=
      ((hP2.comp hm (fun p hp => ⟨hp.1.1, hp.1.2.1, hp.2⟩)).pow 2).integrableOn_compact
        (B.isCompact.prod isCompact_Icc)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hjoint
    exact hjoint.integral_prod_left.const_mul B.len₃
  have hQ_eval : (∫ w in B.toSet, Q w) = B.len₃ ^ 2 * ∫ z in B.toSet, bkH3Partial 2 u z ^ 2 := by
    have hP2sq : IntegrableOn (fun z => bkH3Partial 2 u z ^ 2) B.toSet :=
      (hP2.pow 2).integrableOn_compact B.isCompact
    rw [bkH3_setIntegral_box B hQ_I, bkH3_setIntegral_box B hP2sq]
    dsimp [Q]
    simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le B.h₃.le,
      integral_const_mul, BKH3Box.len₃]
    ring
  have hinner : ∀ z ∈ B.toSet,
      (∫ w in B.toSet, (u (⟨w.1.re, w.1.im⟩, z.2) - u w) ^ 2) ≤
        B.len₃ ^ 2 * ∫ z in B.toSet, bkH3Partial 2 u z ^ 2 := by
    intro z hz
    have hm : ContinuousOn (fun w : BKH3Coordinates => ((⟨w.1.re, w.1.im⟩ : ℂ), z.2)) B.toSet :=
      ((complex_mk_continuous.comp
        ((Complex.continuous_re.comp continuous_fst).prodMk
          (Complex.continuous_im.comp continuous_fst))).prodMk
        continuous_const).continuousOn
    have hI1 : IntegrableOn (fun w => (u (⟨w.1.re, w.1.im⟩, z.2) - u w) ^ 2) B.toSet :=
      (((huC.comp hm (fun w hw => ⟨hw.1, hw.2.1, hz.2.2⟩)).sub huC).pow 2).integrableOn_compact B.isCompact
    have hpt : ∀ w ∈ B.toSet, (u (⟨w.1.re, w.1.im⟩, z.2) - u w) ^ 2 ≤ Q w := by
      intro w hw
      have hsub := sub_sq_le_of_hasDerivAt_Icc B.h₃.le
        (fun t ht => hasDerivAt_bkH3_slice_2 (hdiff _ ⟨hw.1, hw.2.1, ht⟩))
        (hP2.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht => ⟨hw.1, hw.2.1, ht⟩))
        hz.2.2 hw.2.2
      have hw_eq : (⟨w.1.re, w.1.im⟩, w.2) = w := by
        cases w with | mk c r => simp
      simpa [Q, BKH3Box.len₃, hw_eq] using hsub
    exact (setIntegral_mono_on hI1 hQ_I B.measurableSet hpt).trans_eq hQ_eval
  have hLHS_I : IntegrableOn (fun z => ∫ w in B.toSet, (u (⟨w.1.re, w.1.im⟩, z.2) - u w) ^ 2) B.toSet := by
    have hm2 : ContinuousOn (fun p : BKH3Coordinates × BKH3Coordinates =>
        ((⟨p.2.1.re, p.2.1.im⟩ : ℂ), p.1.2)) (B.toSet ×ˢ B.toSet) :=
      ((complex_mk_continuous.comp
        ((Complex.continuous_re.comp (continuous_fst.comp continuous_snd)).prodMk
          (Complex.continuous_im.comp (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_snd.comp continuous_fst)).continuousOn
    have hjoint : IntegrableOn (fun p : BKH3Coordinates × BKH3Coordinates =>
        (u (⟨p.2.1.re, p.2.1.im⟩, p.1.2) - u p.2) ^ 2) (B.toSet ×ˢ B.toSet) :=
      (((huC.comp hm2 (fun p hp => ⟨hp.2.1, hp.2.2.1, hp.1.2.2⟩)).sub
        (huC.comp continuousOn_snd (fun p (hp : p ∈ B.toSet ×ˢ B.toSet) => hp.2))).pow 2).integrableOn_compact
        (B.isCompact.prod B.isCompact)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hjoint
    exact hjoint.integral_prod_left
  calc
    (∫ z in B.toSet, ∫ w in B.toSet, (u (⟨w.1.re, w.1.im⟩, z.2) - u w) ^ 2)
        ≤ ∫ _ in B.toSet, B.len₃ ^ 2 * ∫ z in B.toSet, bkH3Partial 2 u z ^ 2 :=
      setIntegral_mono_on hLHS_I (integrableOn_const (bkH3Box_volume_lt_top B).ne)
        B.measurableSet hinner
    _ = B.vol * B.len₃ ^ 2 * ∫ z in B.toSet, bkH3Partial 2 u z ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, bkH3Box_volume_real]; ring

/-- Explicit 3D Euclidean Neumann Poincaré inequality on a box `B ⊆ bkH3`. -/
theorem poincare_3d_box_eucl (B : BKH3Box) {u : BKH3Coordinates → ℝ}
    (hu : ContDiffOn ℝ 1 u bkH3) :
    (∫ z in B.toSet, (u z - (∫ w in B.toSet, u w) / B.vol) ^ 2) ≤
      ((3 / 2) * B.diamSq) * ∫ z in B.toSet, ∑ j, bkH3Partial j u z ^ 2 := by
  have huC : ContinuousOn u B.toSet := hu.continuousOn.mono B.subset_bkH3
  have hvar := unweighted_variance_eq_double_integral B.measurableSet
    (bkH3Box_volume_lt_top B) (by rw [bkH3Box_volume_real]; exact B.vol_pos)
    (huC.integrableOn_compact B.isCompact) ((huC.pow 2).integrableOn_compact B.isCompact)
  dsimp only at hvar
  rw [bkH3Box_volume_real] at hvar
  rw [hvar]
  have htele : ∀ z w : BKH3Coordinates, (u z - u w) ^ 2 ≤
      3 * (u z - u (⟨w.1.re, z.1.im⟩, z.2)) ^ 2 +
      3 * (u (⟨w.1.re, z.1.im⟩, z.2) - u (⟨w.1.re, w.1.im⟩, z.2)) ^ 2 +
      3 * (u (⟨w.1.re, w.1.im⟩, z.2) - u w) ^ 2 := by
    intro z w
    set a := u z - u (⟨w.1.re, z.1.im⟩, z.2)
    set b := u (⟨w.1.re, z.1.im⟩, z.2) - u (⟨w.1.re, w.1.im⟩, z.2)
    set c := u (⟨w.1.re, w.1.im⟩, z.2) - u w
    have hsum : u z - u w = a + b + c := by dsimp [a, b, c]; ring
    rw [hsum]
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hjoint : ∀ (g : BKH3Coordinates × BKH3Coordinates → ℝ),
      ContinuousOn g (B.toSet ×ˢ B.toSet) →
      IntegrableOn (fun z => ∫ w in B.toSet, g (z, w)) B.toSet := fun g hg => by
    have hint : IntegrableOn g (B.toSet ×ˢ B.toSet) :=
      hg.integrableOn_compact (B.isCompact.prod B.isCompact)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
    exact hint.integral_prod_left
  have hp1C : ContinuousOn (fun p : BKH3Coordinates × BKH3Coordinates =>
      ((⟨p.2.1.re, p.1.1.im⟩ : ℂ), p.1.2)) (B.toSet ×ˢ B.toSet) :=
    ((complex_mk_continuous.comp
      ((Complex.continuous_re.comp (continuous_fst.comp continuous_snd)).prodMk
        (Complex.continuous_im.comp (continuous_fst.comp continuous_fst)))).prodMk
      (continuous_snd.comp continuous_fst)).continuousOn
  have hp2C : ContinuousOn (fun p : BKH3Coordinates × BKH3Coordinates =>
      ((⟨p.2.1.re, p.2.1.im⟩ : ℂ), p.1.2)) (B.toSet ×ˢ B.toSet) :=
    ((complex_mk_continuous.comp
      ((Complex.continuous_re.comp (continuous_fst.comp continuous_snd)).prodMk
        (Complex.continuous_im.comp (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_snd.comp continuous_fst)).continuousOn
  have hg0C : ContinuousOn (fun p : BKH3Coordinates × BKH3Coordinates =>
      (u p.1 - u (⟨p.2.1.re, p.1.1.im⟩, p.1.2)) ^ 2) (B.toSet ×ˢ B.toSet) :=
    ((huC.comp continuousOn_fst (fun p (hp : p ∈ B.toSet ×ˢ B.toSet) => hp.1)).sub
      (huC.comp hp1C (fun p hp => ⟨hp.2.1, hp.1.2.1, hp.1.2.2⟩))).pow 2
  have hg1C : ContinuousOn (fun p : BKH3Coordinates × BKH3Coordinates =>
      (u (⟨p.2.1.re, p.1.1.im⟩, p.1.2) - u (⟨p.2.1.re, p.2.1.im⟩, p.1.2)) ^ 2)
      (B.toSet ×ˢ B.toSet) :=
    ((huC.comp hp1C (fun p hp => ⟨hp.2.1, hp.1.2.1, hp.1.2.2⟩)).sub
      (huC.comp hp2C (fun p hp => ⟨hp.2.1, hp.2.2.1, hp.1.2.2⟩))).pow 2
  have hg2C : ContinuousOn (fun p : BKH3Coordinates × BKH3Coordinates =>
      (u (⟨p.2.1.re, p.2.1.im⟩, p.1.2) - u p.2) ^ 2) (B.toSet ×ˢ B.toSet) :=
    ((huC.comp hp2C (fun p hp => ⟨hp.2.1, hp.2.2.1, hp.1.2.2⟩)).sub
      (huC.comp continuousOn_snd (fun p (hp : p ∈ B.toSet ×ˢ B.toSet) => hp.2))).pow 2
  have hgC : ContinuousOn (fun p : BKH3Coordinates × BKH3Coordinates =>
      (u p.1 - u p.2) ^ 2) (B.toSet ×ˢ B.toSet) :=
    ((huC.comp continuousOn_fst (fun p (hp : p ∈ B.toSet ×ˢ B.toSet) => hp.1)).sub
      (huC.comp continuousOn_snd (fun p (hp : p ∈ B.toSet ×ˢ B.toSet) => hp.2))).pow 2
  have houter : (∫ z in B.toSet, ∫ w in B.toSet, (u z - u w) ^ 2) ≤
      3 * (∫ z in B.toSet, ∫ w in B.toSet, (u z - u (⟨w.1.re, z.1.im⟩, z.2)) ^ 2) +
      3 * (∫ z in B.toSet, ∫ w in B.toSet,
        (u (⟨w.1.re, z.1.im⟩, z.2) - u (⟨w.1.re, w.1.im⟩, z.2)) ^ 2) +
      3 * (∫ z in B.toSet, ∫ w in B.toSet, (u (⟨w.1.re, w.1.im⟩, z.2) - u w) ^ 2) := by
    have hI0 := hjoint _ hg0C
    have hI1 := hjoint _ hg1C
    have hI2 := hjoint _ hg2C
    have hI := hjoint _ hgC
    have hI01 : IntegrableOn (fun z =>
        3 * (∫ w in B.toSet, (u z - u (⟨w.1.re, z.1.im⟩, z.2)) ^ 2) +
        3 * (∫ w in B.toSet, (u (⟨w.1.re, z.1.im⟩, z.2) - u (⟨w.1.re, w.1.im⟩, z.2)) ^ 2)) B.toSet :=
      (hI0.const_mul 3).add (hI1.const_mul 3)
    have hstep := setIntegral_mono_on hI (hI01.add (hI2.const_mul 3)) B.measurableSet
      (fun z hz => by
        have hw0 : IntegrableOn (fun w => (u z - u (⟨w.1.re, z.1.im⟩, z.2)) ^ 2) B.toSet :=
          (hg0C.comp (continuousOn_const.prodMk continuousOn_id) (fun w hw => ⟨hz, hw⟩)).integrableOn_compact B.isCompact
        have hw1 : IntegrableOn (fun w =>
            (u (⟨w.1.re, z.1.im⟩, z.2) - u (⟨w.1.re, w.1.im⟩, z.2)) ^ 2) B.toSet :=
          (hg1C.comp (continuousOn_const.prodMk continuousOn_id) (fun w hw => ⟨hz, hw⟩)).integrableOn_compact B.isCompact
        have hw2 : IntegrableOn (fun w => (u (⟨w.1.re, w.1.im⟩, z.2) - u w) ^ 2) B.toSet :=
          (hg2C.comp (continuousOn_const.prodMk continuousOn_id) (fun w hw => ⟨hz, hw⟩)).integrableOn_compact B.isCompact
        have hw : IntegrableOn (fun w => (u z - u w) ^ 2) B.toSet :=
          (hgC.comp (continuousOn_const.prodMk continuousOn_id) (fun w hw => ⟨hz, hw⟩)).integrableOn_compact B.isCompact
        have hw01 : IntegrableOn (fun w =>
            3 * (u z - u (⟨w.1.re, z.1.im⟩, z.2)) ^ 2 +
            3 * (u (⟨w.1.re, z.1.im⟩, z.2) - u (⟨w.1.re, w.1.im⟩, z.2)) ^ 2) B.toSet :=
          (hw0.const_mul 3).add (hw1.const_mul 3)
        have hle := setIntegral_mono_on hw (hw01.add (hw2.const_mul 3))
          B.measurableSet (fun w _ => htele z w)
        dsimp only [Pi.add_apply] at hle
        rw [integral_add hw01 (hw2.const_mul 3),
          integral_add (hw0.const_mul 3) (hw1.const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul] at hle
        exact hle)
    dsimp only [Pi.add_apply] at hstep
    rw [integral_add hI01 (hI2.const_mul 3),
      integral_add (hI0.const_mul 3) (hI1.const_mul 3),
      integral_const_mul, integral_const_mul, integral_const_mul] at hstep
    exact hstep
  have h0 := box_double_integral_axis0 B hu
  have h1 := box_double_integral_axis1 B hu
  have h2 := box_double_integral_axis2 B hu
  have hP_int : ∀ j : Fin 3, IntegrableOn (fun z => bkH3Partial j u z ^ 2) B.toSet := fun j =>
    (((bkH3_contDiffOn_one_partial j hu).mono B.subset_bkH3).pow 2).integrableOn_compact B.isCompact
  have hP_nn : ∀ j : Fin 3, 0 ≤ ∫ z in B.toSet, bkH3Partial j u z ^ 2 := fun j =>
    setIntegral_nonneg B.measurableSet (fun _ _ => sq_nonneg _)
  have hsum_P : (∫ z in B.toSet, ∑ j, bkH3Partial j u z ^ 2) =
      (∫ z in B.toSet, bkH3Partial 0 u z ^ 2) +
      (∫ z in B.toSet, bkH3Partial 1 u z ^ 2) +
      (∫ z in B.toSet, bkH3Partial 2 u z ^ 2) := by
    have hf : (fun z => ∑ j : Fin 3, bkH3Partial j u z ^ 2) =
        fun z => (bkH3Partial 0 u z ^ 2 + bkH3Partial 1 u z ^ 2) + bkH3Partial 2 u z ^ 2 := by
      funext z; exact Fin.sum_univ_three _
    have h01 : IntegrableOn (fun z => bkH3Partial 0 u z ^ 2 + bkH3Partial 1 u z ^ 2) B.toSet :=
      (hP_int 0).add (hP_int 1)
    rw [hf, integral_add h01 (hP_int 2), integral_add (hP_int 0) (hP_int 1)]
  have hcomb : (∫ z in B.toSet, ∫ w in B.toSet, (u z - u w) ^ 2) ≤
      3 * B.vol * B.diamSq * ∫ z in B.toSet, ∑ j, bkH3Partial j u z ^ 2 := by
    rw [hsum_P]
    unfold BKH3Box.diamSq
    have hlen1 : B.len₁ ^ 2 ≤ B.len₁ ^ 2 + B.len₂ ^ 2 + B.len₃ ^ 2 := by nlinarith [sq_nonneg B.len₂, sq_nonneg B.len₃]
    have hlen2 : B.len₂ ^ 2 ≤ B.len₁ ^ 2 + B.len₂ ^ 2 + B.len₃ ^ 2 := by nlinarith [sq_nonneg B.len₁, sq_nonneg B.len₃]
    have hlen3 : B.len₃ ^ 2 ≤ B.len₁ ^ 2 + B.len₂ ^ 2 + B.len₃ ^ 2 := by nlinarith [sq_nonneg B.len₁, sq_nonneg B.len₂]
    have hv : 0 ≤ 3 * B.vol := by linarith [B.vol_pos]
    have hb0 : 3 * (B.vol * B.len₁ ^ 2 * ∫ z in B.toSet, bkH3Partial 0 u z ^ 2) ≤
        3 * B.vol * (B.len₁ ^ 2 + B.len₂ ^ 2 + B.len₃ ^ 2) * ∫ z in B.toSet, bkH3Partial 0 u z ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen1 hv) (hP_nn 0)
      linarith
    have hb1 : 3 * (B.vol * B.len₂ ^ 2 * ∫ z in B.toSet, bkH3Partial 1 u z ^ 2) ≤
        3 * B.vol * (B.len₁ ^ 2 + B.len₂ ^ 2 + B.len₃ ^ 2) * ∫ z in B.toSet, bkH3Partial 1 u z ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen2 hv) (hP_nn 1)
      linarith
    have hb2 : 3 * (B.vol * B.len₃ ^ 2 * ∫ z in B.toSet, bkH3Partial 2 u z ^ 2) ≤
        3 * B.vol * (B.len₁ ^ 2 + B.len₂ ^ 2 + B.len₃ ^ 2) * ∫ z in B.toSet, bkH3Partial 2 u z ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen3 hv) (hP_nn 2)
      linarith
    linarith [houter, h0, h1, h2, hb0, hb1, hb2]
  have hfac : 0 ≤ 1 / (2 * B.vol) := by positivity [B.vol_pos]
  calc
    1 / (2 * B.vol) * (∫ z in B.toSet, ∫ w in B.toSet, (u z - u w) ^ 2)
        ≤ 1 / (2 * B.vol) * (3 * B.vol * B.diamSq * ∫ z in B.toSet, ∑ j, bkH3Partial j u z ^ 2) :=
      mul_le_mul_of_nonneg_left hcomb hfac
    _ = ((3 / 2) * B.diamSq) * ∫ z in B.toSet, ∑ j, bkH3Partial j u z ^ 2 := by
      field_simp [B.vol_pos.ne']

/-- Explicit 3D hyperbolic-weighted Neumann Poincaré inequality on a box `B ⊆ bkH3`. -/
theorem poincare_3d_box_hyperbolic (B : BKH3Box) {u : BKH3Coordinates → ℝ}
    (hu : ContDiffOn ℝ 1 u bkH3) :
    let avg := (∫ z in B.toSet, u z / z.2 ^ 3) / (∫ z in B.toSet, (1 : ℝ) / z.2 ^ 3)
    (∫ z in B.toSet, (u z - avg) ^ 2 / z.2 ^ 3) ≤
      ((3 / 2) * (B.b₃ / B.a₃ ^ 3) * B.diamSq) * ∫ z in B.toSet, bkH3EnergyDensity u z := by
  intro avg
  have huC : ContinuousOn u B.toSet := hu.continuousOn.mono B.subset_bkH3
  have hinv3 : ContinuousOn (fun z : BKH3Coordinates => (1 : ℝ) / z.2 ^ 3) B.toSet :=
    continuousOn_const.div (continuous_snd.pow 3).continuousOn
      (fun z hz => pow_ne_zero 3 (ne_of_gt (B.subset_bkH3 hz)))
  have hWpos : 0 < ∫ z in B.toSet, (1 : ℝ) / z.2 ^ 3 := by
    have hlow : (1 / B.b₃ ^ 3) * B.vol ≤ ∫ z in B.toSet, (1 : ℝ) / z.2 ^ 3 := by
      have h1 : IntegrableOn (fun _ : BKH3Coordinates => (1 : ℝ) / B.b₃ ^ 3) B.toSet :=
        integrableOn_const (bkH3Box_volume_lt_top B).ne
      calc
        (1 / B.b₃ ^ 3) * B.vol = ∫ _ in B.toSet, (1 : ℝ) / B.b₃ ^ 3 := by
          rw [setIntegral_const, smul_eq_mul, bkH3Box_volume_real]; ring
        _ ≤ ∫ z in B.toSet, (1 : ℝ) / z.2 ^ 3 :=
          setIntegral_mono_on h1 (hinv3.integrableOn_compact B.isCompact) B.measurableSet
            (fun z hz => by
              have hz3 : 0 < z.2 ^ 3 := pow_pos (B.subset_bkH3 hz) 3
              exact one_div_le_one_div_of_le hz3 (pow_le_pow_left₀ (B.subset_bkH3 hz).le hz.2.2.2 3))
    have hpos1 : 0 < (1 / B.b₃ ^ 3) * B.vol := mul_pos (by positivity [B.b₃_pos]) B.vol_pos
    linarith
  let avgE := (∫ w in B.toSet, u w) / B.vol
  have hmin : (∫ z in B.toSet, (u z - avg) ^ 2 / z.2 ^ 3) ≤
      ∫ z in B.toSet, (u z - avgE) ^ 2 / z.2 ^ 3 := by
    have h := weighted_variance_le_const B.measurableSet
      (hinv3.integrableOn_compact B.isCompact)
      ((hinv3.mul huC).integrableOn_compact B.isCompact)
      ((hinv3.mul (huC.pow 2)).integrableOn_compact B.isCompact) hWpos avgE
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, avg] using h
  have hwt : (∫ z in B.toSet, (u z - avgE) ^ 2 / z.2 ^ 3) ≤
      (1 / B.a₃ ^ 3) * ∫ z in B.toSet, (u z - avgE) ^ 2 := by
    rw [← integral_const_mul]
    have hL : IntegrableOn (fun z => (u z - avgE) ^ 2 / z.2 ^ 3) B.toSet :=
      (((huC.sub continuousOn_const).pow 2).div (continuous_snd.pow 3).continuousOn
        (fun z hz => pow_ne_zero 3 (ne_of_gt (B.subset_bkH3 hz)))).integrableOn_compact B.isCompact
    refine setIntegral_mono_on hL
      ((((huC.sub continuousOn_const).pow 2).const_mul _).integrableOn_compact B.isCompact)
      B.measurableSet (fun z hz => ?_)
    have ha3 : 0 < B.a₃ ^ 3 := pow_pos B.hpos 3
    have hle : (1 : ℝ) / z.2 ^ 3 ≤ 1 / B.a₃ ^ 3 :=
      one_div_le_one_div_of_le ha3 (pow_le_pow_left₀ B.hpos.le hz.2.2.1 3)
    have := mul_le_mul_of_nonneg_left hle (sq_nonneg (u z - avgE))
    linarith [show (u z - avgE) ^ 2 / z.2 ^ 3 = (u z - avgE) ^ 2 * (1 / z.2 ^ 3) by ring,
      show 1 / B.a₃ ^ 3 * (u z - avgE) ^ 2 = (u z - avgE) ^ 2 * (1 / B.a₃ ^ 3) by ring]
  have hen : (∫ z in B.toSet, ∑ j, bkH3Partial j u z ^ 2) ≤
      B.b₃ * ∫ z in B.toSet, bkH3EnergyDensity u z := by
    rw [← integral_const_mul]
    have hP : ContinuousOn (fun z => ∑ j, bkH3Partial j u z ^ 2) B.toSet :=
      continuousOn_fin3_sum fun j => ((bkH3_contDiffOn_one_partial j hu).mono B.subset_bkH3).pow 2
    have hE : ContinuousOn (bkH3EnergyDensity u) B.toSet :=
      hP.div continuousOn_snd (fun z hz => ne_of_gt (B.subset_bkH3 hz))
    refine setIntegral_mono_on (hP.integrableOn_compact B.isCompact)
      ((hE.const_mul _).integrableOn_compact B.isCompact) B.measurableSet (fun z hz => ?_)
    have hnn : 0 ≤ ∑ j, bkH3Partial j u z ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hzpos : 0 < z.2 := B.subset_bkH3 hz
    unfold bkH3EnergyDensity
    rw [mul_div_assoc', le_div_iff₀ hzpos, mul_comm B.b₃]
    exact mul_le_mul_of_nonneg_left hz.2.2.2 hnn
  have heucl := poincare_3d_box_eucl B hu
  have ha3pos : 0 ≤ 1 / B.a₃ ^ 3 := by positivity [B.hpos]
  have hdpos : 0 ≤ (3 / 2) * B.diamSq := by positivity [B.diamSq_pos]
  calc
    (∫ z in B.toSet, (u z - avg) ^ 2 / z.2 ^ 3)
        ≤ (1 / B.a₃ ^ 3) * ∫ z in B.toSet, (u z - avgE) ^ 2 := hmin.trans hwt
    _ ≤ (1 / B.a₃ ^ 3) * (((3 / 2) * B.diamSq) * ∫ z in B.toSet, ∑ j, bkH3Partial j u z ^ 2) :=
      mul_le_mul_of_nonneg_left heucl ha3pos
    _ ≤ (1 / B.a₃ ^ 3) * (((3 / 2) * B.diamSq) * (B.b₃ * ∫ z in B.toSet, bkH3EnergyDensity u z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hen hdpos) ha3pos
    _ = ((3 / 2) * (B.b₃ / B.a₃ ^ 3) * B.diamSq) * ∫ z in B.toSet, bkH3EnergyDensity u z := by ring

/-- Explicit `φ^2 / y^3`-weighted Poincaré inequality on a single box `B ⊆ bkH3`. -/
theorem poincare_3d_box_weighted (B : BKH3Box) {φ u : BKH3Coordinates → ℝ}
    (hφC : ContinuousOn φ B.toSet) (hu : ContDiffOn ℝ 1 u bkH3)
    {m_φ M_φ : ℝ} (hm : 0 < m_φ) (hbounds : ∀ z ∈ B.toSet, m_φ ≤ φ z ∧ φ z ≤ M_φ) :
    let avg := (∫ z in B.toSet, φ z ^ 2 * u z / z.2 ^ 3) /
      (∫ z in B.toSet, φ z ^ 2 / z.2 ^ 3)
    (∫ z in B.toSet, φ z ^ 2 * (u z - avg) ^ 2 / z.2 ^ 3) ≤
      B.weightedPoincareConst m_φ M_φ * ∫ z in B.toSet, φ z ^ 2 * bkH3EnergyDensity u z := by
  intro avg
  have hM : 0 < M_φ := by
    obtain ⟨z₀, hz₀⟩ := B.nonempty
    exact lt_of_lt_of_le hm ((hbounds z₀ hz₀).1.trans (hbounds z₀ hz₀).2)
  have huC : ContinuousOn u B.toSet := hu.continuousOn.mono B.subset_bkH3
  have hwC : ContinuousOn (fun z => φ z ^ 2 / z.2 ^ 3) B.toSet :=
    (hφC.pow 2).div (continuous_snd.pow 3).continuousOn
      (fun z hz => pow_ne_zero 3 (ne_of_gt (B.subset_bkH3 hz)))
  have hWpos : 0 < ∫ z in B.toSet, φ z ^ 2 / z.2 ^ 3 := by
    have hlow : (m_φ ^ 2 / B.b₃ ^ 3) * B.vol ≤ ∫ z in B.toSet, φ z ^ 2 / z.2 ^ 3 := by
      calc
        (m_φ ^ 2 / B.b₃ ^ 3) * B.vol = ∫ _ in B.toSet, m_φ ^ 2 / B.b₃ ^ 3 := by
          rw [setIntegral_const, smul_eq_mul, bkH3Box_volume_real]; ring
        _ ≤ ∫ z in B.toSet, φ z ^ 2 / z.2 ^ 3 :=
          setIntegral_mono_on (integrableOn_const (bkH3Box_volume_lt_top B).ne)
            (hwC.integrableOn_compact B.isCompact) B.measurableSet (fun z hz => by
              have hz3 : 0 < z.2 ^ 3 := pow_pos (B.subset_bkH3 hz) 3
              have hb3 : z.2 ^ 3 ≤ B.b₃ ^ 3 := pow_le_pow_left₀ (B.subset_bkH3 hz).le hz.2.2.2 3
              have hφ2 : m_φ ^ 2 ≤ φ z ^ 2 := pow_le_pow_left₀ hm.le (hbounds z hz).1 2
              exact div_le_div₀ (sq_nonneg _) hφ2 hz3 hb3)
    have hpos1 : 0 < (m_φ ^ 2 / B.b₃ ^ 3) * B.vol :=
      mul_pos (div_pos (sq_pos_of_pos hm) (pow_pos B.b₃_pos 3)) B.vol_pos
    linarith
  let avgH := (∫ z in B.toSet, u z / z.2 ^ 3) / (∫ z in B.toSet, (1 : ℝ) / z.2 ^ 3)
  have hmin : (∫ z in B.toSet, φ z ^ 2 * (u z - avg) ^ 2 / z.2 ^ 3) ≤
      ∫ z in B.toSet, φ z ^ 2 * (u z - avgH) ^ 2 / z.2 ^ 3 := by
    have h := weighted_variance_le_const B.measurableSet
      (hwC.integrableOn_compact B.isCompact)
      ((hwC.mul huC).integrableOn_compact B.isCompact)
      ((hwC.mul (huC.pow 2)).integrableOn_compact B.isCompact) hWpos avgH
    have heq1 : (fun z => φ z ^ 2 / z.2 ^ 3 * u z) = fun z => φ z ^ 2 * u z / z.2 ^ 3 := by
      funext z; ring
    have heq2 : ∀ c, (fun z => φ z ^ 2 / z.2 ^ 3 * (u z - c) ^ 2) =
        fun z => φ z ^ 2 * (u z - c) ^ 2 / z.2 ^ 3 := fun c => by funext z; ring
    simpa [heq1, heq2, avg] using h
  have hup : (∫ z in B.toSet, φ z ^ 2 * (u z - avgH) ^ 2 / z.2 ^ 3) ≤
      M_φ ^ 2 * ∫ z in B.toSet, (u z - avgH) ^ 2 / z.2 ^ 3 := by
    rw [← integral_const_mul]
    have h1C : ContinuousOn (fun z => (u z - avgH) ^ 2 / z.2 ^ 3) B.toSet :=
      ((huC.sub continuousOn_const).pow 2).div (continuous_snd.pow 3).continuousOn
        (fun z hz => pow_ne_zero 3 (ne_of_gt (B.subset_bkH3 hz)))
    have hL : IntegrableOn (fun z => φ z ^ 2 * (u z - avgH) ^ 2 / z.2 ^ 3) B.toSet :=
      (((hφC.pow 2).mul ((huC.sub continuousOn_const).pow 2)).div
        (continuous_snd.pow 3).continuousOn
        (fun z hz => pow_ne_zero 3 (ne_of_gt (B.subset_bkH3 hz)))).integrableOn_compact B.isCompact
    refine setIntegral_mono_on hL
      ((h1C.const_mul _).integrableOn_compact B.isCompact) B.measurableSet (fun z hz => ?_)
    have hnn : 0 ≤ (u z - avgH) ^ 2 / z.2 ^ 3 :=
      div_nonneg (sq_nonneg _) (pow_pos (B.subset_bkH3 hz) 3).le
    have hφ2 : φ z ^ 2 ≤ M_φ ^ 2 :=
      pow_le_pow_left₀ (le_trans hm.le (hbounds z hz).1) (hbounds z hz).2 2
    have := mul_le_mul_of_nonneg_right hφ2 hnn
    linarith [show φ z ^ 2 * (u z - avgH) ^ 2 / z.2 ^ 3 = φ z ^ 2 * ((u z - avgH) ^ 2 / z.2 ^ 3) by ring]
  have hE : ContinuousOn (bkH3EnergyDensity u) B.toSet :=
    (continuousOn_fin3_sum fun j =>
      ((bkH3_contDiffOn_one_partial j hu).mono B.subset_bkH3).pow 2).div
      continuousOn_snd (fun z hz => ne_of_gt (B.subset_bkH3 hz))
  have hlowE : m_φ ^ 2 * (∫ z in B.toSet, bkH3EnergyDensity u z) ≤
      ∫ z in B.toSet, φ z ^ 2 * bkH3EnergyDensity u z := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hE.const_mul _).integrableOn_compact B.isCompact)
      (((hφC.pow 2).mul hE).integrableOn_compact B.isCompact) B.measurableSet (fun z hz => ?_)
    have hnn : 0 ≤ bkH3EnergyDensity u z :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (B.subset_bkH3 hz).le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le (hbounds z hz).1 2) hnn
  have hdivE : (∫ z in B.toSet, bkH3EnergyDensity u z) ≤
      (1 / m_φ ^ 2) * ∫ z in B.toSet, φ z ^ 2 * bkH3EnergyDensity u z := by
    have hm2 : 0 < m_φ ^ 2 := sq_pos_of_pos hm
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hm2]
    linarith
  have hhyp := poincare_3d_box_hyperbolic B hu
  dsimp only at hhyp
  have hconst_nn : 0 ≤ (3 / 2) * (B.b₃ / B.a₃ ^ 3) * B.diamSq := by
    have h1 := B.b₃_pos; have h2 := B.hpos; have h3 := B.diamSq_pos; positivity
  calc
    (∫ z in B.toSet, φ z ^ 2 * (u z - avg) ^ 2 / z.2 ^ 3)
        ≤ M_φ ^ 2 * ∫ z in B.toSet, (u z - avgH) ^ 2 / z.2 ^ 3 := hmin.trans hup
    _ ≤ M_φ ^ 2 * (((3 / 2) * (B.b₃ / B.a₃ ^ 3) * B.diamSq) *
          ∫ z in B.toSet, bkH3EnergyDensity u z) :=
      mul_le_mul_of_nonneg_left hhyp (sq_nonneg M_φ)
    _ ≤ M_φ ^ 2 * (((3 / 2) * (B.b₃ / B.a₃ ^ 3) * B.diamSq) *
          ((1 / m_φ ^ 2) * ∫ z in B.toSet, φ z ^ 2 * bkH3EnergyDensity u z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdivE hconst_nn) (sq_nonneg M_φ)
    _ = B.weightedPoincareConst m_φ M_φ * ∫ z in B.toSet, φ z ^ 2 * bkH3EnergyDensity u z := by
      unfold BKH3Box.weightedPoincareConst
      field_simp [hm.ne']

/-! ### Section 4: Harnack pinching and finite connected overlapping cover Poincaré inequality -/

/-- Harnack pinching: any continuous strictly positive function on `bkH3` is bounded
above and away from zero on every nonempty compact subset `K ⊆ bkH3`. -/
theorem bkH3_harnack_pinching {K : Set BKH3Coordinates} (hKc : IsCompact K) (hKne : K.Nonempty)
    (hKsub : K ⊆ bkH3) {φ : BKH3Coordinates → ℝ}
    (hφ : ContinuousOn φ bkH3) (hφPos : ∀ z ∈ bkH3, 0 < φ z) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ z ∈ K, m ≤ φ z ∧ φ z ≤ M := by
  have hφK : ContinuousOn φ K := hφ.mono hKsub
  obtain ⟨zmin, hzmin, hmin⟩ := hKc.exists_isMinOn hKne hφK
  obtain ⟨zmax, hzmax, hmax⟩ := hKc.exists_isMaxOn hKne hφK
  refine ⟨φ zmin, φ zmax, hφPos zmin (hKsub hzmin), hmin hzmax, fun z hz => ⟨hmin hz, hmax hz⟩⟩

/-- Finite Cauchy–Schwarz on `Fin k`. -/
private theorem sq_sum_fin_le {k : ℕ} (a : Fin k → ℝ) :
    (∑ r : Fin k, a r) ^ 2 ≤ (k : ℝ) * ∑ r : Fin k, a r ^ 2 := by
  have hnn : 0 ≤ ∑ r : Fin k, ∑ s : Fin k, (a r - a s) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ r : Fin k, ∑ s : Fin k, (a r - a s) ^ 2) =
      2 * (k : ℝ) * (∑ r : Fin k, a r ^ 2) - 2 * (∑ r : Fin k, a r) ^ 2 := by
    have h1 : ∀ r : Fin k, (∑ s : Fin k, (a r - a s) ^ 2) =
        (k : ℝ) * a r ^ 2 - 2 * a r * (∑ s : Fin k, a s) + ∑ s : Fin k, a s ^ 2 := by
      intro r
      have hf : (fun s : Fin k => (a r - a s) ^ 2) =
          fun s => (a r ^ 2 - 2 * a r * a s) + a s ^ 2 := by
        funext s; ring
      rw [hf, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : (∑ r : Fin k, 2 * a r) = 2 * ∑ r : Fin k, a r := (Finset.mul_sum ..).symm
    rw [hmul]
    ring
  linarith

/-- Telescoping sum along a finite path `p : Fin (k + 1) → α`. -/
private theorem sub_eq_sum_steps {α : Type*} {k : ℕ} (f : α → ℝ) (p : Fin (k + 1) → α) :
    f (p (Fin.last k)) - f (p 0) = ∑ r : Fin k, (f (p r.succ) - f (p r.castSucc)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun t : Fin (m + 1) => p t.castSucc)
    simp only [Fin.castSucc_zero] at h
    have hsum : (∑ i : Fin m, (f (p i.castSucc.succ) - f (p i.castSucc.castSucc))) =
        ∑ i : Fin m, (f (p i.succ.castSucc) - f (p i.castSucc.castSucc)) :=
      Finset.sum_congr rfl fun i _ => by rw [Fin.succ_castSucc]
    rw [hsum, ← h, Fin.succ_last]
    ring

/-- Any `Relation.ReflTransGen` path in `Fin N` can be shortened to at most `N - 1` steps. -/
private theorem exists_short_path_fin {N : ℕ} {R : Fin N → Fin N → Prop} {i j : Fin N}
    (h : Relation.ReflTransGen R i j) :
    ∃ k : ℕ, k ≤ N ∧ ∃ p : Fin (k + 1) → Fin N,
      p 0 = i ∧ p (Fin.last k) = j ∧ ∀ r : Fin k, R (p r.castSucc) (p r.succ) := by
  have hex : ∃ k : ℕ, ∃ p : Fin (k + 1) → Fin N,
      p 0 = i ∧ p (Fin.last k) = j ∧ ∀ r : Fin k, R (p r.castSucc) (p r.succ) := by
    induction h with
    | refl => exact ⟨0, fun _ => i, rfl, rfl, fun r => r.elim0⟩
    | @tail b c _ hstep ih =>
      obtain ⟨k, p, h0, hlast, hR⟩ := ih
      refine ⟨k + 1, Fin.snoc p c, ?_, ?_, ?_⟩
      · simpa using h0
      · simp
      · intro r
        refine Fin.lastCases ?_ ?_ r
        · simpa [hlast] using hstep
        · intro r'
          rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hR r'
  classical
  let k := Nat.find hex
  obtain ⟨p, h0, hlast, hR⟩ := Nat.find_spec hex
  refine ⟨k, ?_, p, h0, hlast, hR⟩
  by_contra hgt
  push Not at hgt
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (k + 1)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨a, b, hab, hpab⟩ := Fintype.exists_ne_map_eq_of_card_lt p hcard
  have hlt : ∃ u v : Fin (k + 1), u.val < v.val ∧ p u = p v := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h1 | h2
    · exact ⟨a, b, h1, hpab⟩
    · exact ⟨b, a, h2, hpab.symm⟩
  obtain ⟨u, v, huv, hpuv⟩ := hlt
  have hv_le : v.val ≤ k := Nat.lt_succ_iff.mp v.isLt
  let d := v.val - u.val
  let k' := k - d
  have hk'_lt : k' < k := by omega
  let p' : Fin (k' + 1) → Fin N := fun t =>
    if h : t.val ≤ u.val then p ⟨t.val, by omega⟩ else p ⟨t.val + d, by omega⟩
  have hshort : ∃ q : Fin (k' + 1) → Fin N,
      q 0 = i ∧ q (Fin.last k') = j ∧ ∀ r : Fin k', R (q r.castSucc) (q r.succ) := by
    refine ⟨p', ?_, ?_, ?_⟩
    · dsimp [p']; simp [h0]
    · dsimp [p']
      by_cases hku : k' ≤ u.val
      · simp only [hku, ↓reduceDIte]
        have hu' : (⟨k', by omega⟩ : Fin (k + 1)) = u := by ext; dsimp [k', d]; omega
        have hv' : v = Fin.last k := by ext; simp [k', d] at hku ⊢; omega
        rw [hu', hpuv, hv', hlast]
      · simp only [hku, ↓reduceDIte]
        have heq : (⟨k' + d, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp [k', d]; omega
        rw [heq, hlast]
    · intro r
      dsimp [p']
      by_cases hr1 : r.val + 1 ≤ u.val
      · have hr0 : r.val ≤ u.val := by omega
        simp only [hr0, hr1, ↓reduceDIte]
        exact hR ⟨r.val, by omega⟩
      · by_cases hr0 : r.val ≤ u.val
        · simp only [hr0, hr1, ↓reduceDIte]
          have hru : (⟨r.val, by omega⟩ : Fin (k + 1)) = u := by ext; dsimp; omega
          rw [hru, hpuv]
          have hstep := hR ⟨v.val, by omega⟩
          convert hstep using 2
          · ext; simp
          · ext; simp [d]; omega
        · simp only [hr0, hr1, ↓reduceDIte]
          have hstep := hR ⟨r.val + d, by omega⟩
          convert hstep using 2 <;> (ext; simp; try omega)
  exact Nat.find_min hex hk'_lt hshort

/-- Finite subadditivity for nonnegative integrable functions over a finite union. -/
private theorem setIntegral_iUnion_fin_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {N : ℕ} {A : Fin N → Set α} (hAm : ∀ i, MeasurableSet (A i))
    {f : α → ℝ} (hf : IntegrableOn f (⋃ i, A i) μ)
    (hnn : ∀ z ∈ ⋃ i, A i, 0 ≤ f z) :
    (∫ z in ⋃ i, A i, f z ∂μ) ≤ ∑ i : Fin N, ∫ z in A i, f z ∂μ := by
  induction N with
  | zero =>
    simp [Set.iUnion_of_empty]
  | succ m ih =>
    have hsplit : (⋃ i : Fin (m + 1), A i) = (⋃ i : Fin m, A i.castSucc) ∪ A (Fin.last m) := by
      ext z; simp only [mem_iUnion, mem_union, Fin.exists_fin_succ']
    have hsub1 : (⋃ i : Fin m, A i.castSucc) ⊆ ⋃ i : Fin (m + 1), A i := by
      rw [hsplit]; exact subset_union_left
    have hsub2 : A (Fin.last m) ⊆ ⋃ i : Fin (m + 1), A i := by
      rw [hsplit]; exact subset_union_right
    have hf1 : IntegrableOn f (⋃ i : Fin m, A i.castSucc) μ := hf.mono_set hsub1
    have hf2 : IntegrableOn f (A (Fin.last m)) μ := hf.mono_set hsub2
    have hunion : (∫ z in (⋃ i : Fin m, A i.castSucc) ∪ A (Fin.last m), f z ∂μ) ≤
        (∫ z in ⋃ i : Fin m, A i.castSucc, f z ∂μ) + ∫ z in A (Fin.last m), f z ∂μ := by
      have hm1 : MeasurableSet (⋃ i : Fin m, A i.castSucc) :=
        MeasurableSet.iUnion fun i => hAm i.castSucc
      have hm2 : MeasurableSet (A (Fin.last m)) := hAm (Fin.last m)
      have heq : (⋃ i : Fin m, A i.castSucc) ∪ A (Fin.last m) =
          (⋃ i : Fin m, A i.castSucc) ∪ (A (Fin.last m) \ ⋃ i : Fin m, A i.castSucc) := by
        ext z; simp only [mem_union, Set.mem_sdiff]; tauto
      rw [heq, setIntegral_union disjoint_sdiff_self_right (hm2.diff hm1) hf1
        (hf2.mono_set sdiff_subset)]
      have hdiff : (∫ z in A (Fin.last m) \ ⋃ i : Fin m, A i.castSucc, f z ∂μ) ≤
          ∫ z in A (Fin.last m), f z ∂μ :=
        setIntegral_mono_set hf2
          ((ae_restrict_iff' hm2).mpr (Eventually.of_forall fun z hz => hnn z (hsub2 hz)))
          (Eventually.of_forall sdiff_subset)
      linarith
    rw [hsplit, Fin.sum_univ_castSucc]
    linarith [hunion, ih (fun i => hAm i.castSucc) hf1 (fun z hz => hnn z (hsub1 hz))]

/-- Abstract finite connected overlapping cover Poincaré gluing theorem. -/
theorem poincare_finite_connected_cover {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {N : ℕ} (hN : 0 < N) {A : Fin N → Set α} (hAm : ∀ i, MeasurableSet (A i))
    {w u e : α → ℝ}
    (hwI : IntegrableOn w (⋃ i, A i) μ)
    (hwu : IntegrableOn (fun z => w z * u z) (⋃ i, A i) μ)
    (hwu2 : IntegrableOn (fun z => w z * u z ^ 2) (⋃ i, A i) μ)
    (heI : IntegrableOn e (⋃ i, A i) μ)
    (hwnn : ∀ z ∈ ⋃ i, A i, 0 ≤ w z)
    (henn : ∀ z ∈ ⋃ i, A i, 0 ≤ e z)
    (hWi : ∀ i, 0 < ∫ z in A i, w z ∂μ)
    {C_loc δ_ov : ℝ} (hC : 0 ≤ C_loc) (hδ : 0 < δ_ov)
    (hloc : ∀ i : Fin N,
      let avg_i := (∫ z in A i, w z * u z ∂μ) / (∫ z in A i, w z ∂μ)
      (∫ z in A i, w z * (u z - avg_i) ^ 2 ∂μ) ≤ C_loc * ∫ z in A i, e z ∂μ)
    (hconn : ∀ i j : Fin N,
      Relation.ReflTransGen (fun a b => δ_ov ≤ ∫ z in A a ∩ A b, w z ∂μ) i j) :
    let K := ⋃ i, A i
    let W_K := ∫ z in K, w z ∂μ
    let avg_K := (∫ z in K, w z * u z ∂μ) / W_K
    (∫ z in K, w z * (u z - avg_K) ^ 2 ∂μ) ≤
      ((N : ℝ) * (C_loc + W_K * (4 * (N : ℝ) ^ 2 * C_loc / δ_ov))) * ∫ z in K, e z ∂μ := by
  intro K W_K avg_K
  let i₀ : Fin N := ⟨0, hN⟩
  have hKm : MeasurableSet K := MeasurableSet.iUnion hAm
  have hsub : ∀ i : Fin N, A i ⊆ K := fun i => subset_iUnion A i
  have hWK_ge : ∀ i : Fin N, (∫ z in A i, w z ∂μ) ≤ W_K := fun i =>
    setIntegral_mono_set hwI
      ((ae_restrict_iff' hKm).mpr (Eventually.of_forall hwnn))
      (Eventually.of_forall (hsub i))
  have hWK_pos : 0 < W_K := lt_of_lt_of_le (hWi i₀) (hWK_ge i₀)
  have hEK_ge : ∀ i : Fin N, (∫ z in A i, e z ∂μ) ≤ ∫ z in K, e z ∂μ := fun i =>
    setIntegral_mono_set heI
      ((ae_restrict_iff' hKm).mpr (Eventually.of_forall henn))
      (Eventually.of_forall (hsub i))
  set E_K := ∫ z in K, e z ∂μ
  have hEK_nn : 0 ≤ E_K := setIntegral_nonneg hKm henn
  let avg : Fin N → ℝ := fun i => (∫ z in A i, w z * u z ∂μ) / (∫ z in A i, w z ∂μ)
  -- Step 1: Adjacent overlap bound `(avg a - avg b)^2 ≤ (4 * C_loc / δ_ov) * E_K`
  have hedge : ∀ a b : Fin N, δ_ov ≤ (∫ z in A a ∩ A b, w z ∂μ) →
      (avg a - avg b) ^ 2 ≤ (4 * C_loc / δ_ov) * E_K := by
    intro a b hov
    have hint_sq : ∀ c : ℝ, IntegrableOn (fun z => w z * (u z - c) ^ 2) K μ := fun c => by
      have hf : (fun z => w z * (u z - c) ^ 2) =
          fun z => (w z * u z ^ 2 - 2 * c * (w z * u z)) + c ^ 2 * w z := by
        funext z; ring
      rw [hf]
      exact (hwu2.sub (hwu.const_mul _)).add (hwI.const_mul _)
    have hpt : ∀ z ∈ A a ∩ A b, w z * (avg a - avg b) ^ 2 ≤
        2 * (w z * (u z - avg a) ^ 2) + 2 * (w z * (u z - avg b) ^ 2) := by
      intro z hz
      have hwz : 0 ≤ w z := hwnn z (hsub a hz.1)
      have hsq : (avg a - avg b) ^ 2 ≤ 2 * (u z - avg a) ^ 2 + 2 * (u z - avg b) ^ 2 := by
        nlinarith [sq_nonneg ((u z - avg a) + (u z - avg b))]
      nlinarith
    have hmul : (∫ z in A a ∩ A b, w z ∂μ) * (avg a - avg b) ^ 2 ≤
        2 * (∫ z in A a, w z * (u z - avg a) ^ 2 ∂μ) +
        2 * (∫ z in A b, w z * (u z - avg b) ^ 2 ∂μ) := by
      have hI1 : (∫ z in A a ∩ A b, w z * (avg a - avg b) ^ 2 ∂μ) =
          (∫ z in A a ∩ A b, w z ∂μ) * (avg a - avg b) ^ 2 := integral_mul_const _ _
      have hsub_ab : A a ∩ A b ⊆ K := inter_subset_left.trans (hsub a)
      have hle_int := setIntegral_mono_on
        ((hwI.mono_set hsub_ab).mul_const _)
        (((hint_sq (avg a)).mono_set hsub_ab).const_mul 2 |>.add
          (((hint_sq (avg b)).mono_set hsub_ab).const_mul 2))
        ((hAm a).inter (hAm b)) hpt
      dsimp only [Pi.add_apply] at hle_int
      rw [hI1, integral_add (((hint_sq (avg a)).mono_set hsub_ab).const_mul 2)
        (((hint_sq (avg b)).mono_set hsub_ab).const_mul 2),
        integral_const_mul, integral_const_mul] at hle_int
      have hma : (∫ z in A a ∩ A b, w z * (u z - avg a) ^ 2 ∂μ) ≤
          ∫ z in A a, w z * (u z - avg a) ^ 2 ∂μ :=
        setIntegral_mono_set ((hint_sq (avg a)).mono_set (hsub a))
          ((ae_restrict_iff' (hAm a)).mpr (Eventually.of_forall fun z hz =>
            mul_nonneg (hwnn z (hsub a hz)) (sq_nonneg _)))
          (Eventually.of_forall inter_subset_left)
      have hmb : (∫ z in A a ∩ A b, w z * (u z - avg b) ^ 2 ∂μ) ≤
          ∫ z in A b, w z * (u z - avg b) ^ 2 ∂μ :=
        setIntegral_mono_set ((hint_sq (avg b)).mono_set (hsub b))
          ((ae_restrict_iff' (hAm b)).mpr (Eventually.of_forall fun z hz =>
            mul_nonneg (hwnn z (hsub b hz)) (sq_nonneg _)))
          (Eventually.of_forall inter_subset_right)
      linarith
    have h4 : δ_ov * (avg a - avg b) ^ 2 ≤ 4 * C_loc * E_K := by
      have h1 := mul_le_mul_of_nonneg_right hov (sq_nonneg (avg a - avg b))
      have h2 := hloc a
      have h3 := hloc b
      have h4a := mul_le_mul_of_nonneg_left (hEK_ge a) hC
      have h4b := mul_le_mul_of_nonneg_left (hEK_ge b) hC
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith
  -- Step 2: Path bound `(avg i - avg i₀)^2 ≤ (4 * N^2 * C_loc / δ_ov) * E_K`
  have hpath : ∀ i : Fin N, (avg i - avg i₀) ^ 2 ≤ (4 * (N : ℝ) ^ 2 * C_loc / δ_ov) * E_K := by
    intro i
    obtain ⟨k, hkN, p, hp0, hplast, hpR⟩ := exists_short_path_fin (hconn i₀ i)
    have htele : avg i - avg i₀ = ∑ r : Fin k, (avg (p r.succ) - avg (p r.castSucc)) := by
      rw [← hplast, ← hp0]; exact sub_eq_sum_steps avg p
    rw [htele]
    have hcs := sq_sum_fin_le (fun r : Fin k => avg (p r.succ) - avg (p r.castSucc))
    have hsum : (∑ r : Fin k, (avg (p r.succ) - avg (p r.castSucc)) ^ 2) ≤
        (k : ℝ) * ((4 * C_loc / δ_ov) * E_K) := by
      calc
        (∑ r : Fin k, (avg (p r.succ) - avg (p r.castSucc)) ^ 2)
            ≤ ∑ _ : Fin k, (4 * C_loc / δ_ov) * E_K :=
          Finset.sum_le_sum fun r _ => by
            rw [show (avg (p r.succ) - avg (p r.castSucc)) ^ 2 =
              (avg (p r.castSucc) - avg (p r.succ)) ^ 2 by ring]
            exact hedge _ _ (hpR r)
        _ = (k : ℝ) * ((4 * C_loc / δ_ov) * E_K) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN
    have hnn_term : 0 ≤ (4 * C_loc / δ_ov) * E_K := by positivity
    calc
      (∑ r : Fin k, (avg (p r.succ) - avg (p r.castSucc))) ^ 2
          ≤ (k : ℝ) * ((k : ℝ) * ((4 * C_loc / δ_ov) * E_K)) :=
        hcs.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg k))
      _ = (k : ℝ) ^ 2 * ((4 * C_loc / δ_ov) * E_K) := by ring
      _ ≤ (N : ℝ) ^ 2 * ((4 * C_loc / δ_ov) * E_K) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2) hnn_term
      _ = (4 * (N : ℝ) ^ 2 * C_loc / δ_ov) * E_K := by ring
  -- Step 3: Global variance via `avg i₀` and subadditivity over `⋃ i, A i`
  have hmin : (∫ z in K, w z * (u z - avg_K) ^ 2 ∂μ) ≤
      ∫ z in K, w z * (u z - avg i₀) ^ 2 ∂μ :=
    weighted_variance_le_const hKm hwI hwu hwu2 hWK_pos (avg i₀)
  have hint_i0 : IntegrableOn (fun z => w z * (u z - avg i₀) ^ 2) K μ := by
    have hf : (fun z => w z * (u z - avg i₀) ^ 2) =
        fun z => (w z * u z ^ 2 - 2 * avg i₀ * (w z * u z)) + avg i₀ ^ 2 * w z := by
      funext z; ring
    rw [hf]
    exact (hwu2.sub (hwu.const_mul _)).add (hwI.const_mul _)
  have hsubadd : (∫ z in K, w z * (u z - avg i₀) ^ 2 ∂μ) ≤
      ∑ i : Fin N, ∫ z in A i, w z * (u z - avg i₀) ^ 2 ∂μ :=
    setIntegral_iUnion_fin_le hAm hint_i0 (fun z hz => mul_nonneg (hwnn z hz) (sq_nonneg _))
  have hterm : ∀ i : Fin N, (∫ z in A i, w z * (u z - avg i₀) ^ 2 ∂μ) ≤
      (C_loc + W_K * (4 * (N : ℝ) ^ 2 * C_loc / δ_ov)) * E_K := by
    intro i
    rw [weighted_variance_shift (hAm i) (hwI.mono_set (hsub i))
      (hwu.mono_set (hsub i)) (hwu2.mono_set (hsub i)) (hWi i) (avg i₀)]
    have h1 := (hloc i).trans (mul_le_mul_of_nonneg_left (hEK_ge i) hC)
    have h2 : (∫ z in A i, w z ∂μ) * (avg i₀ - avg i) ^ 2 ≤
        W_K * ((4 * (N : ℝ) ^ 2 * C_loc / δ_ov) * E_K) := by
      rw [show (avg i₀ - avg i) ^ 2 = (avg i - avg i₀) ^ 2 by ring]
      exact mul_le_mul (hWK_ge i) (hpath i) (sq_nonneg _) hWK_pos.le
    linarith
  calc
    (∫ z in K, w z * (u z - avg_K) ^ 2 ∂μ)
        ≤ ∑ i : Fin N, ∫ z in A i, w z * (u z - avg i₀) ^ 2 ∂μ := hmin.trans hsubadd
    _ ≤ ∑ _ : Fin N, (C_loc + W_K * (4 * (N : ℝ) ^ 2 * C_loc / δ_ov)) * E_K :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = ((N : ℝ) * (C_loc + W_K * (4 * (N : ℝ) ^ 2 * C_loc / δ_ov))) * E_K := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Explicit weighted Poincaré inequality on a finite connected overlapping box cover `K = ⋃ B_i`
with explicit ground-state bounds `0 < m_φ ≤ φ ≤ M_φ` and overlap volume lower bound `δ_vol > 0`. -/
theorem poincare_box_cover_weighted_explicit {N : ℕ} (hN : 0 < N) (B : Fin N → BKH3Box)
    {φ : BKH3Coordinates → ℝ} (hφ : ContinuousOn φ bkH3)
    {m_φ M_φ δ_vol : ℝ} (hm : 0 < m_φ) (hM : m_φ ≤ M_φ) (hδ : 0 < δ_vol)
    (hbounds : ∀ z ∈ ⋃ i, (B i).toSet, m_φ ≤ φ z ∧ φ z ≤ M_φ)
    (hconn : ∀ i j : Fin N,
      Relation.ReflTransGen (fun a b => δ_vol ≤ volume.real ((B a).toSet ∩ (B b).toSet)) i j) :
    let K := ⋃ i, (B i).toSet
    let yMax := ∑ i, (B i).b₃
    let C_loc := ∑ i, (B i).weightedPoincareConst m_φ M_φ
    let δ_ov := (m_φ ^ 2 / yMax ^ 3) * δ_vol
    let W_K := ∫ z in K, φ z ^ 2 / z.2 ^ 3
    let c_K := (N : ℝ) * (C_loc + W_K * (4 * (N : ℝ) ^ 2 * C_loc / δ_ov))
    0 < c_K ∧ ∀ u : BKH3Coordinates → ℝ, ContDiffOn ℝ 1 u bkH3 →
      let avg_K := (∫ z in K, φ z ^ 2 * u z / z.2 ^ 3) / W_K
      (∫ z in K, φ z ^ 2 * (u z - avg_K) ^ 2 / z.2 ^ 3) ≤
        c_K * ∫ z in K, φ z ^ 2 * bkH3EnergyDensity u z := by
  intro K yMax C_loc δ_ov W_K c_K
  let i₀ : Fin N := ⟨0, hN⟩
  have hKsub : K ⊆ bkH3 := iUnion_subset fun i => (B i).subset_bkH3
  have hKc : IsCompact K := isCompact_iUnion fun i => (B i).isCompact
  have hKm : MeasurableSet K := hKc.measurableSet
  have hyMax_ge : ∀ i, (B i).b₃ ≤ yMax := fun i =>
    Finset.single_le_sum (fun j _ => (B j).b₃_pos.le) (Finset.mem_univ i)
  have hyMax_pos : 0 < yMax := lt_of_lt_of_le (B i₀).b₃_pos (hyMax_ge i₀)
  have hMpos : 0 < M_φ := lt_of_lt_of_le hm hM
  have hCloc_ge : ∀ i, (B i).weightedPoincareConst m_φ M_φ ≤ C_loc := fun i =>
    Finset.single_le_sum (fun j _ => ((B j).weightedPoincareConst_pos hm hMpos).le) (Finset.mem_univ i)
  have hCloc_pos : 0 < C_loc :=
    lt_of_lt_of_le ((B i₀).weightedPoincareConst_pos hm hMpos) (hCloc_ge i₀)
  have hδov_pos : 0 < δ_ov := mul_pos (div_pos (sq_pos_of_pos hm) (pow_pos hyMax_pos 3)) hδ
  have hwC : ContinuousOn (fun z => φ z ^ 2 / z.2 ^ 3) K :=
    ((hφ.mono hKsub).pow 2).div (continuous_snd.pow 3).continuousOn
      (fun z hz => pow_ne_zero 3 (ne_of_gt (hKsub hz)))
  have hwI : IntegrableOn (fun z => φ z ^ 2 / z.2 ^ 3) K := hwC.integrableOn_compact hKc
  have hwnn : ∀ z ∈ K, 0 ≤ φ z ^ 2 / z.2 ^ 3 := fun z hz =>
    div_nonneg (sq_nonneg _) (pow_pos (hKsub hz) 3).le
  have hWK_nn : 0 ≤ W_K := setIntegral_nonneg hKm hwnn
  have hcK_pos : 0 < c_K := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hterm : 0 ≤ W_K * (4 * (N : ℝ) ^ 2 * C_loc / δ_ov) := by positivity
    exact mul_pos hNpos (by linarith)
  refine ⟨hcK_pos, fun u hu => ?_⟩
  have huC : ContinuousOn u K := hu.continuousOn.mono hKsub
  have hEC : ContinuousOn (fun z => φ z ^ 2 * bkH3EnergyDensity u z) K :=
    ((hφ.mono hKsub).pow 2).mul
      ((continuousOn_fin3_sum fun j =>
        ((bkH3_contDiffOn_one_partial j hu).mono hKsub).pow 2).div
        continuousOn_snd (fun z hz => ne_of_gt (hKsub hz)))
  have henn : ∀ z ∈ K, 0 ≤ φ z ^ 2 * bkH3EnergyDensity u z := fun z hz =>
    mul_nonneg (sq_nonneg _) (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hKsub hz).le)
  have hlow_w : ∀ z ∈ K, m_φ ^ 2 / yMax ^ 3 ≤ φ z ^ 2 / z.2 ^ 3 := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hz3 : 0 < z.2 ^ 3 := pow_pos ((B i).subset_bkH3 hi) 3
    have hy3 : z.2 ^ 3 ≤ yMax ^ 3 :=
      pow_le_pow_left₀ ((B i).subset_bkH3 hi).le (hi.2.2.2.trans (hyMax_ge i)) 3
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hm.le (hbounds z hz).1 2) hz3 hy3
  have hWi : ∀ i, 0 < ∫ z in (B i).toSet, φ z ^ 2 / z.2 ^ 3 := by
    intro i
    have hle : (m_φ ^ 2 / yMax ^ 3) * (B i).vol ≤ ∫ z in (B i).toSet, φ z ^ 2 / z.2 ^ 3 := by
      calc
        (m_φ ^ 2 / yMax ^ 3) * (B i).vol = ∫ _ in (B i).toSet, m_φ ^ 2 / yMax ^ 3 := by
          rw [setIntegral_const, smul_eq_mul, bkH3Box_volume_real]; ring
        _ ≤ ∫ z in (B i).toSet, φ z ^ 2 / z.2 ^ 3 :=
          setIntegral_mono_on (integrableOn_const (bkH3Box_volume_lt_top (B i)).ne)
            (hwI.mono_set (subset_iUnion (fun j => (B j).toSet) i)) (B i).measurableSet
            (fun z hz => hlow_w z (subset_iUnion (fun j => (B j).toSet) i hz))
    have hpos1 : 0 < (m_φ ^ 2 / yMax ^ 3) * (B i).vol :=
      mul_pos (div_pos (sq_pos_of_pos hm) (pow_pos hyMax_pos 3)) (B i).vol_pos
    linarith
  have hconn_w : ∀ i j : Fin N,
      Relation.ReflTransGen (fun a b => δ_ov ≤ ∫ z in (B a).toSet ∩ (B b).toSet, φ z ^ 2 / z.2 ^ 3) i j := by
    intro i j
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ (hconn i j)
    have hsub_ab : (B a).toSet ∩ (B b).toSet ⊆ K :=
      inter_subset_left.trans (subset_iUnion (fun k => (B k).toSet) a)
    have hfin_ab : volume ((B a).toSet ∩ (B b).toSet) < ⊤ :=
      lt_of_le_of_lt (measure_mono inter_subset_left) (bkH3Box_volume_lt_top (B a))
    calc
      δ_ov = (m_φ ^ 2 / yMax ^ 3) * δ_vol := rfl
      _ ≤ (m_φ ^ 2 / yMax ^ 3) * volume.real ((B a).toSet ∩ (B b).toSet) :=
        mul_le_mul_of_nonneg_left hab (div_nonneg (sq_nonneg _) (pow_pos hyMax_pos 3).le)
      _ = ∫ _ in (B a).toSet ∩ (B b).toSet, m_φ ^ 2 / yMax ^ 3 := by
        rw [setIntegral_const, smul_eq_mul]; ring
      _ ≤ ∫ z in (B a).toSet ∩ (B b).toSet, φ z ^ 2 / z.2 ^ 3 :=
        setIntegral_mono_on (integrableOn_const hfin_ab.ne) (hwI.mono_set hsub_ab)
          ((B a).measurableSet.inter (B b).measurableSet) (fun z hz => hlow_w z (hsub_ab hz))
  have hloc : ∀ i : Fin N,
      let avg_i := (∫ z in (B i).toSet, (φ z ^ 2 / z.2 ^ 3) * u z) /
        (∫ z in (B i).toSet, φ z ^ 2 / z.2 ^ 3)
      (∫ z in (B i).toSet, (φ z ^ 2 / z.2 ^ 3) * (u z - avg_i) ^ 2) ≤
        C_loc * ∫ z in (B i).toSet, φ z ^ 2 * bkH3EnergyDensity u z := by
    intro i
    have hbox := poincare_3d_box_weighted (B i) (hφ.mono (B i).subset_bkH3) hu hm
      (fun z hz => hbounds z (subset_iUnion (fun k => (B k).toSet) i hz))
    have hEnn_i : 0 ≤ ∫ z in (B i).toSet, φ z ^ 2 * bkH3EnergyDensity u z :=
      setIntegral_nonneg (B i).measurableSet
        (fun z hz => henn z (subset_iUnion (fun k => (B k).toSet) i hz))
    have hle := hbox.trans (mul_le_mul_of_nonneg_right (hCloc_ge i) hEnn_i)
    have heq1 : (fun z => φ z ^ 2 / z.2 ^ 3 * u z) = fun z => φ z ^ 2 * u z / z.2 ^ 3 := by
      funext z; ring
    have heq2 : ∀ c, (fun z => φ z ^ 2 / z.2 ^ 3 * (u z - c) ^ 2) =
        fun z => φ z ^ 2 * (u z - c) ^ 2 / z.2 ^ 3 := fun c => by funext z; ring
    simpa [heq1, heq2] using hle
  have hglue := poincare_finite_connected_cover hN (fun i => (B i).measurableSet)
    hwI ((hwC.mul huC).integrableOn_compact hKc) ((hwC.mul (huC.pow 2)).integrableOn_compact hKc)
    (hEC.integrableOn_compact hKc) hwnn henn hWi hCloc_pos.le hδov_pos hloc hconn_w
  have heq1 : (fun z => φ z ^ 2 / z.2 ^ 3 * u z) = fun z => φ z ^ 2 * u z / z.2 ^ 3 := by
    funext z; ring
  have heq2 : ∀ c, (fun z => φ z ^ 2 / z.2 ^ 3 * (u z - c) ^ 2) =
      fun z => φ z ^ 2 * (u z - c) ^ 2 / z.2 ^ 3 := fun c => by funext z; ring
  simpa [K, W_K, c_K, heq1, heq2] using hglue

/-- Weighted Poincaré inequality on any finite connected overlapping box cover `K = ⋃ B_i ⊆ bkH3`
with positive continuous `φ` on `bkH3` (combining Harnack pinching and box gluing). -/
theorem poincare_box_cover_weighted {N : ℕ} (hN : 0 < N) (B : Fin N → BKH3Box)
    {φ : BKH3Coordinates → ℝ} (hφ : ContinuousOn φ bkH3) (hφPos : ∀ z ∈ bkH3, 0 < φ z)
    (hconn : ∀ i j : Fin N,
      Relation.ReflTransGen (fun a b => 0 < volume.real ((B a).toSet ∩ (B b).toSet)) i j) :
    let K := ⋃ i, (B i).toSet
    ∃ c_K : ℝ, 0 < c_K ∧ ∀ u : BKH3Coordinates → ℝ, ContDiffOn ℝ 1 u bkH3 →
      let avg_K := (∫ z in K, φ z ^ 2 * u z / z.2 ^ 3) / (∫ z in K, φ z ^ 2 / z.2 ^ 3)
      (∫ z in K, φ z ^ 2 * (u z - avg_K) ^ 2 / z.2 ^ 3) ≤
        c_K * ∫ z in K, φ z ^ 2 * bkH3EnergyDensity u z := by
  intro K
  let i₀ : Fin N := ⟨0, hN⟩
  have hKc : IsCompact K := isCompact_iUnion fun i => (B i).isCompact
  have hKne : K.Nonempty := (B i₀).nonempty.mono (subset_iUnion (fun i => (B i).toSet) i₀)
  have hKsub : K ⊆ bkH3 := iUnion_subset fun i => (B i).subset_bkH3
  obtain ⟨m_φ, M_φ, hm, hM, hbounds⟩ := bkH3_harnack_pinching hKc hKne hKsub hφ hφPos
  let pairs : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun p => 0 < volume.real ((B p.1).toSet ∩ (B p.2).toSet)
  have hdiag : (i₀, i₀) ∈ pairs := by
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, inter_self,
      bkH3Box_volume_real]
    exact (B i₀).vol_pos
  obtain ⟨pmin, hpmin, hmin⟩ :=
    Finset.exists_min_image pairs (fun p => volume.real ((B p.1).toSet ∩ (B p.2).toSet))
      ⟨(i₀, i₀), hdiag⟩
  let δ_vol := volume.real ((B pmin.1).toSet ∩ (B pmin.2).toSet)
  have hδ : 0 < δ_vol := (Finset.mem_filter.mp hpmin).2
  have hconn' : ∀ i j : Fin N,
      Relation.ReflTransGen (fun a b => δ_vol ≤ volume.real ((B a).toSet ∩ (B b).toSet)) i j :=
    fun i j => Relation.ReflTransGen.mono (fun a b hab =>
      hmin (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)) _ _ (hconn i j)
  obtain ⟨hcpos, hpoinc⟩ :=
    poincare_box_cover_weighted_explicit hN B hφ hm hM hδ hbounds hconn'
  exact ⟨_, hcpos, hpoinc⟩

/-! ### Section 5: IMS localization, tail-mass capture, base-gap transfer, and cover concentration -/

/-- Squared hyperbolic gradient norm `|∇_hyp g|^2 = y^2 ∑ (∂_j g)^2` in upper half-space. -/
def bkH3HypGradSq (g : BKH3Coordinates → ℝ) (z : BKH3Coordinates) : ℝ :=
  z.2 ^ 2 * ∑ j, bkH3Partial j g z ^ 2

theorem bkH3_energy_nonneg (f : BKH3Coordinates → ℝ) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    0 ≤ bkH3EnergyDensity f z :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hz)

/-- Pointwise IMS localization identity for `bkH3EnergyDensity`. -/
theorem bkH3_ims_identity {χ₀ χ₁ f : BKH3Coordinates → ℝ} {z : BKH3Coordinates} (hz : z ∈ bkH3)
    (hχ₀ : DifferentiableAt ℝ χ₀ z) (hχ₁ : DifferentiableAt ℝ χ₁ z)
    (hf : DifferentiableAt ℝ f z)
    (hpart : (fun w => χ₀ w ^ 2 + χ₁ w ^ 2) =ᶠ[nhds z] fun _ => (1 : ℝ)) :
    bkH3EnergyDensity (fun w => χ₀ w * f w) z + bkH3EnergyDensity (fun w => χ₁ w * f w) z =
      bkH3EnergyDensity f z +
        (bkH3HypGradSq χ₀ z + bkH3HypGradSq χ₁ z) * (f z ^ 2 / z.2 ^ 3) := by
  have hsum1 : χ₀ z ^ 2 + χ₁ z ^ 2 = 1 := hpart.eq_of_nhds
  have hmul_partial : ∀ (g : BKH3Coordinates → ℝ) (hg : DifferentiableAt ℝ g z) (j : Fin 3),
      bkH3Partial j (fun w => g w * f w) z =
        bkH3Partial j g z * f z + g z * bkH3Partial j f z := by
    intro g hg j
    simp only [bkH3Partial, fderiv_fun_mul hg hf, FunLike.coe_add,
      Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have horth : ∀ j : Fin 3, χ₀ z * bkH3Partial j χ₀ z + χ₁ z * bkH3Partial j χ₁ z = 0 := by
    intro j
    have hd0 : fderiv ℝ (fun w => χ₀ w ^ 2 + χ₁ w ^ 2) z = 0 := by
      rw [hpart.fderiv_eq, fderiv_const_apply]
    have hcomp : fderiv ℝ (fun w => χ₀ w ^ 2 + χ₁ w ^ 2) z (bkH3Basis j) =
        2 * (χ₀ z * bkH3Partial j χ₀ z + χ₁ z * bkH3Partial j χ₁ z) := by
      erw [fderiv_fun_add (hχ₀.pow 2) (hχ₁.pow 2)]
      simp only [bkH3Partial, fderiv_pow 2 hχ₀, fderiv_pow 2 hχ₁,
        FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
      norm_num
      ring
    rw [hd0, zero_apply] at hcomp
    linarith
  have hcoord : ∀ j : Fin 3,
      bkH3Partial j (fun w => χ₀ w * f w) z ^ 2 + bkH3Partial j (fun w => χ₁ w * f w) z ^ 2 =
        bkH3Partial j f z ^ 2 +
          (bkH3Partial j χ₀ z ^ 2 + bkH3Partial j χ₁ z ^ 2) * f z ^ 2 := by
    intro j
    rw [hmul_partial χ₀ hχ₀ j, hmul_partial χ₁ hχ₁ j]
    have h1 : (bkH3Partial j χ₀ z * f z + χ₀ z * bkH3Partial j f z) ^ 2 +
        (bkH3Partial j χ₁ z * f z + χ₁ z * bkH3Partial j f z) ^ 2 -
        (bkH3Partial j f z ^ 2 + (bkH3Partial j χ₀ z ^ 2 + bkH3Partial j χ₁ z ^ 2) * f z ^ 2) =
        (χ₀ z ^ 2 + χ₁ z ^ 2 - 1) * bkH3Partial j f z ^ 2 +
        2 * f z * bkH3Partial j f z * (χ₀ z * bkH3Partial j χ₀ z + χ₁ z * bkH3Partial j χ₁ z) := by
      ring
    rw [hsum1, horth j] at h1
    linarith
  unfold bkH3EnergyDensity bkH3HypGradSq
  rw [← add_div, ← Finset.sum_add_distrib]
  simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [Finset.sum_add_distrib]
  have hzne : z.2 ≠ 0 := ne_of_gt hz
  field_simp [hzne]

/-- Tail-mass capture: any monotone measurable exhaustion of `D₁` captures arbitrarily close to
the full ground-state mass. -/
theorem bkH3_tail_mass_capture {D₁ : Set BKH3Coordinates} (hD₁m : MeasurableSet D₁)
    {φ : BKH3Coordinates → ℝ}
    (hφInt : IntegrableOn (fun z => φ z * φ z / z.2 ^ 3) D₁)
    {K : ℕ → Set BKH3Coordinates} (hKm : ∀ n, MeasurableSet (K n))
    (hKmono : Monotone K) (hKunion : (⋃ n, K n) = D₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (∫ z in D₁ \ K n, φ z * φ z / z.2 ^ 3) < ε := by
  let F : BKH3Coordinates → ℝ := fun z => φ z * φ z / z.2 ^ 3
  let G : ℕ → BKH3Coordinates → ℝ := fun n => (D₁ \ K n).indicator F
  have ht : Tendsto (fun n => ∫ z in D₁, G n z) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _ in D₁, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun z => ‖F z‖) ?_ hφInt.norm ?_ ?_
    · intro n
      exact hφInt.aestronglyMeasurable.indicator (hD₁m.diff (hKm n))
    · intro n
      exact Eventually.of_forall fun z => norm_indicator_le_norm_self F z
    · filter_upwards [ae_restrict_mem hD₁m] with z hz
      rw [← hKunion] at hz
      obtain ⟨N, hN⟩ := mem_iUnion.mp hz
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hzn : z ∈ K n := hKmono hn hN
      simp [G, Set.indicator_of_notMem (show z ∉ D₁ \ K n from fun h => h.2 hzn)]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht ε hε)
  refine ⟨N, ?_⟩
  have hdist := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at hdist
  have heq : (∫ z in D₁, G N z) = ∫ z in D₁ \ K N, F z := by
    dsimp [G]
    rw [setIntegral_indicator (hD₁m.diff (hKm N)), inter_eq_right.mpr sdiff_subset]
  rw [heq] at hdist
  exact (le_abs_self _).trans_lt hdist

/-- Shared core-mass bound from orthogonality `f ⊥ φ`, weighted Poincaré on `K`, and the
ground-state inequality on `K`. -/
private theorem bkH3_core_mass_le_of_poincare_orth {D₁ K : Set BKH3Coordinates}
    (hD₁m : MeasurableSet D₁) (hD₁sub : D₁ ⊆ bkH3) (hKm : MeasurableSet K) (hKsub : K ⊆ D₁)
    {φ f : BKH3Coordinates → ℝ} (hφPos : ∀ z ∈ bkH3, 0 < φ z)
    (hφInt : IntegrableOn (fun z => φ z * φ z / z.2 ^ 3) D₁)
    (hfInt : IntegrableOn (fun z => f z * f z / z.2 ^ 3) D₁)
    (hfφInt : IntegrableOn (fun z => f z * φ z / z.2 ^ 3) D₁)
    (hWK : 0 < ∫ z in K, φ z ^ 2 / z.2 ^ 3)
    (horth : bkH3ScalarProduct D₁ f φ = 0)
    {c_K Δ : ℝ} (hcK : 0 ≤ c_K)
    (hpoinc :
      let u := fun z => f z / φ z
      let avg_K := (∫ z in K, φ z ^ 2 * u z / z.2 ^ 3) / (∫ z in K, φ z ^ 2 / z.2 ^ 3)
      (∫ z in K, φ z ^ 2 * (u z - avg_K) ^ 2 / z.2 ^ 3) ≤
        c_K * ∫ z in K, φ z ^ 2 * bkH3EnergyDensity u z)
    (hgs : (∫ z in K, φ z ^ 2 * bkH3EnergyDensity (fun z => f z / φ z) z) ≤ Δ) :
    (∫ z in K, f z * f z / z.2 ^ 3) ≤
      c_K * Δ + ((∫ z in D₁ \ K, φ z * φ z / z.2 ^ 3) / (∫ z in K, φ z ^ 2 / z.2 ^ 3)) *
        (∫ z in D₁ \ K, f z * f z / z.2 ^ 3) := by
  let u := fun z => f z / φ z
  let W_K := ∫ z in K, φ z ^ 2 / z.2 ^ 3
  let W_E := ∫ z in D₁ \ K, φ z * φ z / z.2 ^ 3
  let avg_K := (∫ z in K, φ z ^ 2 * u z / z.2 ^ 3) / W_K
  have hKbk : K ⊆ bkH3 := hKsub.trans hD₁sub
  have hu_eq : ∀ z ∈ K, φ z ^ 2 * u z / z.2 ^ 3 = f z * φ z / z.2 ^ 3 := fun z hz => by
    dsimp [u]; field_simp [(hφPos z (hKbk hz)).ne']
  have hu2_eq : ∀ z ∈ K, (φ z ^ 2 / z.2 ^ 3) * u z ^ 2 = f z * f z / z.2 ^ 3 := fun z hz => by
    dsimp [u]; field_simp [(hφPos z (hKbk hz)).ne']
  have hφsq_eq : (fun z : BKH3Coordinates => φ z ^ 2 / z.2 ^ 3) =
      fun z => φ z * φ z / z.2 ^ 3 := by funext z; ring
  have hwI : IntegrableOn (fun z => φ z ^ 2 / z.2 ^ 3) K := by
    rw [hφsq_eq]; exact hφInt.mono_set hKsub
  have hwu : IntegrableOn (fun z => (φ z ^ 2 / z.2 ^ 3) * u z) K :=
    (hfφInt.mono_set hKsub).congr_fun (fun z hz => by
      dsimp only; rw [← hu_eq z hz]; ring) hKm
  have hwu2 : IntegrableOn (fun z => (φ z ^ 2 / z.2 ^ 3) * u z ^ 2) K :=
    (hfInt.mono_set hKsub).congr_fun (fun z hz => (hu2_eq z hz).symm) hKm
  -- Orthogonal variance decomposition of `M_K = ∫_K f^2 / y^3`
  have hshift := weighted_variance_shift hKm hwI hwu hwu2 hWK 0
  have hMK_eq : (∫ z in K, f z * f z / z.2 ^ 3) =
      (∫ z in K, φ z ^ 2 * (u z - avg_K) ^ 2 / z.2 ^ 3) + W_K * avg_K ^ 2 := by
    have hL : (∫ z in K, (φ z ^ 2 / z.2 ^ 3) * (u z - 0) ^ 2) =
        ∫ z in K, f z * f z / z.2 ^ 3 :=
      setIntegral_congr_fun hKm (fun z hz => by simp [hu2_eq z hz])
    have havg_eq : (∫ z in K, (φ z ^ 2 / z.2 ^ 3) * u z) / W_K = avg_K := by
      dsimp [avg_K, W_K]
      congr 1
      exact setIntegral_congr_fun hKm (fun z _ => by ring)
    have hR : (∫ z in K, (φ z ^ 2 / z.2 ^ 3) * (u z - avg_K) ^ 2) =
        ∫ z in K, φ z ^ 2 * (u z - avg_K) ^ 2 / z.2 ^ 3 :=
      setIntegral_congr_fun hKm (fun z _ => by ring)
    dsimp only at hshift
    rw [hL, havg_eq, hR] at hshift
    linarith [show (0 - avg_K) ^ 2 = avg_K ^ 2 by ring]
  -- Bound `W_K * avg_K ^ 2` via `f ⊥ φ` and Cauchy–Schwarz on `D₁ \ K`
  have hsplit : bkH3ScalarProduct D₁ f φ =
      (∫ z in K, f z * φ z / z.2 ^ 3) + ∫ z in D₁ \ K, f z * φ z / z.2 ^ 3 := by
    unfold bkH3ScalarProduct
    rw [← setIntegral_union (disjoint_sdiff_self_right) (hD₁m.diff hKm)
      (hfφInt.mono_set hKsub) (hfφInt.mono_set sdiff_subset), union_sdiff_cancel hKsub]
  have hWK_avg : W_K * avg_K = -(∫ z in D₁ \ K, f z * φ z / z.2 ^ 3) := by
    have h1 : W_K * avg_K = ∫ z in K, f z * φ z / z.2 ^ 3 := by
      dsimp [avg_K]
      rw [mul_div_cancel₀ _ hWK.ne']
      exact setIntegral_congr_fun hKm hu_eq
    linarith [hsplit, horth]
  have hcs : (∫ z in D₁ \ K, f z * φ z / z.2 ^ 3) ^ 2 ≤
      (∫ z in D₁ \ K, f z * f z / z.2 ^ 3) * W_E := by
    have h := setIntegral_mul_sq_le (μ := volume) (S := D₁ \ K) (hD₁m.diff hKm)
      (w := fun z => (1 : ℝ) / z.2 ^ 3) (a := f) (b := φ)
      (fun z hz => div_nonneg zero_le_one (pow_pos (hD₁sub hz.1) 3).le)
      ((hfInt.mono_set sdiff_subset).congr_fun (fun z _ => by ring) (hD₁m.diff hKm))
      ((hφInt.mono_set sdiff_subset).congr_fun (fun z _ => by ring) (hD₁m.diff hKm))
      ((hfφInt.mono_set sdiff_subset).congr_fun (fun z _ => by ring) (hD₁m.diff hKm))
    have e1 : (fun z : BKH3Coordinates => 1 / z.2 ^ 3 * (f z * φ z)) =
        fun z => f z * φ z / z.2 ^ 3 := by funext z; ring
    have e2 : (fun z : BKH3Coordinates => 1 / z.2 ^ 3 * f z ^ 2) =
        fun z => f z * f z / z.2 ^ 3 := by funext z; ring
    have e3 : (fun z : BKH3Coordinates => 1 / z.2 ^ 3 * φ z ^ 2) =
        fun z => φ z * φ z / z.2 ^ 3 := by funext z; ring
    rw [e1, e2, e3] at h
    exact h
  have havg_bound : W_K * avg_K ^ 2 ≤ (W_E / W_K) * ∫ z in D₁ \ K, f z * f z / z.2 ^ 3 := by
    have hsq : W_K ^ 2 * avg_K ^ 2 ≤ (∫ z in D₁ \ K, f z * f z / z.2 ^ 3) * W_E := by
      have : (W_K * avg_K) ^ 2 = (∫ z in D₁ \ K, f z * φ z / z.2 ^ 3) ^ 2 := by
        rw [hWK_avg, neg_sq]
      linarith [show (W_K * avg_K) ^ 2 = W_K ^ 2 * avg_K ^ 2 by ring]
    rw [div_mul_eq_mul_div, le_div_iff₀ hWK]
    linarith
  have hvar_bound : (∫ z in K, φ z ^ 2 * (u z - avg_K) ^ 2 / z.2 ^ 3) ≤ c_K * Δ :=
    hpoinc.trans (mul_le_mul_of_nonneg_left hgs hcK)
  linarith [hMK_eq, hvar_bound, havg_bound]

/-- Base spectral-gap transfer (direct small-tail version): when the core `K ⊆ D₁` captures
ground-state mass `W_K > λ₀ / μ_end`, the end Hardy excess, ground-state inequality, and weighted
Poincaré inequality on `K` produce an explicit base spectral gap `η₁ > 0`. -/
theorem bkH3_base_gap_of_end_hardy_small_tail {D₁ K : Set BKH3Coordinates}
    (hD₁m : MeasurableSet D₁) (hD₁sub : D₁ ⊆ bkH3) (hKm : MeasurableSet K) (hKsub : K ⊆ D₁)
    {φ : BKH3Coordinates → ℝ} (hφPos : ∀ z ∈ bkH3, 0 < φ z)
    (hφInt : IntegrableOn (fun z => φ z * φ z / z.2 ^ 3) D₁)
    (hφNorm : bkH3ScalarProduct D₁ φ φ = 1)
    {lam₀ μ_end c_K : ℝ} (hlam_nn : 0 ≤ lam₀) (hμ_pos : 0 < μ_end) (hcK : 0 ≤ c_K)
    (htail : lam₀ < μ_end * ∫ z in K, φ z ^ 2 / z.2 ^ 3) :
    let W_K := ∫ z in K, φ z ^ 2 / z.2 ^ 3
    let η₁ := (μ_end * W_K - lam₀) / (1 + μ_end * W_K * c_K)
    0 < η₁ ∧ ∀ f : BKH3Coordinates → ℝ,
      IntegrableOn (fun z => f z * f z / z.2 ^ 3) D₁ →
      IntegrableOn (fun z => f z * φ z / z.2 ^ 3) D₁ →
      IntegrableOn (bkH3EnergyDensity f) D₁ →
      bkH3ScalarProduct D₁ f φ = 0 →
      (μ_end * ∫ z in D₁ \ K, f z * f z / z.2 ^ 3 ≤ ∫ z in D₁ \ K, bkH3EnergyDensity f z) →
      (let u := fun z => f z / φ z
       let avg_K := (∫ z in K, φ z ^ 2 * u z / z.2 ^ 3) / W_K
       (∫ z in K, φ z ^ 2 * (u z - avg_K) ^ 2 / z.2 ^ 3) ≤
         c_K * ∫ z in K, φ z ^ 2 * bkH3EnergyDensity u z) →
      ((∫ z in K, φ z ^ 2 * bkH3EnergyDensity (fun z => f z / φ z) z) ≤
        (∫ z in D₁, bkH3EnergyDensity f z) - lam₀ * bkH3ScalarProduct D₁ f f) →
      (lam₀ + η₁) * bkH3ScalarProduct D₁ f f ≤ ∫ z in D₁, bkH3EnergyDensity f z := by
  intro W_K η₁
  have hWK_pos : 0 < W_K := by
    have hmul : 0 < μ_end * W_K := lt_of_le_of_lt hlam_nn htail
    exact pos_of_mul_pos_right hmul hμ_pos.le
  have hden_pos : 0 < 1 + μ_end * W_K * c_K := by
    have h1 : 0 ≤ μ_end * W_K * c_K := by positivity
    linarith
  have hη₁_pos : 0 < η₁ := div_pos (sub_pos.mpr htail) hden_pos
  have hφsq_eq : (fun z : BKH3Coordinates => φ z ^ 2 / z.2 ^ 3) =
      fun z => φ z * φ z / z.2 ^ 3 := by funext z; ring
  have hWsum : W_K + (∫ z in D₁ \ K, φ z * φ z / z.2 ^ 3) = 1 := by
    have h1 : W_K = ∫ z in K, φ z * φ z / z.2 ^ 3 := by dsimp [W_K]; rw [hφsq_eq]
    rw [h1, ← setIntegral_union disjoint_sdiff_self_right (hD₁m.diff hKm)
      (hφInt.mono_set hKsub) (hφInt.mono_set sdiff_subset), union_sdiff_cancel hKsub]
    exact hφNorm
  refine ⟨hη₁_pos, fun f hfInt hfφInt hEInt horth hend hpoinc hgs => ?_⟩
  set M := bkH3ScalarProduct D₁ f f
  set M_K := ∫ z in K, f z * f z / z.2 ^ 3
  set M_E := ∫ z in D₁ \ K, f z * f z / z.2 ^ 3
  set Δ := (∫ z in D₁, bkH3EnergyDensity f z) - lam₀ * M
  have hMsum : M_K + M_E = M := by
    dsimp [M, M_K, M_E, bkH3ScalarProduct]
    rw [← setIntegral_union disjoint_sdiff_self_right (hD₁m.diff hKm)
      (hfInt.mono_set hKsub) (hfInt.mono_set sdiff_subset), union_sdiff_cancel hKsub]
  have hcore := bkH3_core_mass_le_of_poincare_orth hD₁m hD₁sub hKm hKsub hφPos
    hφInt hfInt hfφInt hWK_pos horth hcK hpoinc hgs
  have hWE_eq : (∫ z in D₁ \ K, φ z * φ z / z.2 ^ 3) / W_K = 1 / W_K - 1 := by
    have : (∫ z in D₁ \ K, φ z * φ z / z.2 ^ 3) = 1 - W_K := by linarith
    rw [this]; field_simp [hWK_pos.ne']
  have hM_le : M ≤ c_K * Δ + (1 / W_K) * M_E := by
    rw [← hMsum]
    have : M_K ≤ c_K * Δ + (1 / W_K - 1) * M_E := by
      simpa [M_K, M_E, W_K, hWE_eq] using hcore
    linarith
  have hE_ge : μ_end * M_E ≤ ∫ z in D₁, bkH3EnergyDensity f z :=
    hend.trans (setIntegral_mono_set hEInt
      ((ae_restrict_iff' hD₁m).mpr (Eventually.of_forall fun z hz =>
        bkH3_energy_nonneg f (hD₁sub hz)))
      (Eventually.of_forall sdiff_subset))
  have hmul_M : (μ_end * W_K) * M ≤ (μ_end * W_K * c_K) * Δ + μ_end * M_E := by
    have h1 := mul_le_mul_of_nonneg_left hM_le (mul_pos hμ_pos hWK_pos).le
    have h2 : (μ_end * W_K) * (c_K * Δ + (1 / W_K) * M_E) =
        (μ_end * W_K * c_K) * Δ + μ_end * M_E := by
      field_simp [hWK_pos.ne']
    linarith
  have hΔ_mul : (μ_end * W_K - lam₀) * M ≤ (1 + μ_end * W_K * c_K) * Δ := by
    dsimp [Δ] at *
    linarith
  have hΔ_ge : η₁ * M ≤ Δ := by
    dsimp [η₁]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    linarith
  dsimp [Δ] at hΔ_ge
  linarith

/-- Base spectral-gap transfer (IMS-localized version for any core capturing `> 3/4` of ground-state
mass, i.e., `∫_{D₁ \ K} φ^2 / y^3 < 1/4`). -/
theorem bkH3_base_gap_of_ims_and_poincare {D₁ K : Set BKH3Coordinates}
    (hD₁m : MeasurableSet D₁) (hD₁sub : D₁ ⊆ bkH3) (hKm : MeasurableSet K) (hKsub : K ⊆ D₁)
    {φ : BKH3Coordinates → ℝ} (hφPos : ∀ z ∈ bkH3, 0 < φ z)
    (hφInt : IntegrableOn (fun z => φ z * φ z / z.2 ^ 3) D₁)
    (hφNorm : bkH3ScalarProduct D₁ φ φ = 1)
    {lam₀ μ_end ε_IMS c_K : ℝ} (hgap_end : lam₀ < μ_end)
    (hε_nn : 0 ≤ ε_IMS) (hcK : 0 ≤ c_K)
    (htail : (∫ z in D₁ \ K, φ z * φ z / z.2 ^ 3) < 1 / 4)
    (hε_small : ε_IMS < (3 / 4) * (μ_end - lam₀)) :
    let W_K := ∫ z in K, φ z ^ 2 / z.2 ^ 3
    let γ := (μ_end - lam₀) - ε_IMS / W_K
    let η₁ := W_K * γ / (c_K * W_K * γ + 1 + ε_IMS * c_K)
    0 < η₁ ∧ ∀ f : BKH3Coordinates → ℝ,
      IntegrableOn (fun z => f z * f z / z.2 ^ 3) D₁ →
      IntegrableOn (fun z => f z * φ z / z.2 ^ 3) D₁ →
      IntegrableOn (bkH3EnergyDensity f) D₁ →
      bkH3ScalarProduct D₁ f φ = 0 →
      ((μ_end - lam₀) * (∫ z in D₁ \ K, f z * f z / z.2 ^ 3) ≤
        ((∫ z in D₁, bkH3EnergyDensity f z) - lam₀ * bkH3ScalarProduct D₁ f f) +
          ε_IMS * bkH3ScalarProduct D₁ f f) →
      (let u := fun z => f z / φ z
       let avg_K := (∫ z in K, φ z ^ 2 * u z / z.2 ^ 3) / W_K
       (∫ z in K, φ z ^ 2 * (u z - avg_K) ^ 2 / z.2 ^ 3) ≤
         c_K * ∫ z in K, φ z ^ 2 * bkH3EnergyDensity u z) →
      ((∫ z in K, φ z ^ 2 * bkH3EnergyDensity (fun z => f z / φ z) z) ≤
        (∫ z in D₁, bkH3EnergyDensity f z) - lam₀ * bkH3ScalarProduct D₁ f f) →
      (lam₀ + η₁) * bkH3ScalarProduct D₁ f f ≤ ∫ z in D₁, bkH3EnergyDensity f z := by
  intro W_K γ η₁
  have hφsq_eq : (fun z : BKH3Coordinates => φ z ^ 2 / z.2 ^ 3) =
      fun z => φ z * φ z / z.2 ^ 3 := by funext z; ring
  have hWsum : W_K + (∫ z in D₁ \ K, φ z * φ z / z.2 ^ 3) = 1 := by
    have h1 : W_K = ∫ z in K, φ z * φ z / z.2 ^ 3 := by
      dsimp [W_K]; rw [hφsq_eq]
    rw [h1, ← setIntegral_union disjoint_sdiff_self_right (hD₁m.diff hKm)
      (hφInt.mono_set hKsub) (hφInt.mono_set sdiff_subset), union_sdiff_cancel hKsub]
    exact hφNorm
  have hWK_gt : (3 / 4 : ℝ) < W_K := by linarith
  have hWK_pos : 0 < W_K := by linarith
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    have h1 : ε_IMS / W_K < (μ_end - lam₀) := by
      rw [div_lt_iff₀ hWK_pos]
      have h2 : (3 / 4 : ℝ) * (μ_end - lam₀) < W_K * (μ_end - lam₀) :=
        mul_lt_mul_of_pos_right hWK_gt (sub_pos.mpr hgap_end)
      linarith
    linarith
  have hden_pos : 0 < c_K * W_K * γ + 1 + ε_IMS * c_K := by
    have h1 : 0 ≤ c_K * W_K * γ := by positivity
    have h2 : 0 ≤ ε_IMS * c_K := by positivity
    linarith
  have hη₁_pos : 0 < η₁ := div_pos (mul_pos hWK_pos hγ_pos) hden_pos
  refine ⟨hη₁_pos, fun f hfInt hfφInt hEInt horth hims hpoinc hgs => ?_⟩
  set M := bkH3ScalarProduct D₁ f f
  set M_K := ∫ z in K, f z * f z / z.2 ^ 3
  set M_E := ∫ z in D₁ \ K, f z * f z / z.2 ^ 3
  set Δ := (∫ z in D₁, bkH3EnergyDensity f z) - lam₀ * M
  have hMsum : M_K + M_E = M := by
    dsimp [M, M_K, M_E, bkH3ScalarProduct]
    rw [← setIntegral_union disjoint_sdiff_self_right (hD₁m.diff hKm)
      (hfInt.mono_set hKsub) (hfInt.mono_set sdiff_subset), union_sdiff_cancel hKsub]
  have hcore := bkH3_core_mass_le_of_poincare_orth hD₁m hD₁sub hKm hKsub hφPos
    hφInt hfInt hfφInt hWK_pos horth hcK hpoinc hgs
  have hWE_eq : (∫ z in D₁ \ K, φ z * φ z / z.2 ^ 3) / W_K = 1 / W_K - 1 := by
    have : (∫ z in D₁ \ K, φ z * φ z / z.2 ^ 3) = 1 - W_K := by linarith
    rw [this]; field_simp [hWK_pos.ne']
  have hM_le : M ≤ c_K * Δ + (1 / W_K) * M_E := by
    rw [← hMsum]
    have : M_K ≤ c_K * Δ + (1 / W_K - 1) * M_E := by
      simpa [M_K, M_E, W_K, hWE_eq] using hcore
    linarith
  have hME_bound : γ * M_E ≤ (1 + ε_IMS * c_K) * Δ := by
    have h1 : ε_IMS * M ≤ ε_IMS * (c_K * Δ + (1 / W_K) * M_E) :=
      mul_le_mul_of_nonneg_left hM_le hε_nn
    dsimp [γ]
    have h2 : (μ_end - lam₀) * M_E ≤ Δ + ε_IMS * M := hims
    nlinarith [show ε_IMS * ((1 / W_K) * M_E) = (ε_IMS / W_K) * M_E by ring]
  have hM_final : (W_K * γ) * M ≤ (c_K * W_K * γ + 1 + ε_IMS * c_K) * Δ := by
    have h1 : (W_K * γ) * M ≤ (W_K * γ) * (c_K * Δ + (1 / W_K) * M_E) :=
      mul_le_mul_of_nonneg_left hM_le (mul_pos hWK_pos hγ_pos).le
    have h2 : (W_K * γ) * ((1 / W_K) * M_E) = γ * M_E := by
      field_simp [hWK_pos.ne']
    linarith
  have hΔ_ge : η₁ * M ≤ Δ := by
    dsimp [η₁]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    linarith
  dsimp [Δ] at hΔ_ge
  linarith

/-- Cover-uniform compact-core mass concentration: on any cover fundamental domain `D_q` with
lifted core `K_q ⊆ D_q`, any function with Rayleigh quotient `≤ lam₀ + η_small` (where
`lam₀ + η_small < μ_end`) concentrates a uniform positive fraction `θ₀ = (μ_end - lam₀ - η_small) / μ_end`
of its `L²` mass inside `K_q`, completely independent of `q`. -/
theorem bkH3_cover_core_concentration {lam₀ μ_end η_small : ℝ}
    (hμ_pos : 0 < μ_end) (hη_lt : lam₀ + η_small < μ_end) :
    let θ₀ := (μ_end - lam₀ - η_small) / μ_end
    0 < θ₀ ∧ ∀ (q : ℕ) [NeZero q] (D_q K_q : Set BKH3Coordinates),
      bkH3FundamentalDomain (bkAppendixH3Subgroup q) D_q →
      MeasurableSet K_q → K_q ⊆ D_q →
      ∀ f : BKH3Coordinates → ℝ,
        IntegrableOn (fun z => f z * f z / z.2 ^ 3) D_q →
        IntegrableOn (bkH3EnergyDensity f) D_q →
        (μ_end * ∫ z in D_q \ K_q, f z * f z / z.2 ^ 3 ≤
          ∫ z in D_q \ K_q, bkH3EnergyDensity f z) →
        ((∫ z in D_q, bkH3EnergyDensity f z) ≤ (lam₀ + η_small) * bkH3ScalarProduct D_q f f) →
        θ₀ * bkH3ScalarProduct D_q f f ≤ ∫ z in K_q, f z * f z / z.2 ^ 3 := by
  intro θ₀
  have hθ_pos : 0 < θ₀ := div_pos (by linarith) hμ_pos
  refine ⟨hθ_pos, fun q _ D_q K_q hDq hKqm hKqsub f hfInt hEInt hend hray => ?_⟩
  have hDqm : MeasurableSet D_q := hDq.1
  have hDqsub : D_q ⊆ bkH3 := hDq.2.1
  have hE_split : (∫ z in D_q \ K_q, bkH3EnergyDensity f z) ≤ ∫ z in D_q, bkH3EnergyDensity f z :=
    setIntegral_mono_set hEInt
      ((ae_restrict_iff' hDqm).mpr (Eventually.of_forall fun z hz =>
        bkH3_energy_nonneg f (hDqsub hz)))
      (Eventually.of_forall sdiff_subset)
  have hM_split : (∫ z in K_q, f z * f z / z.2 ^ 3) + (∫ z in D_q \ K_q, f z * f z / z.2 ^ 3) =
      bkH3ScalarProduct D_q f f := by
    unfold bkH3ScalarProduct
    rw [← setIntegral_union disjoint_sdiff_self_right (hDqm.diff hKqm)
      (hfInt.mono_set hKqsub) (hfInt.mono_set sdiff_subset), union_sdiff_cancel hKqsub]
  have hME_le : μ_end * (∫ z in D_q \ K_q, f z * f z / z.2 ^ 3) ≤
      (lam₀ + η_small) * bkH3ScalarProduct D_q f f :=
    hend.trans (hE_split.trans hray)
  have hMK_mul : (μ_end - lam₀ - η_small) * bkH3ScalarProduct D_q f f ≤
      μ_end * ∫ z in K_q, f z * f z / z.2 ^ 3 := by
    linarith [show μ_end * (∫ z in K_q, f z * f z / z.2 ^ 3) +
      μ_end * (∫ z in D_q \ K_q, f z * f z / z.2 ^ 3) =
      μ_end * bkH3ScalarProduct D_q f f by rw [← mul_add, hM_split]]
  dsimp [θ₀]
  rw [div_mul_eq_mul_div, div_le_iff₀ hμ_pos]
  linarith

end Kontorovich.ApollonianLocalGlobal
