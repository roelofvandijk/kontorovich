module

public import Kontorovich.ApollonianLocalGlobal.CoverProjection
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Definitions for BK Theorem 4.4, proved in `MixingDecay.lean`. The quotient lift and
ground projection are separate from the decay of the non-ground
coefficient. The measure and spin-shell moment are supplied explicitly
when the coefficient is used in an integrated estimate. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ComplexConjugate InnerProductSpace ContDiff
open MeasureTheory

universe u

local instance {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] : NormedSpace ℝ V :=
  NormedSpace.restrictScalars ℝ ℂ V


abbrev BKSpinGroup := Matrix.SpecialLinearGroup (Fin 2) ℂ

instance : MeasurableSpace BKSpinGroup := borel BKSpinGroup


def bkSpinEntries (g : BKSpinGroup) : Fin 2 → Fin 2 → ℂ := fun i j => g i j

/-- The Frobenius norm used in BK (4.8). -/
def bkFrobenius (g : BKSpinGroup) : ℝ := Real.sqrt (∑ i, ∑ j, ‖g i j‖^2)

/-- In the Cartan parameter `t`, the squared Frobenius norm is
`2 cosh t`. This is the normalized spherical coefficient of the
complementary series, with the trivial representation at parameter 2. -/
def bkSphericalCoefficient (s : ℝ) (g : BKSpinGroup) : ℂ :=
  let z := bkFrobenius g ^ 2 / 2
  let t := Real.log (z + Real.sqrt (z^2-1))
  if t = 0 then 1 else (Real.sinh ((s-1)*t) / ((s-1)*Real.sinh t) : ℝ)

structure BKUnitaryAction (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  operator : BKSpinGroup → V ≃ₗᵢ[ℂ] V
  map_one : ∀ v, operator 1 v = v
  map_mul : ∀ g h v, operator (g*h) v = operator g (operator h v)
  strong_continuous : ∀ v, Continuous (fun g => operator g v)

/-- Smoothness is given in matrix coordinates by local smooth extensions
of the orbit map to the real vector space of matrix entries. The coefficient estimate uses
this formulation directly. -/
def bkSmoothVector {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (v : V) : Prop :=
  ∀ g : BKSpinGroup,
    ∃ (U : Set (Fin 2 → Fin 2 → ℂ)) (F : (Fin 2 → Fin 2 → ℂ) → V),
      IsOpen U ∧ bkSpinEntries g ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      ∀ h : BKSpinGroup, bkSpinEntries h ∈ U → F (bkSpinEntries h) = ρ.operator h v

/-- Fell approximation of the cyclic spherical coefficient by finite
sums of coefficients. Its negation is the complementary-series
exclusion; no numerical decay bound is part of this definition. -/
def bkWeaklyContainsSpherical {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (s : ℝ) : Prop :=
  ∀ K : Set BKSpinGroup, IsCompact K → ∀ e : ℝ, 0 < e →
    ∃ (m : ℕ) (v : Fin m → V), ∀ g ∈ K,
      ‖bkSphericalCoefficient s g - ∑ i, ⟪ρ.operator g (v i), v i⟫_ℂ‖ < e

def bkKMatrix (i : Fin 3) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℂ := Real.cos t
  let s : ℂ := Real.sin t
  if i = 0 then !![c + Complex.I*s, 0; 0, c - Complex.I*s]
  else if i = 1 then !![c, s; -s, c]
  else !![c, Complex.I*s; Complex.I*s, c]

theorem bkKMatrix_det (i : Fin 3) (t : ℝ) : (bkKMatrix i t).det = 1 := by
  have hc := Complex.sin_sq_add_cos_sq (t : ℂ)
  fin_cases i
  · norm_num [bkKMatrix, Matrix.det_fin_two_of]
    linear_combination hc - (Complex.sin (t : ℂ))^2 * Complex.I_sq
  · norm_num [bkKMatrix, Matrix.det_fin_two_of]
    linear_combination hc
  · norm_num [bkKMatrix, Matrix.det_fin_two_of]
    linear_combination hc - (Complex.sin (t : ℂ))^2 * Complex.I_sq

def bkKCurve (i : Fin 3) (t : ℝ) : BKSpinGroup :=
  Matrix.SpecialLinearGroup.mk (bkKMatrix i t) (bkKMatrix_det i t)

def bkKDerivative {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (i : Fin 3) (v : V) : V :=
  deriv (fun t : ℝ => ρ.operator (bkKCurve i t) v) 0

/-- The two derivatives are along the displayed generators of
`𝔰𝔲(2)`. Their common normalization is fixed, so replacing the
Casimir norm from Prop. 5.3 only changes an absolute constant. -/
def bkSobolevTwo {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (v : V) : ℝ :=
  ‖v‖ + (∑ i, ‖bkKDerivative ρ i v‖) +
    ∑ i, ∑ j, ‖bkKDerivative ρ i (bkKDerivative ρ j v)‖

def bkMixingDecay (θ : ℝ) (g : BKSpinGroup) : ℝ :=
  bkFrobenius g ^ (-2 * (2-θ))

/-- Use the same nonnegative radial envelope in the cover and base.
For a smoothing radius `η`, the two Sobolev factors give an
`η⁻¹⁰` multiplier on the radial moment. The geometric bound on that
moment is a separate input, independent of the sharp cutoff error. -/
theorem bk_integrated_mixing_moment (μ : Measure BKSpinGroup)
    (d Θ η Cq C₁ : ℝ)
    (f fullq full₁ groundq ground₁ : BKSpinGroup → ℂ) (w : BKSpinGroup → ℝ)
    (hground : ∀ g, groundq g = d⁻¹ • ground₁ g)
    (hfullq : Integrable (fun g => f g * fullq g) μ)
    (hfull₁ : Integrable (fun g => f g * full₁ g) μ)
    (hground₁ : Integrable (fun g => f g * ground₁ g) μ)
    (hw : Integrable (fun g => w g * bkMixingDecay Θ g) μ)
    (hfw : ∀ᵐ g ∂μ, ‖f g‖ ≤ w g)
    (hq : ∀ᵐ g ∂μ, ‖fullq g - groundq g‖ ≤ Cq * η^(-(10 : ℝ)) * bkMixingDecay Θ g)
    (h₁ : ∀ᵐ g ∂μ, ‖full₁ g - ground₁ g‖ ≤ C₁ * η^(-(10 : ℝ)) * bkMixingDecay Θ g) :
    let Hq := ∫ g, f g * fullq g ∂μ
    let H₁ := ∫ g, f g * full₁ g ∂μ
    let B := ∫ g, f g * ground₁ g ∂μ
    ‖Hq - d⁻¹ • B‖ + ‖H₁ - B‖ ≤
      (Cq+C₁) * η^(-(10 : ℝ)) * (∫ g, w g * bkMixingDecay Θ g ∂μ) := by
  let m (C : ℝ) (g : BKSpinGroup) := (C * η^(-(10 : ℝ))) * (w g * bkMixingDecay Θ g)
  have hm (C : ℝ) : Integrable (m C) μ := by
    simpa only [m, smul_eq_mul] using hw.fun_smul (C * η^(-(10 : ℝ)))
  have he (C : ℝ) (full ground : BKSpinGroup → ℂ)
      (h : ∀ᵐ g ∂μ, ‖full g - ground g‖ ≤ C * η^(-(10 : ℝ)) * bkMixingDecay Θ g) :
      ∀ᵐ g ∂μ, ‖f g * (full g - ground g)‖ ≤ m C g := by
    filter_upwards [hfw, h] with g hf hg
    rw [norm_mul]
    exact (mul_le_mul hf hg (norm_nonneg _) ((norm_nonneg _).trans hf)).trans_eq (by
      dsimp [m]
      ring)
  have hi (C : ℝ) : (∫ g, m C g ∂μ) =
      (C * η^(-(10 : ℝ))) * ∫ g, w g * bkMixingDecay Θ g ∂μ :=
    integral_const_mul _ _
  have hb := cover_integrated_mixing μ d f fullq full₁ groundq ground₁ (m Cq) (m C₁)
    hground hfullq hfull₁ hground₁ (hm Cq) (hm C₁) (he Cq fullq groundq hq) (he C₁ full₁ ground₁ h₁)
  dsimp only at hb ⊢
  rw [hi Cq, hi C₁] at hb
  exact hb.trans_eq (by ring)


/-- Convert a pair of second-order bump bounds into the pointwise
coefficient envelope used by `bk_integrated_mixing_moment`. The two
bumps may have different Sobolev constants. -/
theorem bk_bump_coefficient_envelope {V : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : BKUnitaryAction V)
    (v w : V) (Θ η C A B : ℝ) (hη : 0 < η) (hC : 0 ≤ C)
    (hv : bkSobolevTwo ρ v ≤ A * η^(-(5 : ℝ)))
    (hw : bkSobolevTwo ρ w ≤ B * η^(-(5 : ℝ)))
    (hcoeff : ∀ g, ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤
      C * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay Θ g) :
    ∀ g, ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤ (C*A*B) * η^(-(10 : ℝ)) * bkMixingDecay Θ g := by
  intro g
  have hSv : 0 ≤ bkSobolevTwo ρ v := by unfold bkSobolevTwo; positivity
  have hSw : 0 ≤ bkSobolevTwo ρ w := by unfold bkSobolevTwo; positivity
  have hdecay : 0 ≤ bkMixingDecay Θ g := by unfold bkMixingDecay bkFrobenius; positivity
  have hmul : C * bkSobolevTwo ρ v * bkSobolevTwo ρ w ≤
      C * (A * η^(-(5 : ℝ))) * (B * η^(-(5 : ℝ))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hv hC) hw hSw (mul_nonneg hC (hSv.trans hv))
  refine (hcoeff g).trans ((mul_le_mul_of_nonneg_right hmul hdecay).trans_eq ?_)
  have hh : η^(-(5 : ℝ)) * η^(-(5 : ℝ)) = η^(-(10 : ℝ)) := by
    rw [← Real.rpow_add hη]
    norm_num
  calc
    _ = C*A*B * (η^(-(5 : ℝ)) * η^(-(5 : ℝ))) * bkMixingDecay Θ g := by ring
    _ = _ := by rw [hh]

end Kontorovich.ApollonianLocalGlobal
