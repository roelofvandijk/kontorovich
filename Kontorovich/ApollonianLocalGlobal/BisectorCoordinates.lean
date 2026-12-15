module

public import Kontorovich.ApollonianLocalGlobal.CoverGapDefinitions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators Matrix
open MeasureTheory

abbrev BisectorSL2 := Matrix.SpecialLinearGroup (Fin 2) ℂ
abbrev BisectorMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev BisectorSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

instance : MeasurableSpace BisectorSphere := borel _

instance : BorelSpace BisectorSphere := ⟨rfl⟩

def bisectorFrobeniusSq (g : BisectorSL2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (g i j)

def bisectorCartanDiagonal (t : ℝ) : BisectorMatrix :=
  !![↑(Real.exp (t/2)), 0; 0, ↑(Real.exp (-t/2))]

def bisectorTwistDiagonal (u : ℝ) : BisectorMatrix :=
  let z := Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I)
  !![z, 0; 0, star z]

/-- Meridional section of SU(2) over the unit sphere. The first column is
the spinor with polar half-angle and opposite azimuthal half-phases. -/
def bisectorEulerSection (x : BisectorSphere) : BisectorMatrix :=
  let v := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3) x.val
  let azimuth := Complex.arg (Complex.mk (v 0) (v 1))
  let halfPolar := Real.arccos (v 2) / 2
  let phase := Complex.exp ((azimuth / 2 : ℝ) * Complex.I)
  let a := phase * (Real.cos halfPolar : ℂ)
  let b := star phase * (Real.sin halfPolar : ℂ)
  !![a, -star b; b, star a]

/-- The two directions are the `K/M` coordinates of `k₁` and `k₂⁻¹`.
The angular data on the compact locus carry no weight in the counts. -/
structure BisectorCartan where
  left : BisectorSL2 → BisectorSphere
  right : BisectorSL2 → BisectorSphere
  radial : BisectorSL2 → ℝ
  twist : BisectorSL2 → ℝ
  radial_nonneg : ∀ g, 0 ≤ radial g
  radial_pos : ∀ g, 0 < radial g ↔ (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) ≠ 1
  twist_range : ∀ g, twist g ∈ Set.Ico (0 : ℝ) 1
  decomposition : ∀ g, 0 < radial g →
    (g : BisectorMatrix) = bisectorEulerSection (left g) *
      bisectorCartanDiagonal (radial g) * bisectorTwistDiagonal (twist g) *
      (bisectorEulerSection (right g))ᴴ

/-- Positive definite Hermitian matrices of determinant one model hyperbolic
three-space. Positivity of the leading minor suffices in dimension two. -/
def bisectorHyperbolicPoint (X : BisectorMatrix) : Prop :=
  Xᴴ = X ∧ 0 < (X 0 0).re ∧ X.det = 1

def bisectorHyperbolicAction (g : BisectorSL2) (X : BisectorMatrix) : BisectorMatrix :=
  (g : BisectorMatrix) * X * (g : BisectorMatrix)ᴴ

/-- A finite-sided fundamental polyhedron in the Hermitian model. The two
central matrices act trivially on hyperbolic space. -/
def bisectorFiniteSideDomain (Γ : Subgroup BisectorSL2) : Prop :=
  ∃ faces : Finset BisectorMatrix,
    let closed (X : BisectorMatrix) := ∀ N ∈ faces, ((N * X).trace).re ≤ 0
    let interior (X : BisectorMatrix) := ∀ N ∈ faces, ((N * X).trace).re < 0
    (∃ X, bisectorHyperbolicPoint X ∧ interior X) ∧
    (∀ X, bisectorHyperbolicPoint X → ∃ g ∈ Γ, closed (bisectorHyperbolicAction g X)) ∧
    ∀ X, bisectorHyperbolicPoint X → interior X → ∀ g ∈ Γ,
      interior (bisectorHyperbolicAction g X) →
      (g : BisectorMatrix) = 1 ∨ (g : BisectorMatrix) = -1

def bisectorCriticalExponent (Γ : Subgroup BisectorSL2) (A : BisectorCartan) : ℝ :=
  sInf {s : ℝ | Summable (fun g : Γ => Real.exp (-s * A.radial g.val))}

/-- Probability normalization of the Patterson–Sullivan measure at the
Cartan basepoint, expressed as a weak limit of the angular orbital measures. -/
def bisectorPattersonSullivan (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (δ : ℝ) (ν : Measure BisectorSphere) : Prop :=
  ∀ f : C(BisectorSphere, ℝ), Filter.Tendsto
    (fun s : ℝ => (∑' g : Γ, Real.exp (-s * A.radial g.val) * f (A.left g.val)) /
      (∑' g : Γ, Real.exp (-s * A.radial g.val)))
    (nhdsWithin δ (Set.Ioi δ)) (nhds (∫ x, f x ∂ν))

def bisectorCap (x : BisectorSphere) (r : ℝ) : Set BisectorSphere := {y | dist y x < r}

structure BisectorArc where
  start : ℝ
  length : ℝ
  length_nonneg : 0 ≤ length
  length_le_one : length ≤ 1

/-- The BK sectors used below leave the twist unrestricted. -/
def bisectorFullArc : BisectorArc := ⟨0, 1, zero_le_one, le_rfl⟩

/-- The lifted interval represents an arc in `ℝ/ℤ` with normalized Haar
length `I.length`, including arcs crossing the chart cut. -/
def bisectorArc (I : BisectorArc) : Set ℝ :=
  {u | ∃ k : ℤ, u ∈ Set.Ico (I.start + k) (I.start + k + I.length)}

/-- Antipodal point on `BisectorSphere`. -/
def sphereNeg (v : BisectorSphere) : BisectorSphere :=
  ⟨-v.val, by simp⟩

theorem sphereNeg_invol (x : BisectorSphere) : sphereNeg (sphereNeg x) = x := by
  exact Subtype.ext (neg_neg x.val)

theorem sphereNeg_cap {x y : BisectorSphere} {r : ℝ}
    (h : sphereNeg x ∈ bisectorCap y r) : x ∈ bisectorCap (sphereNeg y) r := by
  change dist (-x.val) y.val < r at h
  change dist x.val (-y.val) < r
  rwa [← dist_neg_neg x.val (-y.val), neg_neg]

/-- Count by forward and inverse endpoints. In the Euler chart the inverse
endpoint is antipodal to the raw right singular direction. See
`bisectorCartan_left_inv` in BisectorCountMain. -/
def bisectorBall (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (Φ Ψ : Set BisectorSphere) (I : BisectorArc) (T : ℝ) : Set BisectorSL2 :=
  {g | g ∈ Γ ∧ 0 < A.radial g ∧ A.left g ∈ Φ ∧ sphereNeg (A.right g) ∈ Ψ ∧
    A.twist g ∈ bisectorArc I ∧ bisectorFrobeniusSq g < T}

def bisectorShell (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (Φ Ψ : Set BisectorSphere) (I : BisectorArc) (R T : ℝ) : Set BisectorSL2 :=
  bisectorBall Γ A Φ Ψ I T ∩ {g | R ≤ bisectorFrobeniusSq g}

def bisectorCapBoundaryBound (ν : Measure BisectorSphere) (D κ : ℝ)
    (x : BisectorSphere) (r : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1 → (ν {y | |dist y x - r| ≤ h}).toReal ≤ D * h^κ

private theorem bisector_shell_error_of_ball_error (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (Φ Ψ : Set BisectorSphere) (I : BisectorArc) (M δ B θ R T : ℝ)
    (hRT : R ≤ T) (hfin : (bisectorBall Γ A Φ Ψ I T).Finite)
    (hR : |((bisectorBall Γ A Φ Ψ I R).ncard : ℝ) - M * R^δ| ≤ B * R^θ)
    (hT : |((bisectorBall Γ A Φ Ψ I T).ncard : ℝ) - M * T^δ| ≤ B * T^θ) :
    |((bisectorShell Γ A Φ Ψ I R T).ncard : ℝ) - M * (T^δ - R^δ)| ≤
      B * (T^θ + R^θ) := by
  have hsub : bisectorBall Γ A Φ Ψ I R ⊆ bisectorBall Γ A Φ Ψ I T := by
    rintro g ⟨hg, hrad, hl, hr, hI, hbound⟩
    exact ⟨hg, hrad, hl, hr, hI, hbound.trans_le hRT⟩
  have hset : bisectorShell Γ A Φ Ψ I R T =
      bisectorBall Γ A Φ Ψ I T \ bisectorBall Γ A Φ Ψ I R := by
    ext g
    constructor
    · rintro ⟨hT', hR'⟩
      exact ⟨hT', fun h => not_lt_of_ge hR' h.2.2.2.2.2⟩
    · rintro ⟨hT', hnR⟩
      obtain ⟨hg, hrad, hl, hr, hI, hbound⟩ := hT'
      exact ⟨⟨hg, hrad, hl, hr, hI, hbound⟩,
        le_of_not_gt fun h => hnR ⟨hg, hrad, hl, hr, hI, h⟩⟩
  have hcard := Set.ncard_sdiff_add_ncard_of_subset hsub hfin
  rw [← hset] at hcard
  have hcount : ((bisectorShell Γ A Φ Ψ I R T).ncard : ℝ) =
      ((bisectorBall Γ A Φ Ψ I T).ncard : ℝ) - ((bisectorBall Γ A Φ Ψ I R).ncard : ℝ) :=
    eq_sub_of_add_eq (by exact_mod_cast hcard)
  rw [hcount]
  calc
    _ = |(((bisectorBall Γ A Φ Ψ I T).ncard : ℝ) - M * T^δ) -
      (((bisectorBall Γ A Φ Ψ I R).ncard : ℝ) - M * R^δ)| := by congr 1; ring
    _ ≤ |((bisectorBall Γ A Φ Ψ I T).ncard : ℝ) - M * T^δ| +
      |((bisectorBall Γ A Φ Ψ I R).ncard : ℝ) - M * R^δ| := by
        rw [sub_eq_add_neg, ← abs_neg (((bisectorBall Γ A Φ Ψ I R).ncard : ℝ) - M * R^δ)]
        exact abs_add_le _ _
    _ ≤ _ := by rw [mul_add]; exact add_le_add hT hR

/-- Data of (4.10) with its error exponent retained through differencing. -/
structure CapRate (A : BisectorCartan) (δ D κ : ℝ) (ν : Measure BisectorSphere) where
  c : ℝ
  θ : ℝ
  B : ℝ
  T₀ : ℝ
  hc : 0 < c
  hθ : 0 < θ
  lt : θ < δ
  hB : 0 ≤ B
  hT : 2 ≤ T₀
  count : ∀ (x y : BisectorSphere) (r u : ℝ),
      0 ≤ r → r ≤ 2 → 0 ≤ u → u ≤ 2 →
      bisectorCapBoundaryBound ν D κ x r → bisectorCapBoundaryBound ν D κ y u →
      ∀ T : ℝ, T₀ ≤ T →
      |((bisectorBall (bkAppendixH3Subgroup 1) A (bisectorCap x r) (bisectorCap y u) bisectorFullArc T).ncard : ℝ) -
        c * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal * bisectorFullArc.length * T^δ| ≤ B * T^θ

theorem CapRate.shells {A : BisectorCartan} {δ D κ : ℝ} {ν : Measure BisectorSphere}
    (b : CapRate A δ D κ ν)
    (hfinite : ∀ T : ℝ, {g : BisectorSL2 | g ∈ (bkAppendixH3Subgroup 1) ∧ bisectorFrobeniusSq g < T}.Finite) :
    let c := b.c
    let θ := b.θ
    let B := b.B
    let T₀ := b.T₀
    ∀ (x y : BisectorSphere) (r u : ℝ),
      0 ≤ r → r ≤ 2 → 0 ≤ u → u ≤ 2 →
      bisectorCapBoundaryBound ν D κ x r → bisectorCapBoundaryBound ν D κ y u →
      ∀ R T : ℝ, T₀ ≤ R → R ≤ T →
      |((bisectorShell (bkAppendixH3Subgroup 1) A (bisectorCap x r) (bisectorCap y u) bisectorFullArc R T).ncard : ℝ) -
        c * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal * bisectorFullArc.length *
          (T^δ - R^δ)| ≤ B * (T^θ + R^θ) := by
  intro c θ B T₀
  have hcount := b.count
  intro x y r u hr₀ hr₂ hu₀ hu₂ hbr hbu R T hR hRT
  have hball := hcount x y r u hr₀ hr₂ hu₀ hu₂ hbr hbu
  exact bisector_shell_error_of_ball_error (bkAppendixH3Subgroup 1) A (bisectorCap x r) (bisectorCap y u) bisectorFullArc
    (c * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal * bisectorFullArc.length)
    δ B θ R T hRT
    ((hfinite T).subset fun g hg => ⟨hg.1, hg.2.2.2.2.2⟩)
    (hball R hR) (hball T (hR.trans hRT))

/- See `inverse_endpoint_bisector_count` and `vinogradov_bisector_shells` in BisectorResult. -/
end Kontorovich.ApollonianLocalGlobal
