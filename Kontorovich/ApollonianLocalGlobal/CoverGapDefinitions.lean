module

public import Kontorovich.ApollonianLocalGlobal.GapTransfer
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The analytic transfer following BK Appendix A, specialized to the
displayed Apollonian group and to the positive scalar Laplacian on H³. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped BigOperators Classical ContDiff Matrix
open MeasureTheory

abbrev BKGaussianSL2 := Matrix.SpecialLinearGroup (Fin 2) GaussianInt
abbrev BKH3Spin := Matrix.SpecialLinearGroup (Fin 2) ℂ

def bkAppendixMatrix (i : Fin 3) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  if i = 0 then !![1, 4; 0, 1]
  else if i = 1 then !![1, 0; 1, 1]
  else !![(⟨1,2⟩ : GaussianInt), 4; 1, (⟨1,-2⟩ : GaussianInt)]

theorem bkAppendixMatrix_det (i : Fin 3) : (bkAppendixMatrix i).det = 1 := by
  fin_cases i <;> decide

def bkAppendixGenerator (i : Fin 3) : BKGaussianSL2 :=
  Matrix.SpecialLinearGroup.mk (bkAppendixMatrix i) (bkAppendixMatrix_det i)

/-- The set `{±g₁^±1, ±g₂^±1, ±g₃^±1}` in Appendix A. -/
def bkAppendixGenerators : Finset BKGaussianSL2 :=
  Finset.univ.image fun b : Fin 3 × Bool × Bool =>
    let g := if b.2.1 then (bkAppendixGenerator b.1)⁻¹ else bkAppendixGenerator b.1
    if b.2.2 then -g else g

def bkAppendixGroup : Subgroup BKGaussianSL2 :=
  Subgroup.closure (bkAppendixGenerators : Set BKGaussianSL2)

def bkGaussianLevelIdeal (q : ℕ) : Ideal GaussianInt := Ideal.span {(q : GaussianInt)}

abbrev BKGaussianResidue (q : ℕ) := GaussianInt ⧸ bkGaussianLevelIdeal q

def bkAppendixReduction (q : ℕ) :
    BKGaussianSL2 →* Matrix.SpecialLinearGroup (Fin 2) (BKGaussianResidue q) :=
  Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (bkGaussianLevelIdeal q))

/-- Every residue has representatives with both integral coordinates in
`[0,q)`. -/
theorem bkGaussianResidue_finite (q : ℕ) [NeZero q] : Finite (BKGaussianResidue q) := by
  let F : ZMod q × ZMod q → BKGaussianResidue q :=
    fun z => Ideal.Quotient.mk _ ⟨z.1.val, z.2.val⟩
  apply Finite.of_surjective F
  intro b
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := bkGaussianLevelIdeal q) b
  refine ⟨((z.re : ZMod q), (z.im : ZMod q)), ?_⟩
  unfold F
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, bkGaussianLevelIdeal, Ideal.mem_span_singleton,
    ← Int.cast_natCast q, Zsqrtd.intCast_dvd]
  constructor
  · rw [Zsqrtd.re_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  · rw [Zsqrtd.im_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp

abbrev BKAppendixQuotient (q : ℕ) := bkAppendixGroup.map (bkAppendixReduction q)

instance bkAppendixQuotient_fintype (q : ℕ) [NeZero q] : Fintype (BKAppendixQuotient q) :=
  let _ : Finite (BKGaussianResidue q) := bkGaussianResidue_finite q
  Fintype.ofFinite _

/-- The image of the symmetric generating set at level `q`. -/
def bkAppendixGeneratorsAt (q : ℕ) : Finset (BKAppendixQuotient q) :=
  (bkAppendixGenerators.subtype (· ∈ bkAppendixGroup)).image
    ((bkAppendixReduction q).subgroupMap bkAppendixGroup)

def bkAppendixSpinEmbedding : BKGaussianSL2 →* BKH3Spin :=
  Matrix.SpecialLinearGroup.map GaussianInt.toComplex

/-- The subgroup acting on H³ is the complex image of the kernel of
entrywise reduction inside the Appendix A group. -/
def bkAppendixH3Subgroup (q : ℕ) : Subgroup BKH3Spin :=
  (bkAppendixGroup ⊓ (bkAppendixReduction q).ker).map bkAppendixSpinEmbedding

abbrev BKH3Coordinates := ℂ × ℝ

def bkH3 : Set BKH3Coordinates := {z | 0 < z.2}

/-- Poincaré extension of the Möbius action to upper half-space coordinates. -/
def bkH3Act (g : BKH3Spin) (z : BKH3Coordinates) : BKH3Coordinates :=
  let b := g 1 0 * z.1 + g 1 1
  let d := ‖b‖^2 + ‖g 1 0‖^2 * z.2^2
  (((g 0 0 * z.1 + g 0 1) * star b +
      g 0 0 * star (g 1 0) * (z.2 : ℂ)^2) / (d : ℂ), z.2 / d)

def bkH3FundamentalDomain (G : Subgroup BKH3Spin) (D : Set BKH3Coordinates) : Prop :=
  MeasurableSet D ∧ D ⊆ bkH3 ∧
    ∀ᵐ z ∂volume.restrict bkH3, ∃! w, w ∈ D ∧ ∃ g : G, bkH3Act g z = w

def bkH3Invariant (G : Subgroup BKH3Spin) (f : BKH3Coordinates → ℝ) : Prop :=
  ∀ (g : G) (z : BKH3Coordinates), z ∈ bkH3 → f (bkH3Act g z) = f z

def bkH3Basis (j : Fin 3) : BKH3Coordinates :=
  if j = 0 then (1, 0) else if j = 1 then (Complex.I, 0) else (0, 1)

def bkH3Partial (j : Fin 3) (f : BKH3Coordinates → ℝ) (z : BKH3Coordinates) : ℝ :=
  fderiv ℝ f z (bkH3Basis j)

/-- Positive Laplace–Beltrami in upper half-space, for curvature minus one. -/
def bkH3Laplace (f : BKH3Coordinates → ℝ) (z : BKH3Coordinates) : ℝ :=
  -z.2^2 * (∑ j, bkH3Partial j (bkH3Partial j f) z) + z.2 * bkH3Partial 2 f z

def bkH3ScalarProduct (D : Set BKH3Coordinates) (f g : BKH3Coordinates → ℝ) : ℝ :=
  ∫ z in D, f z * g z / z.2^3

/-- The hyperbolic gradient norm squared times hyperbolic volume density,
written relative to Euclidean product volume. -/
def bkH3EnergyDensity (f : BKH3Coordinates → ℝ) (z : BKH3Coordinates) : ℝ :=
  (∑ j, bkH3Partial j f z ^2) / z.2

/- GapBaseMain gives the transfer from finite expansion to the scalar gap. -/
end Kontorovich.ApollonianLocalGlobal
