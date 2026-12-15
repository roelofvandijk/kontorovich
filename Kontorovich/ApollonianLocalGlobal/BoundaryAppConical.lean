module

public import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere
public import Kontorovich.ApollonianLocalGlobal.BoundaryAppPatterson
public import Kontorovich.ApollonianLocalGlobal.H3ConeGeometry
public import Kontorovich.ApollonianLocalGlobal.H3HalfChamber
import Kontorovich.ApollonianLocalGlobal.SpinCartan
import Kontorovich.ApollonianLocalGlobal.SpinExponent
import Kontorovich.ApollonianLocalGlobal.ChamberMoves
import Kontorovich.ApollonianLocalGlobal.H3Normalizer
import Kontorovich.ApollonianLocalGlobal.H3NorthStrip
import Kontorovich.ApollonianLocalGlobal.H3ConeSeparation
import Kontorovich.ApollonianLocalGlobal.SpinPoleCusp
import Kontorovich.ApollonianLocalGlobal.SpinCartanHeight
import Kontorovich.ApollonianLocalGlobal.BoundaryOrbit
import Kontorovich.ApollonianLocalGlobal.BoundaryWeight
import Kontorovich.ApollonianLocalGlobal.SpinEulerProjector
import Kontorovich.ApollonianLocalGlobal.H3Proper
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Apollonian cusp-atom vanishing, conical limit set full measure, thick-or-cusp
geodesic ray decomposition, and non-circular critical divergence at `δ` for
`Γ = bkAppendixH3Subgroup 1`. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open Filter MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius Topology

/-- Set of parabolic fixed points of `Γ` on `BisectorSphere`. -/
def parabolicFixedSet (Γ : Subgroup BisectorSL2) : Set BisectorSphere :=
  {p | ∃ g ∈ Γ, g.val ≠ 1 ∧ (g.val - 1) ^ 2 = 0 ∧ g.val * spinLine p = spinLine p}

/-- Cartan conical (radial) limit set of `Γ` on `BisectorSphere` with aperture `C`. -/
def conicalLimitSet (Γ : Subgroup BisectorSL2) (A : BisectorCartan) (C : ℝ) : Set BisectorSphere :=
  {z | ∀ R : ℝ, ∃ g : Γ, R ≤ A.radial g.val ∧ dist z (A.left g.val) < C * Real.exp (-A.radial g.val)}

/-- Uniform thick-part chart height bound for the Apollonian ray decomposition. -/
def apollonianThickHeight : ℝ := 1200

/-- Uniform conical aperture constant for `bkAppendixH3Subgroup 1`. -/
def apollonianConicalConst : ℝ := 6 * apollonianThickHeight ^ 2 + 1

/-! ### Section 1: Matrix & Gaussian Integrality Helpers -/

private lemma mul_conj_eq (x : ℂ) : x * (starRingEnd ℂ) x = (Complex.normSq x : ℂ) :=
  Complex.mul_conj x

private lemma mul_conj_re (x : ℂ) : (x * (starRingEnd ℂ) x).re = Complex.normSq x := by
  rw [Complex.mul_conj, Complex.ofReal_re]

private lemma sl2_inv_matrix (g : BisectorSL2) :
    ((g⁻¹ : BisectorSL2) : BisectorMatrix) = !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by
  have hmul : (g : BisectorMatrix) * !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] = 1 := by
    have hd := g.det_coe; rw [Matrix.det_fin_two] at hd
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hd
    · ring
    · ring
    · linear_combination hd
  have hL : ((g⁻¹ : BisectorSL2) : BisectorMatrix) * (g : BisectorMatrix) = 1 := by
    change ((g⁻¹ * g : BisectorSL2) : BisectorMatrix) = 1; simp
  calc ((g⁻¹ : BisectorSL2) : BisectorMatrix)
      = ((g⁻¹ : BisectorSL2) : BisectorMatrix) * ((g : BisectorMatrix) *
          !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0]) := by rw [hmul, Matrix.mul_one]
    _ = !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by
        rw [← Matrix.mul_assoc, hL, Matrix.one_mul]

private lemma action_spinLine_11_nonneg (h : BisectorSL2) (z : BisectorSphere) :
    0 ≤ (bisectorHyperbolicAction h (spinLine z) 1 1).re := by
  let B := (h : BisectorMatrix) * bisectorEulerSection z
  have hB : bisectorHyperbolicAction h (spinLine z) = B * !![1, 0; 0, 0] * Bᴴ := by
    rw [← bisectorEulerSection_projector z]
    simp [bisectorHyperbolicAction, B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hB]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private def isGaussianInt (z : ℂ) : Prop :=
  ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * Complex.I

private def isGaussianMat (M : BisectorMatrix) : Prop :=
  ∀ i j : Fin 2, isGaussianInt (M i j)

private lemma isGaussianInt_neg {z : ℂ} (hz : isGaussianInt z) : isGaussianInt (-z) := by
  obtain ⟨a, b, rfl⟩ := hz; exact ⟨-a, -b, by push_cast; ring⟩

private lemma isGaussianInt_add {z w : ℂ} (hz : isGaussianInt z) (hw : isGaussianInt w) :
    isGaussianInt (z + w) := by
  obtain ⟨a, b, rfl⟩ := hz; obtain ⟨c, d, rfl⟩ := hw; exact ⟨a + c, b + d, by push_cast; ring⟩

private lemma isGaussianInt_mul {z w : ℂ} (hz : isGaussianInt z) (hw : isGaussianInt w) :
    isGaussianInt (z * w) := by
  obtain ⟨a, b, rfl⟩ := hz; obtain ⟨c, d, rfl⟩ := hw
  refine ⟨a * c - b * d, a * d + b * c, ?_⟩
  push_cast; linear_combination (b : ℂ) * (d : ℂ) * Complex.I_sq

private lemma isGaussianInt_normSq_ge_one {z : ℂ} (hz : isGaussianInt z) (hne : z ≠ 0) :
    1 ≤ Complex.normSq z := by
  obtain ⟨a, b, rfl⟩ := hz
  have hns : Complex.normSq ((a : ℂ) + (b : ℂ) * Complex.I) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    simp [Complex.normSq_apply, sq]
  rw [hns]
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h; exact hne (by simp [h.1, h.2])
  have h1 : (1 : ℤ) ≤ a ^ 2 + b ^ 2 := by
    rcases hab with ha | hb
    · have : (1 : ℤ) ≤ a ^ 2 := by rcases lt_or_gt_of_ne ha with h | h <;> nlinarith
      nlinarith [sq_nonneg b]
    · have : (1 : ℤ) ≤ b ^ 2 := by rcases lt_or_gt_of_ne hb with h | h <;> nlinarith
      nlinarith [sq_nonneg a]
  exact_mod_cast h1

private lemma isGaussianMat_mul {M N : BisectorMatrix} (hM : isGaussianMat M)
    (hN : isGaussianMat N) : isGaussianMat (M * N) := fun i j => by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact isGaussianInt_add (isGaussianInt_mul (hM i 0) (hN 0 j))
    (isGaussianInt_mul (hM i 1) (hN 1 j))

private lemma isGaussianMat_sl2_inv {g : BisectorSL2} (hg : isGaussianMat (g : BisectorMatrix)) :
    isGaussianMat ((g⁻¹ : BisectorSL2) : BisectorMatrix) := by
  rw [sl2_inv_matrix]; intro i j; fin_cases i <;> fin_cases j
  · exact hg 1 1
  · exact isGaussianInt_neg (hg 0 1)
  · exact isGaussianInt_neg (hg 1 0)
  · exact hg 0 0

private lemma isGaussianMat_two_sl2_inv {g : BisectorSL2}
    (hg : isGaussianMat ((2 : ℂ) • (g : BisectorMatrix))) :
    isGaussianMat ((2 : ℂ) • ((g⁻¹ : BisectorSL2) : BisectorMatrix)) := by
  rw [sl2_inv_matrix]; intro i j; fin_cases i <;> fin_cases j
  · simpa using hg 1 1
  · simpa [mul_neg] using isGaussianInt_neg (hg 0 1)
  · simpa [mul_neg] using isGaussianInt_neg (hg 1 0)
  · simpa using hg 0 0

private lemma isGaussianMat_of_mem_level_one {g : BisectorSL2} (hg : g ∈ bkAppendixH3Subgroup 1) :
    isGaussianMat (g : BisectorMatrix) := by
  rw [spin_level_one] at hg; obtain ⟨k, _, rfl⟩ := hg
  intro i j; refine ⟨(k i j).re, (k i j).im, ?_⟩
  change GaussianInt.toComplex (k i j) = _
  rw [GaussianInt.toComplex_def₂]
  apply Complex.ext <;> simp

private lemma isGaussianMat_halfTranslation (b : Bool) :
    isGaussianMat (((if b then bkH3HalfTranslation else 1 : BisectorSL2) : BisectorMatrix)) := by
  cases b
  · intro i j; fin_cases i <;> fin_cases j
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 0, by simp⟩
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
  · change isGaussianMat bkH3HalfTranslation.val; rw [bkH3HalfTranslation_matrix]
    intro i j; fin_cases i <;> fin_cases j
    · exact ⟨1, 0, by simp⟩
    · exact ⟨2, 0, by norm_num⟩
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩

private lemma halfGaussian_row2_normSq_ge {g : BisectorSL2}
    (hg : isGaussianMat ((2 : ℂ) • (g : BisectorMatrix))) :
    (1 / 4 : ℝ) ≤ (((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ) 1 1).re := by
  have heq : (((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ) 1 1).re =
      Complex.normSq (g.val 1 0) + Complex.normSq (g.val 1 1) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.normSq_apply]
  rw [heq]
  have hne : g.val 1 0 ≠ 0 ∨ g.val 1 1 ≠ 0 := by
    by_contra h; push Not at h
    have hd := g.det_coe; rw [Matrix.det_fin_two, h.1, h.2] at hd; norm_num at hd
  have h4 (j : Fin 2) : Complex.normSq (((2 : ℂ) • (g : BisectorMatrix)) 1 j) =
      4 * Complex.normSq (g.val 1 j) := by simp [Complex.normSq_mul]; norm_num
  rcases hne with h0 | h1
  · have hge := isGaussianInt_normSq_ge_one (hg 1 0) (by simp [h0])
    rw [h4 0] at hge; linarith [Complex.normSq_nonneg (g.val 1 1)]
  · have hge := isGaussianInt_normSq_ge_one (hg 1 1) (by simp [h1])
    rw [h4 1] at hge; linarith [Complex.normSq_nonneg (g.val 1 0)]

/-! ### Section 2: Explicit 6-Element Cusp Symmetry Family -/

/-- The 6 explicit `A₄` spin lifts sending every cusp pair of `h3SimpleChamber` to `(2, 3)`. -/
def apollonianCuspBase : Fin 6 → BisectorSL2
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => .mk !![(1 : ℂ), -2; 1 / 2, 0] (by norm_num [Matrix.det_fin_two])
  | ⟨2, _⟩ => .mk !![(0 : ℂ), -2; 1 / 2, -1] (by norm_num [Matrix.det_fin_two])
  | ⟨3, _⟩ => .mk !![Complex.I, 0; (1 + Complex.I) / 2, -Complex.I] (by
      simp [Matrix.det_fin_two, mul_neg])
  | ⟨4, _⟩ => .mk !![Complex.I, -2 * Complex.I; 1 / 2, -1 - Complex.I] (by
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination -Complex.I_sq)
  | ⟨5, _⟩ => .mk !![0, -2 * Complex.I; -Complex.I / 2, -1] (by
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination -Complex.I_sq)

/-- The corresponding coordinate permutations in `A₄ ≤ Perm (Fin 4)`. -/
def apollonianCuspPerm : Fin 6 → Equiv.Perm (Fin 4)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  | ⟨2, _⟩ => ((Equiv.swap 0 1).trans (Equiv.swap 1 2)).trans
      ((Equiv.swap 0 1).trans (Equiv.swap 1 2))
  | ⟨3, _⟩ => (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  | ⟨4, _⟩ => ((Equiv.swap 0 2).trans (Equiv.swap 1 3)).trans
      ((Equiv.swap 0 1).trans (Equiv.swap 1 2))
  | ⟨5, _⟩ => ((Equiv.swap 0 2).trans (Equiv.swap 1 3)).trans
      (((Equiv.swap 0 1).trans (Equiv.swap 1 2)).trans ((Equiv.swap 0 1).trans (Equiv.swap 1 2)))

private lemma cuspLift_mul_spec {g h : BisectorSL2} {σ τ : Equiv.Perm (Fin 4)}
    (hg : ∀ x : RealQuad, bisectorHyperbolicAction g (encodeSpin x) = encodeSpin (x ∘ σ))
    (hh : ∀ x : RealQuad, bisectorHyperbolicAction h (encodeSpin x) = encodeSpin (x ∘ τ))
    (x : RealQuad) :
    bisectorHyperbolicAction (g * h) (encodeSpin x) = encodeSpin (x ∘ σ.trans τ) := by
  rw [bisectorHyperbolicAction_mul, hh, hg]; rfl

private lemma cuspBase1_spec (x : RealQuad) :
    bisectorHyperbolicAction (apollonianCuspBase 1) (encodeSpin x) =
      encodeSpin (x ∘ apollonianCuspPerm 1) := by
  apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    norm_num [bisectorHyperbolicAction, apollonianCuspBase, apollonianCuspPerm, encodeSpin,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Function.comp_apply,
      Equiv.swap_apply_def, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;> ring

private lemma cuspBase3_spec (x : RealQuad) :
    bisectorHyperbolicAction (apollonianCuspBase 3) (encodeSpin x) =
      encodeSpin (x ∘ apollonianCuspPerm 3) := by
  apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    norm_num [bisectorHyperbolicAction, apollonianCuspBase, apollonianCuspPerm, encodeSpin,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Function.comp_apply,
      Equiv.swap_apply_def, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;> ring

/-- Each `apollonianCuspBase s` permutes the Descartes coordinates by `apollonianCuspPerm s`. -/
theorem apollonianCuspBase_action (s : Fin 6) (x : RealQuad) :
    bisectorHyperbolicAction (apollonianCuspBase s) (encodeSpin x) =
      encodeSpin (x ∘ apollonianCuspPerm s) := by
  have h2 : apollonianCuspBase 2 = apollonianCuspBase 1 * apollonianCuspBase 1 := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [apollonianCuspBase, Matrix.mul_apply, Fin.sum_univ_two]
  have h4 : apollonianCuspBase 4 = apollonianCuspBase 3 * apollonianCuspBase 1 := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [apollonianCuspBase, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
  have h5 : apollonianCuspBase 5 = apollonianCuspBase 3 * apollonianCuspBase 2 := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [apollonianCuspBase, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
  match s with
  | ⟨0, _⟩ => exact bisectorHyperbolicAction_one _
  | ⟨1, _⟩ => exact cuspBase1_spec x
  | ⟨2, _⟩ =>
    change bisectorHyperbolicAction (apollonianCuspBase 2) (encodeSpin x) = _
    rw [h2]; exact cuspLift_mul_spec cuspBase1_spec cuspBase1_spec x
  | ⟨3, _⟩ => exact cuspBase3_spec x
  | ⟨4, _⟩ =>
    change bisectorHyperbolicAction (apollonianCuspBase 4) (encodeSpin x) = _
    rw [h4]; exact cuspLift_mul_spec cuspBase3_spec cuspBase1_spec x
  | ⟨5, _⟩ =>
    change bisectorHyperbolicAction (apollonianCuspBase 5) (encodeSpin x) = _
    rw [h5, h2]
    exact cuspLift_mul_spec cuspBase3_spec (cuspLift_mul_spec cuspBase1_spec cuspBase1_spec) x

/-- Every unordered distinct pair `{i, j} ⊆ Fin 4` is hit by `{σ 2, σ 3}` for some `s : Fin 6`. -/
theorem apollonianCuspBase_pair (i j : Fin 4) (hij : i ≠ j) :
    ∃ s : Fin 6, (apollonianCuspPerm s 2 = i ∧ apollonianCuspPerm s 3 = j) ∨
      (apollonianCuspPerm s 2 = j ∧ apollonianCuspPerm s 3 = i) := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩

/-- Conjugation by `apollonianCuspBase s` preserves `bkAppendixH3Subgroup 1`. -/
theorem apollonianCuspBase_conj_mem (s : Fin 6) {a : BisectorSL2}
    (ha : a ∈ bkAppendixH3Subgroup 1) :
    apollonianCuspBase s * a * (apollonianCuspBase s)⁻¹ ∈ bkAppendixH3Subgroup 1 :=
  h3LevelOne_conj_mem (apollonianCuspBase s) (apollonianCuspPerm s) (apollonianCuspBase_action s) ha

/-- Conjugation by `(apollonianCuspBase s)⁻¹` preserves `bkAppendixH3Subgroup 1`. -/
theorem apollonianCuspBase_inv_conj_mem (s : Fin 6) {a : BisectorSL2}
    (ha : a ∈ bkAppendixH3Subgroup 1) :
    (apollonianCuspBase s)⁻¹ * a * apollonianCuspBase s ∈ bkAppendixH3Subgroup 1 := by
  simpa only [inv_inv] using h3LevelOne_conj_mem (apollonianCuspBase s)⁻¹
    (apollonianCuspPerm s).symm
    (bisectorHyperbolicAction_inv_perm _ _ (apollonianCuspBase_action s)) ha

private lemma cuspSym_inv_conj_mem (s : Fin 6) (b : Bool) {a : BisectorSL2}
    (ha : a ∈ bkAppendixH3Subgroup 1) :
    (apollonianCuspBase s * (if b then bkH3HalfTranslation else 1))⁻¹ * a *
      (apollonianCuspBase s * (if b then bkH3HalfTranslation else 1)) ∈ bkAppendixH3Subgroup 1 := by
  have h1 := apollonianCuspBase_inv_conj_mem s ha
  cases b
  · simpa using h1
  · have h2 : bkH3HalfTranslation⁻¹ * ((apollonianCuspBase s)⁻¹ * a * apollonianCuspBase s) *
        bkH3HalfTranslation ∈ bkAppendixH3Subgroup 1 := by
      apply (bkH3HalfTranslation_conj_mem_iff _).mp; convert h1 using 1; group
    simp only [↓reduceIte]
    convert h2 using 1; group

private lemma apollonianCuspBase_two_gaussian (s : Fin 6) :
    isGaussianMat ((2 : ℂ) • (apollonianCuspBase s : BisectorMatrix)) := by
  match s with
  | ⟨0, _⟩ =>
    intro i j; fin_cases i <;> fin_cases j
    · exact ⟨2, 0, by norm_num [apollonianCuspBase]⟩
    · exact ⟨0, 0, by norm_num [apollonianCuspBase]⟩
    · exact ⟨0, 0, by norm_num [apollonianCuspBase]⟩
    · exact ⟨2, 0, by norm_num [apollonianCuspBase]⟩
  | ⟨1, _⟩ =>
    intro i j; fin_cases i <;> fin_cases j
    · exact ⟨2, 0, by norm_num [apollonianCuspBase]⟩
    · exact ⟨-4, 0, by norm_num [apollonianCuspBase]⟩
    · exact ⟨1, 0, by norm_num [apollonianCuspBase]⟩
    · exact ⟨0, 0, by norm_num [apollonianCuspBase]⟩
  | ⟨2, _⟩ =>
    intro i j; fin_cases i <;> fin_cases j
    · exact ⟨0, 0, by norm_num [apollonianCuspBase]⟩
    · exact ⟨-4, 0, by norm_num [apollonianCuspBase]⟩
    · exact ⟨1, 0, by norm_num [apollonianCuspBase]⟩
    · exact ⟨-2, 0, by norm_num [apollonianCuspBase]⟩
  | ⟨3, _⟩ =>
    intro i j; fin_cases i <;> fin_cases j
    · exact ⟨0, 2, by simp [apollonianCuspBase]⟩
    · exact ⟨0, 0, by norm_num [apollonianCuspBase]⟩
    · exact ⟨1, 1, by simp [apollonianCuspBase]; ring⟩
    · exact ⟨0, -2, by simp [apollonianCuspBase]⟩
  | ⟨4, _⟩ =>
    intro i j; fin_cases i <;> fin_cases j
    · exact ⟨0, 2, by simp [apollonianCuspBase]⟩
    · exact ⟨0, -4, by simp [apollonianCuspBase]; ring⟩
    · exact ⟨1, 0, by norm_num [apollonianCuspBase]⟩
    · exact ⟨-2, -2, by simp [apollonianCuspBase]; ring⟩
  | ⟨5, _⟩ =>
    intro i j; fin_cases i <;> fin_cases j
    · exact ⟨0, 0, by norm_num [apollonianCuspBase]⟩
    · exact ⟨0, -4, by simp [apollonianCuspBase]; ring⟩
    · exact ⟨0, -1, by simp [apollonianCuspBase]; ring⟩
    · exact ⟨-2, 0, by norm_num [apollonianCuspBase]⟩

private lemma cuspMap_two_gaussian (s : Fin 6) (b : Bool) (γ : bkAppendixH3Subgroup 1) :
    isGaussianMat ((2 : ℂ) •
      ((apollonianCuspBase s * (if b then bkH3HalfTranslation else 1) * γ.val⁻¹ : BisectorSL2) :
        BisectorMatrix)) := by
  have heq : (2 : ℂ) •
      ((apollonianCuspBase s * (if b then bkH3HalfTranslation else 1) * γ.val⁻¹ : BisectorSL2) :
        BisectorMatrix) =
      ((2 : ℂ) • (apollonianCuspBase s : BisectorMatrix)) *
        (((if b then bkH3HalfTranslation else 1 : BisectorSL2) : BisectorMatrix) *
          ((γ.val⁻¹ : BisectorSL2) : BisectorMatrix)) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mul,
      Matrix.mul_assoc]
  rw [heq]
  exact isGaussianMat_mul (apollonianCuspBase_two_gaussian s)
    (isGaussianMat_mul (isGaussianMat_halfTranslation b)
      (isGaussianMat_sl2_inv (isGaussianMat_of_mem_level_one γ.property)))

/-! ### Section 3: Parabolic Fixed Points Are Never Conical -/

private lemma orbitalPair_shift_trace (g : BisectorSL2) (p : BisectorSphere) :
    orbitalPair (bkH3Act g (0, 1)) (spinLine p) =
      (((g⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ *
        ((g⁻¹ : BisectorSL2) : BisectorMatrix) * spinLine p).trace.re := by
  have ho : ((0 : ℂ), (1 : ℝ)) ∈ bkH3 := by change (0 : ℝ) < 1; norm_num
  have hd (Y : BisectorMatrix) : (bisectorHyperbolicAction g⁻¹ Y).det = Y.det := by
    rw [bisectorHyperbolicAction, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
      g⁻¹.det_coe, star_one, one_mul, mul_one]
  have hadd : bisectorHyperbolicAction g⁻¹ (h3Chart (bkH3Act g (0, 1))) +
      bisectorHyperbolicAction g⁻¹ (spinLine p) =
      bisectorHyperbolicAction g⁻¹ (h3Chart (bkH3Act g (0, 1)) + spinLine p) := by
    simp [bisectorHyperbolicAction, Matrix.mul_add, Matrix.add_mul]
  have hcov : orbitalPair (bkH3Act g⁻¹ (bkH3Act g (0, 1)))
      (bisectorHyperbolicAction g⁻¹ (spinLine p)) = orbitalPair (bkH3Act g (0, 1)) (spinLine p) := by
    rw [orbitalPair, h3Chart_action g⁻¹ (bkH3Act_mem _ ho), hadd, hd, hd, hd, orbitalPair]
  rw [← bkH3Act_mul _ _ ho, inv_mul_cancel, bkH3Act_one ho, orbitalPair_origin_eq_trace] at hcov
  rw [← hcov, bisectorHyperbolicAction, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

private lemma orbitalPair_shift_cartan (A : BisectorCartan) (g : BisectorSL2) (p : BisectorSphere) :
    orbitalPair (bkH3Act g (0, 1)) (spinLine p) =
      Real.exp (-A.radial g) * (1 - dist (A.left g) p ^ 2 / 4) +
        Real.exp (A.radial g) * (dist (A.left g) p ^ 2 / 4) := by
  rw [orbitalPair_shift_trace]
  have hgram : ((g⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ *
      ((g⁻¹ : BisectorSL2) : BisectorMatrix) =
      (Real.exp (-A.radial g) : ℂ) • spinLine (A.left g) +
        (Real.exp (A.radial g) : ℂ) • spinLine (sphereNeg (A.left g)) := by
    have hprod : ((g⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ *
        ((g⁻¹ : BisectorSL2) : BisectorMatrix) * ((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ) = 1 := by
      have h1 : ((g⁻¹ : BisectorSL2) : BisectorMatrix) * (g : BisectorMatrix) = 1 := by
        change ((g⁻¹ * g : BisectorSL2) : BisectorMatrix) = 1; simp
      have h2 : (g : BisectorMatrix) * ((g⁻¹ : BisectorSL2) : BisectorMatrix) = 1 := by
        change ((g * g⁻¹ : BisectorSL2) : BisectorMatrix) = 1; simp
      calc _ = ((g⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ *
            (((g⁻¹ : BisectorSL2) : BisectorMatrix) * (g : BisectorMatrix)) * (g : BisectorMatrix)ᴴ := by
            simp [Matrix.mul_assoc]
        _ = ((g : BisectorMatrix) * ((g⁻¹ : BisectorSL2) : BisectorMatrix))ᴴ := by
            rw [h1, Matrix.mul_one, Matrix.conjTranspose_mul]
        _ = 1 := by rw [h2, Matrix.conjTranspose_one]
    have hid : ((Real.exp (-A.radial g) : ℂ) • spinLine (A.left g) +
        (Real.exp (A.radial g) : ℂ) • spinLine (sphereNeg (A.left g))) *
        ((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ) = 1 := by
      rw [bisectorCartan_left_gram A g]
      have hs1 : spinLine (A.left g) * spinLine (A.left g) = spinLine (A.left g) := by
        rw [← bisectorEulerSection_projector (A.left g)]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (bisectorEulerSection (A.left g))ᴴ,
          (bisectorEulerSection_unitary _).2, Matrix.one_mul]
        have hJ : (!![1, 0; 0, 0] : BisectorMatrix) * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        rw [← Matrix.mul_assoc (!![1, 0; 0, 0] : BisectorMatrix) (!![1, 0; 0, 0] : BisectorMatrix), hJ]
      rw [spinLine_neg]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_sub, sub_mul,
        mul_one, one_mul, hs1, sub_self, smul_zero, add_zero, zero_add, sub_zero]
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        Complex.ofReal_one, one_smul, one_smul, add_sub_cancel]
    have hdet : IsUnit ((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, g.det_coe,
        Matrix.det_conjTranspose, g.det_coe, star_one, mul_one]; exact isUnit_one
    exact hdet.mul_left_inj.mp (hprod.trans hid.symm)
  rw [hgram, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, spinLine_mul_trace_re,
    show (spinLine (sphereNeg (A.left g)) * spinLine p).trace.re = dist (A.left g) p ^ 2 / 4 by
      rw [Matrix.trace_mul_comm, spinLine_mul_neg_trace_re, dist_comm]]

private lemma parabolic_nilpotent_upper {u : BisectorSL2} (hun : u.val ≠ 1)
    (hu2 : (u.val - 1) ^ 2 = 0) {p : BisectorSphere} (hup : u.val * spinLine p = spinLine p) :
    let E := bisectorEulerSection p
    let M := Eᴴ * (u.val - 1) * E
    M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 0 1 ≠ 0 := by
  intro E M
  have hE := bisectorEulerSection_unitary p
  have hE1' : E * Eᴴ = 1 := hE.1
  have hE2' : Eᴴ * E = 1 := hE.2
  have hEz : E * !![1, 0; 0, 0] * Eᴴ = spinLine p := bisectorEulerSection_projector p
  have hN_E : M * !![1, 0; 0, 0] = 0 := by
    have hE1 : E * !![1, 0; 0, 0] = spinLine p * E := by
      calc E * !![1, 0; 0, 0] = E * !![1, 0; 0, 0] * (Eᴴ * E) := by rw [hE2', Matrix.mul_one]
        _ = (E * !![1, 0; 0, 0] * Eᴴ) * E := by simp only [Matrix.mul_assoc]
        _ = spinLine p * E := by rw [hEz]
    calc M * !![1, 0; 0, 0] = Eᴴ * ((u.val - 1) * (E * !![1, 0; 0, 0])) := by
          simp only [M, Matrix.mul_assoc]
      _ = Eᴴ * (((u.val - 1) * spinLine p) * E) := by rw [hE1, Matrix.mul_assoc]
      _ = 0 := by rw [show (u.val - 1) * spinLine p = 0 by simp [sub_mul, hup],
          Matrix.zero_mul, Matrix.mul_zero]
  have hM2 : M ^ 2 = 0 := by
    rw [pow_two]
    calc M * M = Eᴴ * ((u.val - 1) * (E * Eᴴ) * (u.val - 1)) * E := by simp only [M, Matrix.mul_assoc]
      _ = Eᴴ * (u.val - 1) ^ 2 * E := by rw [hE1', Matrix.mul_one, ← pow_two]
      _ = 0 := by rw [hu2, Matrix.mul_zero, Matrix.zero_mul]
  have h00 : M 0 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun X : BisectorMatrix => X 0 0) hN_E
  have h10 : M 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun X : BisectorMatrix => X 1 0) hN_E
  have h11 : M 1 1 = 0 := by
    have h := congrArg (fun X : BisectorMatrix => X 1 1) hM2
    rw [pow_two] at h; simp [Matrix.mul_apply, Fin.sum_univ_two, h10] at h
    exact sq_eq_zero_iff.mp (by simpa [sq] using h)
  refine ⟨h00, h10, h11, fun h01 => hun (sub_eq_zero.mp ?_)⟩
  have hM0 : M = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, h11, h01]
  calc u.val - 1 = (E * Eᴴ) * (u.val - 1) * (E * Eᴴ) := by rw [hE1', Matrix.one_mul, Matrix.mul_one]
    _ = E * M * Eᴴ := by simp only [M, Matrix.mul_assoc]
    _ = 0 := by rw [hM0, Matrix.mul_zero, Matrix.zero_mul]

private lemma parabolic_spinLine_gaussian_vec {u : BisectorSL2}
    (hu : u ∈ bkAppendixH3Subgroup 1) (hun : u.val ≠ 1) (hu2 : (u.val - 1) ^ 2 = 0)
    {p : BisectorSphere} (hup : u.val * spinLine p = spinLine p) :
    ∃ v : Fin 2 → ℂ, (v 0 ≠ 0 ∨ v 1 ≠ 0) ∧ isGaussianInt (v 0) ∧ isGaussianInt (v 1) ∧
      let nv := Complex.normSq (v 0) + Complex.normSq (v 1)
      0 < nv ∧ ∀ i j : Fin 2, spinLine p i j = ((nv⁻¹ : ℝ) : ℂ) * (v i * star (v j)) := by
  let N : BisectorMatrix := u.val - 1
  have hN_g : isGaussianMat N := fun i j => by
    change isGaussianInt (u.val i j - (1 : BisectorMatrix) i j)
    rw [sub_eq_add_neg]
    refine isGaussianInt_add (isGaussianMat_of_mem_level_one hu i j) (isGaussianInt_neg ?_)
    fin_cases i <;> fin_cases j
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 0, by simp⟩
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
  have hcol : ∃ j₀ : Fin 2, N 0 j₀ ≠ 0 ∨ N 1 j₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hun (sub_eq_zero.mp (Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j
      · exact (h 0).1
      · exact (h 1).1
      · exact (h 0).2
      · exact (h 1).2))
  obtain ⟨j₀, hj₀⟩ := hcol
  let v : Fin 2 → ℂ := fun i => N i j₀
  have hNv (i : Fin 2) : N i 0 * v 0 + N i 1 * v 1 = 0 := by
    simpa [N, pow_two, Matrix.mul_apply, Fin.sum_univ_two, v] using
      congrArg (fun M : BisectorMatrix => M i j₀) hu2
  let E := bisectorEulerSection p
  have hE := bisectorEulerSection_unitary p
  obtain ⟨hM00, _, _, hM01⟩ := parabolic_nilpotent_upper hun hu2 hup
  let w : Fin 2 → ℂ := fun i => Eᴴ i 0 * v 0 + Eᴴ i 1 * v 1
  have hw1 : w 1 = 0 := by
    have hE1' : E * Eᴴ = 1 := hE.1
    have hm : Eᴴ * N = (Eᴴ * N * E) * Eᴴ := by
      calc Eᴴ * N = Eᴴ * N * (E * Eᴴ) := by rw [hE1', Matrix.mul_one]
        _ = (Eᴴ * N * E) * Eᴴ := by simp only [Matrix.mul_assoc]
    have h1 (k : Fin 2) : (Eᴴ * N) 0 k = (Eᴴ * N * E) 0 0 * Eᴴ 0 k + (Eᴴ * N * E) 0 1 * Eᴴ 1 k := by
      conv_lhs => rw [hm]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    have h2 : (Eᴴ * N) 0 0 * v 0 + (Eᴴ * N) 0 1 * v 1 = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination Eᴴ 0 0 * hNv 0 + Eᴴ 0 1 * hNv 1
    rw [h1 0, h1 1] at h2
    have hMw' : (Eᴴ * N * E) 0 0 * w 0 + (Eᴴ * N * E) 0 1 * w 1 = 0 := by
      dsimp only [w]; linear_combination h2
    rw [hM00, zero_mul, zero_add] at hMw'
    exact (mul_eq_zero.mp hMw').resolve_left hM01
  have hv_eq (i : Fin 2) : v i = E i 0 * w 0 := by
    have hEE (a b : Fin 2) : E a 0 * Eᴴ 0 b + E a 1 * Eᴴ 1 b = (1 : BisectorMatrix) a b := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun X : BisectorMatrix => X a b) hE.1
    have hcalc : E i 0 * w 0 + E i 1 * w 1 = v i := by
      dsimp only [w]
      fin_cases i
      · have hi0 := hEE 0 0; have hi1 := hEE 0 1
        simp only [Matrix.one_apply, ite_true, ite_false, show (0 : Fin 2) ≠ 1 by decide] at hi0 hi1
        change E 0 0 * (Eᴴ 0 0 * v 0 + Eᴴ 0 1 * v 1) + E 0 1 * (Eᴴ 1 0 * v 0 + Eᴴ 1 1 * v 1) = v 0
        linear_combination v 0 * hi0 + v 1 * hi1
      · have hi0 := hEE 1 0; have hi1 := hEE 1 1
        simp only [Matrix.one_apply, ite_true, ite_false, show (1 : Fin 2) ≠ 0 by decide] at hi0 hi1
        change E 1 0 * (Eᴴ 0 0 * v 0 + Eᴴ 0 1 * v 1) + E 1 1 * (Eᴴ 1 0 * v 0 + Eᴴ 1 1 * v 1) = v 1
        linear_combination v 0 * hi0 + v 1 * hi1
    rw [hw1, mul_zero, add_zero] at hcalc; exact hcalc.symm
  have hnv : Complex.normSq (v 0) + Complex.normSq (v 1) = Complex.normSq (w 0) := by
    have hE0 : Complex.normSq (E 0 0) + Complex.normSq (E 1 0) = 1 := by
      have h := congrArg (fun X : BisectorMatrix => (X 0 0).re) hE.2
      have hz (x : ℂ) : ((starRingEnd ℂ) x * x).re = Complex.normSq x := by rw [mul_comm, mul_conj_re]
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hz] using h
    rw [hv_eq 0, hv_eq 1, Complex.normSq_mul, Complex.normSq_mul]
    linear_combination Complex.normSq (w 0) * hE0
  have hnv_pos : 0 < Complex.normSq (v 0) + Complex.normSq (v 1) := by
    rcases hj₀ with h0 | h1
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h0) (Complex.normSq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h1)
  refine ⟨v, hj₀, hN_g 0 j₀, hN_g 1 j₀, hnv_pos, fun i j => ?_⟩
  rw [← bisectorEulerSection_projector p, hv_eq i, hv_eq j, hnv]
  have hnw_ne : (Complex.normSq (w 0) : ℂ) ≠ 0 := by exact_mod_cast (hnv ▸ hnv_pos).ne'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, add_zero, mul_one, Complex.star_def, map_mul]
  calc E i 0 * (starRingEnd ℂ) (E j 0)
      = ((Complex.normSq (w 0) : ℂ)⁻¹ * (Complex.normSq (w 0) : ℂ)) *
          (E i 0 * (starRingEnd ℂ) (E j 0)) := by rw [inv_mul_cancel₀ hnw_ne, one_mul]
    _ = (((Complex.normSq (w 0))⁻¹ : ℝ) : ℂ) *
          (E i 0 * w 0 * ((starRingEnd ℂ) (E j 0) * (starRingEnd ℂ) (w 0))) := by
        rw [Complex.ofReal_inv, ← mul_conj_eq (w 0)]; ring

private lemma parabolic_orbitalPair_lower {p : BisectorSphere}
    (hp : p ∈ parabolicFixedSet (bkAppendixH3Subgroup 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : bkAppendixH3Subgroup 1,
      c ≤ orbitalPair (bkH3Act g.val (0, 1)) (spinLine p) := by
  obtain ⟨u, hu, hun, hu2, hup⟩ := hp
  obtain ⟨v, hv_ne, hv0, hv1, hnv_pos, hspin⟩ := parabolic_spinLine_gaussian_vec hu hun hu2 hup
  refine ⟨(Complex.normSq (v 0) + Complex.normSq (v 1))⁻¹, inv_pos.mpr hnv_pos, fun g => ?_⟩
  rw [orbitalPair_shift_trace]
  let A : BisectorMatrix := (g.val⁻¹ : BisectorSL2)
  let w : Fin 2 → ℂ := fun i => A i 0 * v 0 + A i 1 * v 1
  have hA_g : isGaussianMat A := isGaussianMat_sl2_inv (isGaussianMat_of_mem_level_one g.property)
  have hw_g (i : Fin 2) : isGaussianInt (w i) :=
    isGaussianInt_add (isGaussianInt_mul (hA_g i 0) hv0) (isGaussianInt_mul (hA_g i 1) hv1)
  have hw_ne : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra h; push Not at h
    have hgA : (g.val : BisectorMatrix) * A = 1 := by
      change ((g.val * g.val⁻¹ : BisectorSL2) : BisectorMatrix) = 1; simp
    have hvz (i : Fin 2) : v i = 0 := by
      have hmul : (g.val : BisectorMatrix) i 0 * w 0 + (g.val : BisectorMatrix) i 1 * w 1 = v i := by
        dsimp only [w]
        fin_cases i
        · have he0 := congrArg (fun M : BisectorMatrix => M 0 0) hgA
          have he1 := congrArg (fun M : BisectorMatrix => M 0 1) hgA
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, ite_true, ite_false,
            show (0 : Fin 2) ≠ 1 by decide] at he0 he1
          change (g.val : BisectorMatrix) 0 0 * (A 0 0 * v 0 + A 0 1 * v 1) +
            (g.val : BisectorMatrix) 0 1 * (A 1 0 * v 0 + A 1 1 * v 1) = v 0
          linear_combination v 0 * he0 + v 1 * he1
        · have he0 := congrArg (fun M : BisectorMatrix => M 1 0) hgA
          have he1 := congrArg (fun M : BisectorMatrix => M 1 1) hgA
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, ite_true, ite_false,
            show (1 : Fin 2) ≠ 0 by decide] at he0 he1
          change (g.val : BisectorMatrix) 1 0 * (A 0 0 * v 0 + A 0 1 * v 1) +
            (g.val : BisectorMatrix) 1 1 * (A 1 0 * v 0 + A 1 1 * v 1) = v 1
          linear_combination v 0 * he0 + v 1 * he1
      rw [h.1, h.2, mul_zero, mul_zero, add_zero] at hmul; exact hmul.symm
    exact hv_ne.elim (fun h0 => h0 (hvz 0)) (fun h1 => h1 (hvz 1))
  have htr : (Aᴴ * A * spinLine p).trace.re =
      (Complex.normSq (v 0) + Complex.normSq (v 1))⁻¹ * (Complex.normSq (w 0) + Complex.normSq (w 1)) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    have hdiag (i : Fin 2) : (A * spinLine p * Aᴴ) i i =
        (((Complex.normSq (v 0) + Complex.normSq (v 1))⁻¹ : ℝ) : ℂ) * (w i * (starRingEnd ℂ) (w i)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hspin, w,
        Complex.star_def, map_add, map_mul]; ring
    rw [Matrix.trace_fin_two, hdiag 0, hdiag 1, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, mul_conj_re, mul_conj_re, ← mul_add]
  rw [htr]
  have hge1 : 1 ≤ Complex.normSq (w 0) + Complex.normSq (w 1) := by
    rcases hw_ne with h0 | h1
    · linarith [isGaussianInt_normSq_ge_one (hw_g 0) h0, Complex.normSq_nonneg (w 1)]
    · linarith [isGaussianInt_normSq_ge_one (hw_g 1) h1, Complex.normSq_nonneg (w 0)]
  exact le_mul_of_one_le_right (inv_nonneg.mpr hnv_pos.le) hge1

/-- No parabolic fixed point of `bkAppendixH3Subgroup 1` lies in any conical limit set. -/
theorem parabolic_not_conical (A : BisectorCartan) {p : BisectorSphere}
    (hp : p ∈ parabolicFixedSet (bkAppendixH3Subgroup 1)) (C : ℝ) :
    p ∉ conicalLimitSet (bkAppendixH3Subgroup 1) A C := by
  intro hcon
  obtain ⟨c, hc_pos, hlow⟩ := parabolic_orbitalPair_lower hp
  let M : ℝ := 1 + (max C 0) ^ 2 / 4
  have hM_pos : 0 < M := by positivity
  let R : ℝ := Real.log (2 * M / c)
  obtain ⟨g, hR, hdist⟩ := hcon R
  have hC_pos : 0 < C := by
    by_contra h
    linarith [dist_nonneg (x := p) (y := A.left g.val),
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (Real.exp_pos (-A.radial g.val)).le]
  have hle : orbitalPair (bkH3Act g.val (0, 1)) (spinLine p) ≤ M * Real.exp (-A.radial g.val) := by
    rw [orbitalPair_shift_cartan A g.val p]
    have hsq : dist (A.left g.val) p ^ 2 ≤ (C * Real.exp (-A.radial g.val)) ^ 2 := by
      rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hdist.le 2
    have h1 : Real.exp (-A.radial g.val) * (1 - dist (A.left g.val) p ^ 2 / 4) ≤
        Real.exp (-A.radial g.val) :=
      mul_le_of_le_one_right (Real.exp_pos _).le (sub_le_self _ (by positivity))
    have h2 : Real.exp (A.radial g.val) * (dist (A.left g.val) p ^ 2 / 4) ≤
        (C ^ 2 / 4) * Real.exp (-A.radial g.val) := by
      calc Real.exp (A.radial g.val) * (dist (A.left g.val) p ^ 2 / 4)
          ≤ Real.exp (A.radial g.val) * ((C * Real.exp (-A.radial g.val)) ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (by norm_num)) (Real.exp_pos _).le
        _ = (C ^ 2 / 4) * ((Real.exp (A.radial g.val) * Real.exp (-A.radial g.val)) *
              Real.exp (-A.radial g.val)) := by ring
        _ = (C ^ 2 / 4) * Real.exp (-A.radial g.val) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hMC : C ^ 2 = (max C 0) ^ 2 := by rw [max_eq_left hC_pos.le]
    dsimp only [M]; rw [← hMC]; linarith
  have hexp : Real.exp (-A.radial g.val) ≤ c / (2 * M) := by
    have h1 : Real.exp (-A.radial g.val) ≤ Real.exp (-R) := Real.exp_le_exp.mpr (by linarith)
    rwa [Real.exp_neg R, Real.exp_log (by positivity), inv_div] at h1
  have hcontr := (hlow g).trans (hle.trans (mul_le_mul_of_nonneg_left hexp hM_pos.le))
  have hhalf : M * (c / (2 * M)) = c / 2 := by field_simp [hM_pos.ne']
  linarith

/-! ### Section 4: Geodesic Ray Thick-or-Cusp Decomposition -/

private lemma decodeSpin_half_mul_one_nonneg (b : Bool) (γ : bkAppendixH3Subgroup 1) (i : Fin 4) :
    0 ≤ decodeSpin (bisectorHyperbolicAction
      ((if b then bkH3HalfTranslation else 1) * γ.val) 1) i := by
  rcases γ with ⟨a, ha⟩
  let τ : BisectorSL2 := if b then bkH3HalfTranslation else 1
  have hγ' : τ * a * τ⁻¹ ∈ bkAppendixH3Subgroup 1 := by
    cases b
    · simp [τ, ha]
    · exact (bkH3HalfTranslation_conj_mem_iff a).mpr ha
  rw [spin_level_one] at hγ'; obtain ⟨k, hk, hk_eq⟩ := hγ'
  have hmul : τ * a = bkAppendixSpinEmbedding k * τ := by rw [hk_eq]; group
  have hH : (bisectorHyperbolicAction τ 1)ᴴ = bisectorHyperbolicAction τ 1 := by
    simp [bisectorHyperbolicAction, Matrix.conjTranspose_mul]
  rw [hmul, bisectorHyperbolicAction_mul, decodeSpin_action ⟨k, hk⟩ _ hH]
  have hM : bisectorHyperbolicAction bkH3HalfTranslation 1 = !![5, 2; 2, 1] := by
    simp only [bisectorHyperbolicAction, Matrix.mul_one, bkH3HalfTranslation_matrix]
    ext p q; fin_cases p <;> fin_cases q <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]
  apply h3_reflection_cone <;> intro j <;> cases b
  · fin_cases j <;> norm_num [τ, bisectorHyperbolicAction, decodeSpin, Matrix.one_apply]
  · change 0 ≤ decodeSpin (bisectorHyperbolicAction bkH3HalfTranslation 1) j
    rw [hM]; fin_cases j <;> norm_num [decodeSpin]
  · fin_cases j <;> norm_num [τ, bisectorHyperbolicAction, realFace, realHeight, decodeSpin,
      Matrix.one_apply]
  · change 0 ≤ realFace (decodeSpin (bisectorHyperbolicAction bkH3HalfTranslation 1)) j
    rw [hM]; fin_cases j <;> norm_num [realFace, realHeight, decodeSpin]

private lemma decodeSpin_half_mul_limit_nonneg (A : BisectorCartan) (b : Bool)
    (γ : bkAppendixH3Subgroup 1) {z : BisectorSphere}
    (hz : z ∈ boundaryAngularLimitSet (bkAppendixH3Subgroup 1) A) (i : Fin 4) :
    0 ≤ decodeSpin (bisectorHyperbolicAction
      ((if b then bkH3HalfTranslation else 1) * γ.val) (spinLine z)) i := by
  let G := bkAppendixH3Subgroup 1
  let τ : BisectorSL2 := if b then bkH3HalfTranslation else 1
  obtain ⟨U, hU, h⟩ := mapClusterPt_iff_ultrafilter.mp hz
  have H : Tendsto (fun g : G => orbitalDirection A g.val) (U : Filter G) (𝓝 (spinLine z)) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      ((orbitalDirection_limit G A (spin_height_finite 1)).mono_left hU).add
        ((boundary_spinLine_continuous.tendsto z).comp h)
  have hcont : Continuous (fun X : BisectorMatrix =>
      decodeSpin (bisectorHyperbolicAction (τ * γ.val) X) i) :=
    (by fin_cases i <;> simp only [decodeSpin] <;> fun_prop : Continuous (fun X => decodeSpin X i)).comp
      (by unfold bisectorHyperbolicAction; fun_prop)
  refine ge_of_tendsto ((hcont.tendsto (spinLine z)).comp H) (Eventually.of_forall fun g => ?_)
  have hsmul : bisectorHyperbolicAction (τ * γ.val) (orbitalDirection A g.val) =
      (Real.exp (-A.radial g.val) : ℂ) • bisectorHyperbolicAction (τ * (γ * g).val) 1 := by
    simp only [orbitalDirection, bisectorHyperbolicAction, Matrix.mul_smul, Matrix.smul_mul,
      Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, Matrix.mul_one]
  have hs (c : ℝ) (X : BisectorMatrix) : decodeSpin ((c : ℂ) • X) i = c * decodeSpin X i := by
    fin_cases i <;> simp [decodeSpin, Matrix.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.mul_im] <;> ring
  rw [Function.comp_apply, hsmul, hs]
  exact mul_nonneg (Real.exp_pos _).le (decodeSpin_half_mul_one_nonneg b (γ * g) i)

private lemma decodeSpin_half_mul_ray_nonneg (A : BisectorCartan) (b : Bool)
    (γ : bkAppendixH3Subgroup 1) {z : BisectorSphere}
    (hz : z ∈ boundaryAngularLimitSet (bkAppendixH3Subgroup 1) A) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 4) :
    0 ≤ decodeSpin (h3Chart (bkH3Act ((if b then bkH3HalfTranslation else 1) * γ.val)
      (boundaryRayPoint z t))) i := by
  let τ : BisectorSL2 := if b then bkH3HalfTranslation else 1
  rw [h3Chart_action _ (boundaryRayPoint_mem z t), h3Chart_boundaryRayPoint, spinLine_neg]
  have hdecomp : (Real.exp t : ℂ) • spinLine z + (Real.exp (-t) : ℂ) • (1 - spinLine z) =
      ((Real.exp t - Real.exp (-t) : ℝ) : ℂ) • spinLine z + (Real.exp (-t) : ℂ) • 1 := by
    rw [smul_sub, Complex.ofReal_sub, sub_smul]; abel
  have hlin : bisectorHyperbolicAction (τ * γ.val)
      (((Real.exp t - Real.exp (-t) : ℝ) : ℂ) • spinLine z + (Real.exp (-t) : ℂ) • 1) =
      ((Real.exp t - Real.exp (-t) : ℝ) : ℂ) • bisectorHyperbolicAction (τ * γ.val) (spinLine z) +
        (Real.exp (-t) : ℂ) • bisectorHyperbolicAction (τ * γ.val) 1 := by
    simp [bisectorHyperbolicAction, Matrix.mul_add, Matrix.add_mul]
  have hadd (X Y : BisectorMatrix) : decodeSpin (X + Y) i = decodeSpin X i + decodeSpin Y i := by
    fin_cases i <;> simp [decodeSpin, Matrix.add_apply, Complex.add_re, Complex.add_im] <;> ring
  have hs (c : ℝ) (X : BisectorMatrix) : decodeSpin ((c : ℂ) • X) i = c * decodeSpin X i := by
    fin_cases i <;> simp [decodeSpin, Matrix.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.mul_im] <;> ring
  rw [hdecomp, hlin, hadd, hs, hs]
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
      (decodeSpin_half_mul_limit_nonneg A b γ hz i))
    (mul_nonneg (Real.exp_pos _).le (decodeSpin_half_mul_one_nonneg b γ i))

private lemma simpleChamber_thick_or_small_pair {w : BKH3Coordinates} (hw : w ∈ h3SimpleChamber)
    (hnn : ∀ i : Fin 4, 0 ≤ decodeSpin (h3Chart w) i) :
    h3Height w ≤ 120 ∨
      ∃ i j : Fin 4, i ≠ j ∧
        decodeSpin (h3Chart w) i + decodeSpin (h3Chart w) j <
          realHeight (decodeSpin (h3Chart w)) / 64 := by
  let x := decodeSpin (h3Chart w)
  have hHpos : 0 < realHeight x := h3_simple_chamber_realHeight_pos hw
  by_cases hpair : ∀ i j : Fin 4, i ≠ j → realHeight x / 64 ≤ x i + x j
  · left
    have hdet : realHeight x ^ 2 - 2 * ∑ i : Fin 4, x i ^ 2 = 1 := by
      have hd : (encodeSpin x).det = 1 := by
        rw [encodeSpin_decodeSpin _ (h3Chart_point hw.1).1]; exact (h3Chart_point hw.1).2.2
      rw [encodeSpin_det] at hd
      have hre := congrArg Complex.re hd; simp only [Complex.ofReal_re, Complex.one_re] at hre
      rw [Fin.sum_univ_four]; linarith
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4))
      (realFace x) Finset.univ_nonempty
    have hgood (j : Fin 4) (hj : j ≠ i₀) : realHeight x / 64 ≤ realFace x j := by
      have hc : (({i₀, j} : Finset (Fin 4))ᶜ).card = 2 := by
        rw [Finset.card_compl, Finset.card_pair hj.symm, Fintype.card_fin]
      obtain ⟨k, l, hkl, hcompl⟩ := Finset.card_eq_two.mp hc
      have hsum := Finset.sum_add_sum_compl ({i₀, j} : Finset (Fin 4)) x
      rw [hcompl, Finset.sum_pair hj.symm, Finset.sum_pair hkl, h3Cone_sum_height] at hsum
      have hfp : realFace x i₀ + realFace x j = 2 * (x k + x l) := by unfold realFace; linarith
      linarith [hpair k l hkl, hmin j (Finset.mem_univ j)]
    have hrest : realHeight x / 2 ≤ ∑ j ∈ Finset.univ.erase i₀, x j := by
      have hsum := Finset.sum_erase_add Finset.univ x hi₀
      rw [h3Cone_sum_height] at hsum
      have hf0 : 0 ≤ realFace x i₀ := hw.2 i₀; unfold realFace at hf0; linarith
    have hprod : (realHeight x / 64) * (realHeight x / 2) ≤
        ∑ j ∈ Finset.univ.erase i₀, realFace x j * x j :=
      (mul_le_mul_of_nonneg_left hrest (by positivity)).trans
        ((Finset.mul_sum _ _ _).le.trans (Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_right (hgood j (Finset.ne_of_mem_erase hj)) (hnn j)))
    have htot : ∑ i : Fin 4, realFace x i * x i = 1 := by
      rw [h3Cone_sum_face_mul, show ∑ i : Fin 4, x i * x i = ∑ i : Fin 4, x i ^ 2 from
        Finset.sum_congr rfl fun i _ => (sq (x i)).symm]; linarith
    have hsplit := Finset.sum_erase_add Finset.univ (fun i => realFace x i * x i) hi₀
    have hH12 : realHeight x ≤ 12 := by nlinarith [mul_nonneg (hw.2 i₀) (hnn i₀)]
    exact (h3_simple_chamber_height_le hw).trans (by linarith)
  · right; push Not at hpair; exact hpair

private lemma simpleChamber_small_pair_cusp {w : BKH3Coordinates} (hw : w ∈ h3SimpleChamber)
    (hnn : ∀ i : Fin 4, 0 ≤ decodeSpin (h3Chart w) i) {i j : Fin 4} (hij : i ≠ j)
    (hsmall : decodeSpin (h3Chart w) i + decodeSpin (h3Chart w) j <
      realHeight (decodeSpin (h3Chart w)) / 64) :
    ∃ s : Fin 6, let u := bkH3Act (apollonianCuspBase s) w
      u ∈ h3SimpleChamber ∧ |u.1.re| ≤ 2 ∧ 0 ≤ u.1.im ∧ u.1.im ≤ 2 ∧ 10 < u.2 := by
  obtain ⟨s, hs⟩ := apollonianCuspBase_pair i j hij
  let σ := apollonianCuspPerm s
  let u := bkH3Act (apollonianCuspBase s) w
  let x := decodeSpin (h3Chart w)
  have hu_mem : u ∈ bkH3 := bkH3Act_mem _ hw.1
  have hu_pos : 0 < u.2 := hu_mem
  have hdec : decodeSpin (h3Chart u) = x ∘ σ := by
    rw [h3Chart_action _ hw.1, ← encodeSpin_decodeSpin _ (h3Chart_point hw.1).1,
      apollonianCuspBase_action, decodeSpin_encodeSpin]
  have hh : realHeight (x ∘ σ) = realHeight x := by
    simpa [realHeight, Fin.sum_univ_four, Function.comp_apply] using Equiv.sum_comp σ x
  have hu_ch : u ∈ h3SimpleChamber := ⟨hu_mem, fun k => by rw [hdec, realFace, hh]; exact hw.2 (σ k)⟩
  have hre : |u.1.re| ≤ 2 := h3_simple_chamber_abs_re_le hu_ch
  have him_lo : 0 ≤ u.1.im := by
    have h3 : 0 ≤ u.1.im / (2 * u.2) := by
      have : 0 ≤ decodeSpin (h3Chart u) 3 := by rw [hdec]; exact hnn (σ 3)
      simpa [decodeSpin, h3Chart, Complex.div_ofReal_im, div_div, mul_comm] using this
    exact ((div_nonneg_iff.mp h3).resolve_right (fun h => by linarith [h.2, hu_pos])).1
  have him_hi : u.1.im ≤ 2 := by
    have h2 : 0 ≤ (2 - u.1.im) / (2 * u.2) := by
      have : 0 ≤ decodeSpin (h3Chart u) 2 := by rw [hdec]; exact hnn (σ 2)
      rwa [show decodeSpin (h3Chart u) 2 = (2 - u.1.im) / (2 * u.2) by
        simp [decodeSpin, h3Chart, Complex.div_ofReal_im]; field_simp [hu_pos.ne']] at this
    have hnum := mul_nonneg h2 (show 0 ≤ 2 * u.2 by linarith [hu_pos])
    rw [div_mul_cancel₀ _ (show 2 * u.2 ≠ 0 by linarith [hu_pos])] at hnum; linarith
  have htail : 1 / u.2 < realHeight (decodeSpin (h3Chart u)) / 64 := by
    rw [← h3_decodeSpin_tail_sum u, hdec, hh]
    rcases hs with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · simpa [σ, x, Function.comp_apply, h2, h3] using hsmall
    · simpa [σ, x, Function.comp_apply, h2, h3, add_comm] using hsmall
  have hscaled : u.2 * realHeight (decodeSpin (h3Chart u)) =
      (u.1.re ^ 2 + u.1.im ^ 2 + u.2 ^ 2) / 2 + 2 - u.1.re - u.1.im := by
    have hre0 : (h3Chart u 0 1).re = u.1.re / u.2 := Complex.div_ofReal_re _ _
    have him0 : (h3Chart u 0 1).im = u.1.im / u.2 := Complex.div_ofReal_im _ _
    have h00 : (h3Chart u 0 0).re = (‖u.1‖ ^ 2 + u.2 ^ 2) / u.2 := rfl
    have h11 : (h3Chart u 1 1).re = 1 / u.2 := rfl
    simp [realHeight, decodeSpin, hre0, him0, h00, h11, Complex.sq_norm, Complex.normSq_apply]
    field_simp [hu_pos.ne']; ring
  have hupper : u.2 * realHeight (decodeSpin (h3Chart u)) ≤ u.2 ^ 2 / 2 + 6 := by
    rw [hscaled]; obtain ⟨ha, hb⟩ := abs_le.mp hre
    nlinarith [sq_nonneg (u.1.re - 1), mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0 ≤ 2 + u.1.re),
      mul_nonneg him_lo (sub_nonneg.mpr him_hi)]
  have hgt : 64 < u.2 * realHeight (decodeSpin (h3Chart u)) := by
    have := mul_lt_mul_of_pos_left htail hu_pos
    rwa [mul_one_div_cancel hu_pos.ne', ← mul_div_assoc, lt_div_iff₀ (by norm_num : (0 : ℝ) < 64),
      one_mul] at this
  exact ⟨s, hu_ch, hre, him_lo, him_hi, by change 10 < u.2; nlinarith [hu_pos]⟩

private lemma h3Height_halfTranslation_inv {w : BKH3Coordinates} (hw : w ∈ bkH3) :
    h3Height w ≤ 9 * h3Height (bkH3Act bkH3HalfTranslation w) := by
  rw [bkH3HalfTranslation_act_eq]; dsimp only [h3Height]
  have hnorm : ‖w.1‖ ^ 2 ≤ 2 * ‖w.1 + 2‖ ^ 2 + 8 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, add_zero]
    nlinarith [sq_nonneg (w.1.re + 4), sq_nonneg w.1.im]
  have h1 : (‖w.1‖ ^ 2 + w.2 ^ 2 + 1) / w.2 ≤ 9 * ((‖w.1 + 2‖ ^ 2 + w.2 ^ 2 + 1) / w.2) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg w.2, Complex.normSq_nonneg (w.1 + 2)]) hw.le
  linarith [add_div (‖w.1‖ ^ 2 + w.2 ^ 2) 1 w.2, add_div (‖w.1 + 2‖ ^ 2 + w.2 ^ 2) 1 w.2]

private lemma cusp_height_le_four_exp {h : BisectorSL2}
    (hh : isGaussianMat ((2 : ℂ) • (h : BisectorMatrix)))
    (z : BisectorSphere) {t : ℝ} (ht : 0 ≤ t) :
    (bkH3Act h (boundaryRayPoint z t)).2 ≤ 4 * Real.exp t := by
  let u := bkH3Act h (boundaryRayPoint z t)
  have hu_pos : 0 < u.2 := bkH3Act_mem h (boundaryRayPoint_mem z t)
  have hdecomp : h3Chart (boundaryRayPoint z t) =
      ((Real.exp t - Real.exp (-t) : ℝ) : ℂ) • spinLine z + (Real.exp (-t) : ℂ) • 1 := by
    rw [h3Chart_boundaryRayPoint, spinLine_neg, smul_sub, Complex.ofReal_sub, sub_smul]; abel
  have hge : Real.exp (-t) * (((h : BisectorMatrix) * (h : BisectorMatrix)ᴴ) 1 1).re ≤ 1 / u.2 := by
    change _ ≤ (h3Chart u 1 1).re
    rw [h3Chart_action h (boundaryRayPoint_mem z t), hdecomp]
    have hlin : bisectorHyperbolicAction h
        (((Real.exp t - Real.exp (-t) : ℝ) : ℂ) • spinLine z + (Real.exp (-t) : ℂ) • 1) =
        ((Real.exp t - Real.exp (-t) : ℝ) : ℂ) • bisectorHyperbolicAction h (spinLine z) +
          (Real.exp (-t) : ℂ) • ((h : BisectorMatrix) * (h : BisectorMatrix)ᴴ) := by
      simp [bisectorHyperbolicAction, Matrix.mul_add, Matrix.add_mul]
    rw [hlin]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul]
    have hexp_ge : 0 ≤ Real.exp t - Real.exp (-t) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith : -t ≤ t))
    linarith [mul_nonneg hexp_ge (action_spinLine_11_nonneg h z)]
  have h1 : Real.exp (-t) / 4 ≤ 1 / u.2 := by
    linarith [mul_le_mul_of_nonneg_left (halfGaussian_row2_normSq_ge hh) (Real.exp_pos (-t)).le]
  have h2 := mul_le_mul_of_nonneg_left h1 hu_pos.le
  rw [mul_one_div_cancel hu_pos.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 4 * Real.exp t by positivity)
  have hcan : u.2 * (Real.exp (-t) / 4) * (4 * Real.exp t) = u.2 := by
    calc u.2 * (Real.exp (-t) / 4) * (4 * Real.exp t) = u.2 * (Real.exp (-t) * Real.exp t) := by ring
      _ = u.2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith

/-- Thick-or-cusp decomposition along every geodesic ray toward a limit point of
`bkAppendixH3Subgroup 1`. -/
theorem apollonian_ray_return_or_cusp (A : BisectorCartan)
    {z : BisectorSphere} (hz : z ∈ boundaryAngularLimitSet (bkAppendixH3Subgroup 1) A)
    {t : ℝ} (ht : 0 ≤ t) :
    (∃ g : bkAppendixH3Subgroup 1,
      h3Height (bkH3Act g.val⁻¹ (boundaryRayPoint z t)) ≤ apollonianThickHeight) ∨
    (∃ (g : bkAppendixH3Subgroup 1) (s : Fin 6) (b : Bool),
      let u := bkH3Act (apollonianCuspBase s * (if b then bkH3HalfTranslation else 1) * g.val⁻¹)
        (boundaryRayPoint z t)
      u ∈ h3SimpleChamber ∧ |u.1.re| ≤ 2 ∧ 0 ≤ u.1.im ∧ u.1.im ≤ 2 ∧
        10 < u.2 ∧ u.2 ≤ 4 * Real.exp t) := by
  have hp := boundaryRayPoint_mem z t
  obtain ⟨k, hk, hch⟩ := chamber_cover (h3Chart (boundaryRayPoint z t)) (h3Chart_point hp)
  let g : bkAppendixH3Subgroup 1 := ⟨k⁻¹, Subgroup.inv_mem _ hk⟩
  let w := bkH3Act g.val⁻¹ (boundaryRayPoint z t)
  have hw_mem : w ∈ bkH3 := bkH3Act_mem _ hp
  have hw_ch : ∀ i : Fin 4, i ≠ 0 → 0 ≤ realFace (decodeSpin (h3Chart w)) i ∧
      0 ≤ realFace (decodeSpin (h3Chart w)) i + 2 * realFace (decodeSpin (h3Chart w)) 0 := by
    simpa [w, g, inv_inv, h3Chart_action k hp] using hch
  by_cases h0 : 0 ≤ realFace (decodeSpin (h3Chart w)) 0
  · have hw_s : w ∈ h3SimpleChamber := ⟨hw_mem, fun i => if hi : i = 0 then hi ▸ h0 else (hw_ch i hi).1⟩
    have hnn : ∀ i : Fin 4, 0 ≤ decodeSpin (h3Chart w) i := fun i => by
      simpa [w] using decodeSpin_half_mul_ray_nonneg A false g⁻¹ hz ht i
    rcases simpleChamber_thick_or_small_pair hw_s hnn with hthick | ⟨i, j, hij, hsmall⟩
    · exact Or.inl ⟨g, hthick.trans (by norm_num [apollonianThickHeight])⟩
    · obtain ⟨s, huc, hre, him0, him2, hu2⟩ := simpleChamber_small_pair_cusp hw_s hnn hij hsmall
      refine Or.inr ⟨g, s, false, ?_⟩
      have heq : bkH3Act (apollonianCuspBase s * 1 * g.val⁻¹) (boundaryRayPoint z t) =
          bkH3Act (apollonianCuspBase s) w := by rw [mul_one, bkH3Act_mul _ _ hp]
      dsimp only; erw [heq]
      exact ⟨huc, hre, him0, him2, hu2, heq ▸ cusp_height_le_four_exp
        (cuspMap_two_gaussian s false g) z ht⟩
  · let w' := bkH3Act bkH3HalfTranslation w
    have hw'_s : w' ∈ h3SimpleChamber :=
      ⟨bkH3Act_mem _ hw_mem, bkH3HalfTranslation_faces hw_mem hw_ch (le_of_not_ge h0)⟩
    have hw'_eq : w' = bkH3Act (bkH3HalfTranslation * g.val⁻¹) (boundaryRayPoint z t) :=
      (bkH3Act_mul _ _ hp).symm
    have hnn : ∀ i : Fin 4, 0 ≤ decodeSpin (h3Chart w') i := fun i => by
      rw [hw'_eq]; exact decodeSpin_half_mul_ray_nonneg A true g⁻¹ hz ht i
    rcases simpleChamber_thick_or_small_pair hw'_s hnn with hthick | ⟨i, j, hij, hsmall⟩
    · refine Or.inl ⟨g, (h3Height_halfTranslation_inv hw_mem).trans ?_⟩
      have : 9 * h3Height w' ≤ 9 * 120 := mul_le_mul_of_nonneg_left hthick (by norm_num)
      linarith [show apollonianThickHeight = 1200 from rfl]
    · obtain ⟨s, huc, hre, him0, him2, hu2⟩ := simpleChamber_small_pair_cusp hw'_s hnn hij hsmall
      refine Or.inr ⟨g, s, true, ?_⟩
      have heq : bkH3Act (apollonianCuspBase s * bkH3HalfTranslation * g.val⁻¹)
          (boundaryRayPoint z t) = bkH3Act (apollonianCuspBase s) w' := by
        rw [hw'_eq, ← bkH3Act_mul _ _ hp, mul_assoc]
      dsimp only; erw [heq]
      exact ⟨huc, hre, him0, him2, hu2, heq ▸ cusp_height_le_four_exp
        (cuspMap_two_gaussian s true g) z ht⟩

/-! ### Section 5: Horoball Disjointness & Conical Dichotomy -/

private lemma upper_tri_fixes_spinNorth {k : BisectorSL2} (hk : k.val 1 0 = 0) :
    boundarySphereAction k spinNorth = spinNorth := by
  apply spinLine_injective
  rw [spinLine_boundarySphereAction, boundaryProjectorAction, spinLine_spinNorth, spinPole]
  have h00 : k.val 0 0 ≠ 0 := by
    intro h0; have hd := k.det_coe; rw [Matrix.det_fin_two, h0, hk] at hd; norm_num at hd
  have hact : bisectorHyperbolicAction k !![1, 0; 0, 0] =
      ((Complex.normSq (k.val 0 0) : ℝ) : ℂ) • !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bisectorHyperbolicAction, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, hk, mul_conj_eq]
  rw [hact, Matrix.trace_smul, smul_eq_mul, show (!![1, 0; 0, 0] : BisectorMatrix).trace = 1 by
    simp [Matrix.trace_fin_two], mul_one, smul_smul, inv_mul_cancel₀
    (by exact_mod_cast (Complex.normSq_pos.mpr h00).ne'), one_smul]

private lemma fixed_north_lower_left_zero {k : BisectorSL2}
    (hfix : boundarySphereAction k spinNorth = spinNorth) : k.val 1 0 = 0 := by
  have hline := congrArg spinLine hfix
  rw [spinLine_boundarySphereAction, boundaryProjectorAction, spinLine_spinNorth, spinPole] at hline
  have h11 := congrArg (fun M : BisectorMatrix => (M 1 1).re) hline
  have hact : bisectorHyperbolicAction k !![1, 0; 0, 0] 1 1 = (Complex.normSq (k.val 1 0) : ℂ) := by
    simp [bisectorHyperbolicAction, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, mul_conj_eq]
  have htr : (bisectorHyperbolicAction k !![1, 0; 0, 0]).trace =
      ((Complex.normSq (k.val 0 0) + Complex.normSq (k.val 1 0) : ℝ) : ℂ) := by
    simp [bisectorHyperbolicAction, Matrix.trace_fin_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_conj_eq]
  have htr_pos : 0 < Complex.normSq (k.val 0 0) + Complex.normSq (k.val 1 0) := by
    have hd := k.det_coe; rw [Matrix.det_fin_two] at hd
    by_cases h0 : k.val 0 0 = 0
    · have h1 : k.val 1 0 ≠ 0 := by intro hh; simp [h0, hh] at hd
      exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h1)
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h0) (Complex.normSq_nonneg _)
  change ((bisectorHyperbolicAction k !![1, 0; 0, 0]).trace⁻¹ *
      bisectorHyperbolicAction k !![1, 0; 0, 0] 1 1).re = 0 at h11
  rw [htr, hact, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re] at h11
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp h11).resolve_left (inv_ne_zero htr_pos.ne'))

private lemma cusp_horoball_disjoint {h₁ h₂ : BisectorSL2}
    (hh₁ : isGaussianMat ((2 : ℂ) • (h₁ : BisectorMatrix)))
    (hh₂ : isGaussianMat ((2 : ℂ) • (h₂ : BisectorMatrix)))
    {p : BKH3Coordinates} (hp : p ∈ bkH3)
    (h1 : 5 < (bkH3Act h₁ p).2) (h2 : 5 < (bkH3Act h₂ p).2) :
    boundarySphereAction h₁⁻¹ spinNorth = boundarySphereAction h₂⁻¹ spinNorth := by
  let k := h₂ * h₁⁻¹; let q₁ := bkH3Act h₁ p
  have hq₁ : q₁ ∈ bkH3 := bkH3Act_mem h₁ hp
  have hq₁_pos : 0 < q₁.2 := hq₁
  have hq₂ : bkH3Act k q₁ = bkH3Act h₂ p := by
    rw [← bkH3Act_mul k h₁ hp, show k * h₁ = h₂ by simp [k]]
  have hk4 : isGaussianMat ((4 : ℂ) • (k : BisectorMatrix)) := by
    have heq : (4 : ℂ) • (k : BisectorMatrix) =
        ((2 : ℂ) • (h₂ : BisectorMatrix)) * ((2 : ℂ) • ((h₁⁻¹ : BisectorSL2) : BisectorMatrix)) := by
      simp only [k, Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
    rw [heq]; exact isGaussianMat_mul hh₂ (isGaussianMat_two_sl2_inv hh₁)
  have hk10 : k.val 1 0 = 0 := by
    by_contra hne
    have hns := isGaussianInt_normSq_ge_one (hk4 1 0) (by simp [hne])
    have hc : (1 / 16 : ℝ) ≤ ‖k.val 1 0‖ ^ 2 := by
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul] at hns
      rw [show Complex.normSq (4 : ℂ) = 16 by norm_num [Complex.normSq_apply],
        ← Complex.sq_norm] at hns
      linarith
    have hbd : (bkH3Act k q₁).2 ≤ 1 / (‖k.val 1 0‖ ^ 2 * q₁.2) := by
      change q₁.2 / (‖k.val 1 0 * q₁.1 + k.val 1 1‖ ^ 2 + ‖k.val 1 0‖ ^ 2 * q₁.2 ^ 2) ≤ _
      calc q₁.2 / (‖k.val 1 0 * q₁.1 + k.val 1 1‖ ^ 2 + ‖k.val 1 0‖ ^ 2 * q₁.2 ^ 2)
          ≤ q₁.2 / (‖k.val 1 0‖ ^ 2 * q₁.2 ^ 2) :=
            div_le_div_of_nonneg_left hq₁_pos.le (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
        _ = 1 / (‖k.val 1 0‖ ^ 2 * q₁.2) := by field_simp [hq₁_pos.ne', (by positivity : 0 < ‖k.val 1 0‖ ^ 2).ne']
    have hbd2 : 1 / (‖k.val 1 0‖ ^ 2 * q₁.2) ≤ 16 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [hq₂] at hbd; linarith
  calc boundarySphereAction h₁⁻¹ spinNorth
      = boundarySphereAction h₂⁻¹ (boundarySphereAction k spinNorth) := by
        rw [← boundarySphereAction_mul, show h₂⁻¹ * k = h₁⁻¹ by dsimp [k]; group]
    _ = boundarySphereAction h₂⁻¹ spinNorth := by rw [upper_tri_fixes_spinNorth hk10]

private lemma ray_in_fixed_horoball_eq_cusp {h₀ : BisectorSL2}
    (hh₀ : isGaussianMat ((2 : ℂ) • (h₀ : BisectorMatrix)))
    {z : BisectorSphere} {T₀ : ℝ}
    (hstay : ∀ t ≥ T₀, ∃ h : BisectorSL2, isGaussianMat ((2 : ℂ) • (h : BisectorMatrix)) ∧
      (h * h₀⁻¹).val 1 0 = 0 ∧ 5 < (bkH3Act h (boundaryRayPoint z t)).2) :
    z = boundarySphereAction h₀⁻¹ spinNorth := by
  have hlow (t : ℝ) (ht : T₀ ≤ t) : (5 / 16 : ℝ) < (bkH3Act h₀ (boundaryRayPoint z t)).2 := by
    obtain ⟨h, hh, hk10, hgt⟩ := hstay t ht; let k := h * h₀⁻¹
    have hk4 : isGaussianMat ((4 : ℂ) • (k : BisectorMatrix)) := by
      have heq : (4 : ℂ) • (k : BisectorMatrix) =
          ((2 : ℂ) • (h : BisectorMatrix)) * ((2 : ℂ) • ((h₀⁻¹ : BisectorSL2) : BisectorMatrix)) := by
        simp only [k, Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        norm_num
      rw [heq]; exact isGaussianMat_mul hh (isGaussianMat_two_sl2_inv hh₀)
    have h11_ne : k.val 1 1 ≠ 0 := by
      intro h0; have hd := k.det_coe; rw [Matrix.det_fin_two, hk10, h0] at hd; norm_num at hd
    have hns := isGaussianInt_normSq_ge_one (hk4 1 1) (by simp [h11_ne])
    have h11_ge : (1 / 16 : ℝ) ≤ ‖k.val 1 1‖ ^ 2 := by
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul] at hns
      rw [show Complex.normSq (4 : ℂ) = 16 by norm_num [Complex.normSq_apply],
        ← Complex.sq_norm] at hns
      linarith
    have hrel : (bkH3Act h (boundaryRayPoint z t)).2 =
        (bkH3Act h₀ (boundaryRayPoint z t)).2 / ‖k.val 1 1‖ ^ 2 := by
      have hm : bkH3Act h (boundaryRayPoint z t) = bkH3Act k (bkH3Act h₀ (boundaryRayPoint z t)) := by
        rw [← bkH3Act_mul _ _ (boundaryRayPoint_mem z t), show k * h₀ = h by simp [k]]
      have hk10' : k.val 1 0 = 0 := hk10
      rw [hm]; change (bkH3Act h₀ (boundaryRayPoint z t)).2 /
        (‖k.val 1 0 * (bkH3Act h₀ (boundaryRayPoint z t)).1 + k.val 1 1‖ ^ 2 +
          ‖k.val 1 0‖ ^ 2 * (bkH3Act h₀ (boundaryRayPoint z t)).2 ^ 2) = _
      rw [hk10']; simp
    rw [hrel] at hgt
    have hmul := mul_lt_mul_of_pos_right hgt (show 0 < ‖k.val 1 1‖ ^ 2 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul; nlinarith
  have hcoeff0 : (bisectorHyperbolicAction h₀ (spinLine z) 1 1).re = 0 := by
    by_contra hne
    have hpos : 0 < (bisectorHyperbolicAction h₀ (spinLine z) 1 1).re :=
      lt_of_le_of_ne (action_spinLine_11_nonneg h₀ z) (Ne.symm hne)
    let t := max T₀ (Real.log (10 / (bisectorHyperbolicAction h₀ (spinLine z) 1 1).re))
    have h1 : (h3Chart (bkH3Act h₀ (boundaryRayPoint z t)) 1 1).re < 16 / 5 := by
      change 1 / (bkH3Act h₀ (boundaryRayPoint z t)).2 < 16 / 5
      rw [div_lt_div_iff₀ (bkH3Act_mem h₀ (boundaryRayPoint_mem z t)) (by norm_num)]
      linarith [hlow t (le_max_left _ _)]
    have h2 : Real.exp t * (bisectorHyperbolicAction h₀ (spinLine z) 1 1).re ≤
        (h3Chart (bkH3Act h₀ (boundaryRayPoint z t)) 1 1).re := by
      rw [h3Chart_action h₀ (boundaryRayPoint_mem z t), h3Chart_boundaryRayPoint]
      have hlin : bisectorHyperbolicAction h₀
          ((Real.exp t : ℂ) • spinLine z + (Real.exp (-t) : ℂ) • spinLine (sphereNeg z)) =
          (Real.exp t : ℂ) • bisectorHyperbolicAction h₀ (spinLine z) +
            (Real.exp (-t) : ℂ) • bisectorHyperbolicAction h₀ (spinLine (sphereNeg z)) := by
        simp [bisectorHyperbolicAction, Matrix.mul_add, Matrix.add_mul]
      rw [hlin]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_re,
        Complex.re_ofReal_mul]
      linarith [mul_nonneg (Real.exp_pos (-t)).le (action_spinLine_11_nonneg h₀ (sphereNeg z))]
    have h3 : 10 ≤ Real.exp t * (bisectorHyperbolicAction h₀ (spinLine z) 1 1).re := by
      have hl : 10 / (bisectorHyperbolicAction h₀ (spinLine z) 1 1).re ≤ Real.exp t :=
        (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr (le_max_right _ _))
      have := mul_le_mul_of_nonneg_right hl hpos.le; rwa [div_mul_cancel₀ _ hpos.ne'] at this
    linarith
  have hw_eq : boundarySphereAction h₀ z = spinNorth := by
    have h11 : (spinLine (boundarySphereAction h₀ z) 1 1).re = 0 := by
      rw [spinLine_boundarySphereAction, boundaryProjectorAction]
      let X := bisectorHyperbolicAction h₀ (spinLine z)
      have hH : Xᴴ = X := by
        simp [X, bisectorHyperbolicAction, Matrix.conjTranspose_mul, Matrix.mul_assoc, spinLine_hermitian z]
      have hIm : X.trace.im = 0 := by
        have h0 : (X 0 0).im = 0 := by
          have := congrArg (fun M : BisectorMatrix => (M 0 0).im) hH; simp at this; linarith
        have h1 : (X 1 1).im = 0 := by
          have := congrArg (fun M : BisectorMatrix => (M 1 1).im) hH; simp at this; linarith
        simp [Matrix.trace_fin_two, h0, h1]
      change ((X.trace⁻¹ • X) 1 1).re = 0
      rw [show X.trace = (X.trace.re : ℂ) from Complex.ext rfl hIm, ← Complex.ofReal_inv,
        Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, hcoeff0, mul_zero]
    have hv2 : (boundarySphereAction h₀ z).val 2 = 1 := by
      have : (spinLine (boundarySphereAction h₀ z) 1 1).re =
          (1 - (boundarySphereAction h₀ z).val 2) / 2 := by
        norm_num [spinLine, Complex.div_re, Complex.sub_re]
      linarith
    have hsq : (boundarySphereAction h₀ z).val 0 ^ 2 + (boundarySphereAction h₀ z).val 1 ^ 2 +
        (boundarySphereAction h₀ z).val 2 ^ 2 = 1 := by
      have hn : ‖(boundarySphereAction h₀ z).val‖ = 1 :=
        (dist_zero_right _).symm.trans (boundarySphereAction h₀ z).property
      have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (boundarySphereAction h₀ z).val
      rw [hn, Fin.sum_univ_three] at h; simpa only [one_pow, Real.norm_eq_abs, sq_abs] using h.symm
    rw [hv2] at hsq
    have hv0 : (boundarySphereAction h₀ z).val 0 = 0 := by
      nlinarith [sq_nonneg ((boundarySphereAction h₀ z).val 1)]
    have hv1 : (boundarySphereAction h₀ z).val 1 = 0 := by nlinarith
    apply Subtype.ext; ext i; fin_cases i <;> simp [spinNorth, hv0, hv1, hv2]
  calc z = boundarySphereAction h₀⁻¹ (boundarySphereAction h₀ z) := by
        rw [← boundarySphereAction_mul, inv_mul_cancel, boundarySphereAction_one]
    _ = boundarySphereAction h₀⁻¹ spinNorth := by rw [hw_eq]

private lemma cusp_orbit_mem_parabolic (s : Fin 6) (b : Bool) (γ : bkAppendixH3Subgroup 1) :
    boundarySphereAction γ.val
      (boundarySphereAction (apollonianCuspBase s * (if b then bkH3HalfTranslation else 1))⁻¹
        spinNorth) ∈ parabolicFixedSet (bkAppendixH3Subgroup 1) := by
  obtain ⟨u, hu, hun, hu2, hup⟩ := exists_spin_pole_cusp spinNorth (Or.inl rfl)
  let τ : BisectorSL2 := if b then bkH3HalfTranslation else 1
  let h : BisectorSL2 := γ.val * (apollonianCuspBase s * τ)⁻¹
  let v : BisectorSL2 := h * u * h⁻¹
  have hv_mem : v ∈ bkAppendixH3Subgroup 1 := by
    have h1 := cuspSym_inv_conj_mem s b hu
    have h2 : v = γ.val * ((apollonianCuspBase s * τ)⁻¹ * u * (apollonianCuspBase s * τ)) * γ.val⁻¹ := by
      dsimp only [v, h]; group
    rw [h2]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ γ.property h1) (Subgroup.inv_mem _ γ.property)
  have hL : ((h⁻¹ : BisectorSL2) : BisectorMatrix) * (h : BisectorMatrix) = 1 := by
    change ((h⁻¹ * h : BisectorSL2) : BisectorMatrix) = 1; simp
  have hR : (h : BisectorMatrix) * ((h⁻¹ : BisectorSL2) : BisectorMatrix) = 1 := by
    change ((h * h⁻¹ : BisectorSL2) : BisectorMatrix) = 1; simp
  refine ⟨v, hv_mem, fun heq => hun ?_, ?_, ?_⟩
  · have h2 : ((h⁻¹ * v * h : BisectorSL2) : BisectorMatrix) = 1 := by
      rw [show v = 1 from Subtype.ext heq, mul_one, inv_mul_cancel]; rfl
    have h3 : h⁻¹ * v * h = u := by dsimp only [v]; group
    exact (congrArg Subtype.val h3).symm.trans h2
  · have hsub : v.val - 1 = h.val * (u.val - 1) * ((h⁻¹ : BisectorSL2) : BisectorMatrix) := by
      change (h : BisectorMatrix) * u.val * ((h⁻¹ : BisectorSL2) : BisectorMatrix) - 1 = _
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hR]
    rw [hsub, pow_two]
    calc _ = h.val * ((u.val - 1) * (((h⁻¹ : BisectorSL2) : BisectorMatrix) * h.val) *
              (u.val - 1)) * ((h⁻¹ : BisectorSL2) : BisectorMatrix) := by simp only [Matrix.mul_assoc]
      _ = h.val * (u.val - 1) ^ 2 * ((h⁻¹ : BisectorSL2) : BisectorMatrix) := by
          rw [hL, Matrix.mul_one, ← pow_two]
      _ = 0 := by rw [hu2, Matrix.mul_zero, Matrix.zero_mul]
  · rw [← boundarySphereAction_mul]
    change v.val * spinLine (boundarySphereAction h spinNorth) = _
    rw [spinLine_boundarySphereAction, boundaryProjectorAction, bisectorHyperbolicAction, Matrix.mul_smul]
    congr 1
    change ((h : BisectorMatrix) * u.val * ((h⁻¹ : BisectorSL2) : BisectorMatrix)) *
        ((h : BisectorMatrix) * spinLine spinNorth * (h : BisectorMatrix)ᴴ) = _
    calc _ = (h : BisectorMatrix) * (u.val * (((h⁻¹ : BisectorSL2) : BisectorMatrix) *
              (h : BisectorMatrix)) * spinLine spinNorth) * (h : BisectorMatrix)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL, Matrix.mul_one, hup]

private lemma conical_of_thick_returns (A : BisectorCartan) {z : BisectorSphere}
    (hret : ∀ T₀ : ℝ, 0 ≤ T₀ → ∃ t ≥ T₀, ∃ g : bkAppendixH3Subgroup 1,
      h3Height (bkH3Act g.val⁻¹ (boundaryRayPoint z t)) ≤ apollonianThickHeight) :
    z ∈ conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst := by
  intro R
  obtain ⟨t, ht, g, hgw⟩ := hret (max 0 (R + Real.log (2 * apollonianThickHeight))) (le_max_left 0 _)
  have hcmp := height_return_cartan_compare A ((le_max_left 0 _).trans ht)
    (by norm_num [apollonianThickHeight]) g.val hgw
  refine ⟨g, ?_, ?_⟩
  · have hlog := Real.log_le_log (Real.exp_pos t) hcmp.2.1
    rw [Real.log_exp, Real.log_mul (by norm_num [apollonianThickHeight]) (Real.exp_pos _).ne',
      Real.log_exp] at hlog
    linarith [le_max_right (0 : ℝ) (R + Real.log (2 * apollonianThickHeight))]
  · have hexp_neg : Real.exp (-t) ≤ 2 * apollonianThickHeight * Real.exp (-A.radial g.val) := by
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcmp.1 (Real.exp_pos (-t)).le) (Real.exp_pos (-A.radial g.val)).le
      have hc1 : Real.exp (-t) * Real.exp (A.radial g.val) * Real.exp (-A.radial g.val) = Real.exp (-t) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have hc2 : Real.exp (-t) * (2 * apollonianThickHeight * Real.exp t) * Real.exp (-A.radial g.val) =
          2 * apollonianThickHeight * Real.exp (-A.radial g.val) := by
        calc _ = 2 * apollonianThickHeight * (Real.exp (-t) * Real.exp t) * Real.exp (-A.radial g.val) := by ring
          _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      linarith
    have hbd : dist z (A.left g.val) ≤ 6 * apollonianThickHeight ^ 2 * Real.exp (-A.radial g.val) :=
      hcmp.2.2.trans ((mul_le_mul_of_nonneg_left hexp_neg (by norm_num [apollonianThickHeight])).trans_eq (by ring))
    dsimp only [apollonianConicalConst]; linarith [Real.exp_pos (-A.radial g.val)]

/-- Geometrically finite dichotomy for `bkAppendixH3Subgroup 1`: every angular limit point
is either conical (with uniform aperture `apollonianConicalConst`) or in the `Γ`-orbit of
one of the 12 cusp points `boundarySphereAction (apollonianCuspBase s * τ)⁻¹ spinNorth`. -/
theorem apollonian_limit_conical_or_parabolic (A : BisectorCartan)
    {z : BisectorSphere} (hz : z ∈ boundaryAngularLimitSet (bkAppendixH3Subgroup 1) A) :
    z ∈ conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst ∨
      ∃ (g : bkAppendixH3Subgroup 1) (s : Fin 6) (b : Bool),
        z = boundarySphereAction g.val
          (boundarySphereAction (apollonianCuspBase s * (if b then bkH3HalfTranslation else 1))⁻¹
            spinNorth) := by
  by_cases hcon : z ∈ conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst
  · exact Or.inl hcon
  · right
    have hnot_ret : ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t ≥ T₀, ∀ g : bkAppendixH3Subgroup 1,
        apollonianThickHeight < h3Height (bkH3Act g.val⁻¹ (boundaryRayPoint z t)) := by
      by_contra h; push Not at h; exact hcon (conical_of_thick_returns A h)
    obtain ⟨T₀, hT₀, hno⟩ := hnot_ret
    let S : Set BisectorSL2 :=
      {h | ∃ (g : bkAppendixH3Subgroup 1) (s : Fin 6) (b : Bool),
        h = apollonianCuspBase s * (if b then bkH3HalfTranslation else 1) * g.val⁻¹}
    have hS_g (h : BisectorSL2) (hh : h ∈ S) : isGaussianMat ((2 : ℂ) • (h : BisectorMatrix)) := by
      rcases hh with ⟨g, s, b, rfl⟩; exact cuspMap_two_gaussian s b g
    have hcov (t : ℝ) (ht : T₀ ≤ t) : ∃ h ∈ S, 5 < (bkH3Act h (boundaryRayPoint z t)).2 := by
      rcases apollonian_ray_return_or_cusp A hz (hT₀.trans ht) with ⟨g, hg⟩ | ⟨g, s, b, _, _, _, _, hu2, _⟩
      · exact (not_le_of_gt (hno t ht g) hg).elim
      · exact ⟨_, ⟨g, s, b, rfl⟩, by linarith⟩
    obtain ⟨h₀, hh₀_S, hh₀_gt⟩ := hcov T₀ le_rfl
    let q₀ := boundarySphereAction h₀⁻¹ spinNorth
    have hcont_y (h : BisectorSL2) : Continuous (fun t : ℝ => (bkH3Act h (boundaryRayPoint z t)).2) := by
      have hray := boundaryRayPoint_continuous z
      exact (continuous_snd.comp hray).div
        ((((continuous_const.mul (continuous_fst.comp hray)).add continuous_const).norm.pow 2).add
          (continuous_const.mul ((continuous_snd.comp hray).pow 2)))
        (fun t => (bkH3_denom_pos h (boundaryRayPoint_mem z t)).ne')
    let U₁ : Set ℝ := ⋃ h ∈ {h ∈ S | boundarySphereAction h⁻¹ spinNorth = q₀},
      {t | 5 < (bkH3Act h (boundaryRayPoint z t)).2}
    let U₂ : Set ℝ := ⋃ h ∈ {h ∈ S | boundarySphereAction h⁻¹ spinNorth ≠ q₀},
      {t | 5 < (bkH3Act h (boundaryRayPoint z t)).2}
    have hIci_sub : Set.Ici T₀ ⊆ U₁ ∪ U₂ := fun t ht => by
      obtain ⟨h, hhS, hgt⟩ := hcov t ht
      by_cases hq : boundarySphereAction h⁻¹ spinNorth = q₀
      · exact Or.inl (Set.mem_biUnion ⟨hhS, hq⟩ hgt)
      · exact Or.inr (Set.mem_biUnion ⟨hhS, hq⟩ hgt)
    have hdisj : Set.Ici T₀ ∩ (U₁ ∩ U₂) = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ ht1 ht2
      simp only [U₁, Set.mem_iUnion, exists_prop] at ht1
      simp only [U₂, Set.mem_iUnion, exists_prop] at ht2
      rcases ht1 with ⟨h₁, ⟨hh₁S, hq₁⟩, hgt₁⟩; rcases ht2 with ⟨h₂, ⟨hh₂S, hq₂⟩, hgt₂⟩
      exact hq₂ ((cusp_horoball_disjoint (hS_g h₁ hh₁S) (hS_g h₂ hh₂S)
        (boundaryRayPoint_mem z t) hgt₁ hgt₂).symm.trans hq₁)
    have hU₂_empty : Set.Ici T₀ ∩ U₂ = ∅ := by
      by_contra hne
      have hconn := isPreconnected_Ici (a := T₀) U₁ U₂
        (isOpen_biUnion fun h _ => isOpen_lt continuous_const (hcont_y h))
        (isOpen_biUnion fun h _ => isOpen_lt continuous_const (hcont_y h))
        hIci_sub ⟨T₀, le_rfl, Set.mem_biUnion ⟨hh₀_S, rfl⟩ hh₀_gt⟩
        (Set.nonempty_iff_ne_empty.mpr hne)
      rw [hdisj] at hconn; exact Set.not_nonempty_empty hconn
    have hstay : ∀ t ≥ T₀, ∃ h : BisectorSL2, isGaussianMat ((2 : ℂ) • (h : BisectorMatrix)) ∧
        (h * h₀⁻¹).val 1 0 = 0 ∧ 5 < (bkH3Act h (boundaryRayPoint z t)).2 := by
      intro t ht
      have ht_in : t ∈ U₁ := (hIci_sub ht).resolve_right fun h2 =>
        (Set.eq_empty_iff_forall_notMem.mp hU₂_empty) t ⟨ht, h2⟩
      simp only [U₁, Set.mem_iUnion, exists_prop] at ht_in
      rcases ht_in with ⟨h, ⟨hhS, hq⟩, hgt⟩
      refine ⟨h, hS_g h hhS, fixed_north_lower_left_zero ?_, hgt⟩
      rw [boundarySphereAction_mul, show boundarySphereAction h₀⁻¹ spinNorth =
        boundarySphereAction h⁻¹ spinNorth from hq.symm, ← boundarySphereAction_mul,
        mul_inv_cancel, boundarySphereAction_one]
    have hz_eq := ray_in_fixed_horoball_eq_cusp (hS_g h₀ hh₀_S) hstay
    rcases hh₀_S with ⟨g, s, b, rfl⟩
    exact ⟨g, s, b, by rw [hz_eq, mul_inv_rev, inv_inv, boundarySphereAction_mul]⟩

/-! ### Section 6: Parabolic Atom Vanishing, Full Conical Measure, & Critical Divergence -/

private def northShift : bkAppendixH3Subgroup 1 :=
  ⟨bkAppendixSpinEmbedding (bkAppendixGenerator 0), by
    rw [spin_level_one]
    exact ⟨bkAppendixGenerator 0,
      Subgroup.subset_closure (Finset.mem_image.mpr ⟨(0, false, false), Finset.mem_univ _, rfl⟩), rfl⟩⟩

private lemma northShift_zpow (m : ℤ) :
    ((northShift.val ^ m : BisectorSL2) : BisectorMatrix) = !![1, (4 * m : ℂ); 0, 1] := by
  have h1 : (northShift.val : BisectorMatrix) = !![1, 4; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [northShift, bkAppendixSpinEmbedding,
      Matrix.SpecialLinearGroup.map, bkAppendixGenerator, bkAppendixMatrix, RingHom.mapMatrix_apply]
    exact map_natCast GaussianInt.toComplex 4
  have hnat (n : ℕ) : ((northShift.val ^ n : BisectorSL2) : BisectorMatrix) =
      !![1, (4 * n : ℂ); 0, 1] := by
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, h1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  cases m with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, sl2_inv_matrix, hnat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Int.cast_negSucc]; ring

private lemma frobeniusSq_eq_exp_add (A : BisectorCartan) (g : BisectorSL2) :
    bisectorFrobeniusSq g = Real.exp (A.radial g) + Real.exp (-A.radial g) := by
  have htr : bisectorFrobeniusSq g = ((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ).trace.re := by
    simp [bisectorFrobeniusSq, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.normSq_apply]
  rw [htr, bisectorCartan_left_gram A g, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, spinLine_trace, spinLine_trace, mul_one, mul_one,
    Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]

private lemma frobeniusSq_mul_le (g h : BisectorSL2) :
    bisectorFrobeniusSq (g * h) ≤ bisectorFrobeniusSq g * bisectorFrobeniusSq h := by
  have hsq (M : BisectorSL2) : bisectorFrobeniusSq M = ‖(M : BisectorMatrix)‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp [bisectorFrobeniusSq, Complex.normSq_eq_norm_sq]
  rw [hsq, hsq, hsq, Matrix.SpecialLinearGroup.coe_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul _ _) 2

private lemma frobeniusSq_eq_gram_diag (g : BisectorSL2) :
    bisectorFrobeniusSq g =
      (((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ) 0 0).re +
        (((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ) 1 1).re := by
  simp [bisectorFrobeniusSq, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Complex.normSq_apply]

private lemma frobeniusSq_inv_eq (g : BisectorSL2) :
    bisectorFrobeniusSq g⁻¹ = bisectorFrobeniusSq g := by
  simp only [bisectorFrobeniusSq, Fin.sum_univ_two, sl2_inv_matrix, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_neg]; ring

private lemma cusp_gram_shift (s : Fin 6) (b : Bool) (m : ℤ) (h : bkAppendixH3Subgroup 1) :
    let g_s := apollonianCuspBase s * (if b then bkH3HalfTranslation else 1)
    let u_s : bkAppendixH3Subgroup 1 := ⟨g_s⁻¹ * northShift.val * g_s,
      cuspSym_inv_conj_mem s b northShift.property⟩
    let G (x : bkAppendixH3Subgroup 1) : BisectorMatrix :=
      ((g_s * x.val : BisectorSL2) : BisectorMatrix) * ((g_s * x.val : BisectorSL2) : BisectorMatrix)ᴴ
    (G (u_s ^ m * h) 1 1).re = (G h 1 1).re ∧
    (G (u_s ^ m * h) 0 1).re = (G h 0 1).re + 4 * m * (G h 1 1).re ∧
    bisectorFrobeniusSq (g_s * (u_s ^ m * h).val) =
      bisectorFrobeniusSq (g_s * h.val) + 8 * m * (G h 0 1).re + 16 * (m : ℝ) ^ 2 * (G h 1 1).re := by
  intro g_s u_s G
  have hshift : ((g_s * (u_s ^ m * h).val : BisectorSL2) : BisectorMatrix) =
      !![1, (4 * m : ℂ); 0, 1] * ((g_s * h.val : BisectorSL2) : BisectorMatrix) := by
    have h1 : g_s * u_s.val * g_s⁻¹ = northShift.val := by dsimp [u_s]; group
    have h2 : g_s * u_s.val ^ m * g_s⁻¹ = northShift.val ^ m := by rw [← h1, conj_zpow]
    have hmul : g_s * (u_s ^ m * h).val = northShift.val ^ m * (g_s * h.val) := by
      change g_s * (u_s.val ^ m * h.val) = _
      calc g_s * (u_s.val ^ m * h.val) = (g_s * u_s.val ^ m * g_s⁻¹) * (g_s * h.val) := by group
        _ = northShift.val ^ m * (g_s * h.val) := by rw [h2]
    rw [hmul, Matrix.SpecialLinearGroup.coe_mul, northShift_zpow]
  let U : BisectorMatrix := !![1, (4 * m : ℂ); 0, 1]
  have hGU : G (u_s ^ m * h) = U * G h * Uᴴ := by
    dsimp only [G]; rw [hshift]; simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hH : (G h)ᴴ = G h := by simp [G, Matrix.conjTranspose_mul]
  have h10 : G h 1 0 = (starRingEnd ℂ) (G h 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrArg (fun X : BisectorMatrix => X 1 0) hH).symm
  have h11_im : (G h 1 1).im = 0 := by
    have := congrArg (fun X : BisectorMatrix => (X 1 1).im) hH; simp at this; linarith
  have htr (x : bkAppendixH3Subgroup 1) : bisectorFrobeniusSq (g_s * x.val) =
      (G x 0 0).re + (G x 1 1).re :=
    frobeniusSq_eq_gram_diag (g_s * x.val)
  refine ⟨?_, ?_, ?_⟩
  · rw [hGU]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    simp [U]
  · rw [hGU]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    simp [U, h11_im, Complex.mul_re, Complex.add_re]
  · rw [htr, htr, hGU]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    simp [U, h10, h11_im, Complex.mul_re, Complex.add_re]; ring

private lemma cusp_coset_frob_bounds (s : Fin 6) (b : Bool) :
    let Γ := bkAppendixH3Subgroup 1
    let g_s := apollonianCuspBase s * (if b then bkH3HalfTranslation else 1)
    let u_s : Γ := ⟨g_s⁻¹ * northShift.val * g_s, cuspSym_inv_conj_mem s b northShift.property⟩
    let inner (h : Γ) : ℂ := (((g_s * h.val : BisectorSL2) : BisectorMatrix) *
      ((g_s * h.val : BisectorSL2) : BisectorMatrix)ᴴ) 0 1
    let r2 (h : Γ) : ℝ := ((((g_s * h.val : BisectorSL2) : BisectorMatrix) *
      ((g_s * h.val : BisectorSL2) : BisectorMatrix)ᴴ) 1 1).re
    let k (h : Γ) : ℤ := ⌊(inner h).re / (4 * r2 h) + 1 / 2⌋
    let π (h : Γ) : Γ := u_s ^ (-k h) * h
    Function.Injective (fun h : Γ => (π h, k h)) ∧
    (∀ h : Γ, bisectorFrobeniusSq (g_s * (π h).val) ≤ 25 * r2 h) ∧
    (∀ h : Γ, (8 / 25 : ℝ) * (max 1 |(k h : ℝ)|) ^ 2 * bisectorFrobeniusSq (g_s * (π h).val) ≤
      bisectorFrobeniusSq (g_s * h.val)) ∧
    (∀ h : Γ, bisectorFrobeniusSq (g_s * h.val) ≤
      33 * (max 1 |(k h : ℝ)|) ^ 2 * bisectorFrobeniusSq (g_s * (π h).val)) := by
  intro Γ g_s u_s inner r2 k π
  have hinj : Function.Injective (fun h : Γ => (π h, k h)) := fun h₁ h₂ he => by
    dsimp only at he; obtain ⟨hπ, hk⟩ := Prod.mk.inj he
    calc h₁ = u_s ^ (k h₁) * π h₁ := by dsimp [π]; group
      _ = u_s ^ (k h₂) * π h₂ := by rw [hπ, hk]
      _ = h₂ := by dsimp [π]; group
  have hr2_eq (h : Γ) : r2 (π h) = r2 h := (cusp_gram_shift s b (-k h) h).1
  have hr2_ge (h : Γ) : (1 / 4 : ℝ) ≤ r2 h := by
    have hg2 := cuspMap_two_gaussian s b h⁻¹
    rw [show apollonianCuspBase s * (if b then bkH3HalfTranslation else 1) * (h⁻¹).val⁻¹ =
      g_s * h.val by simp [g_s]] at hg2
    exact halfGaussian_row2_normSq_ge hg2
  have hre_bd (h : Γ) : |(inner (π h)).re| ≤ 2 * r2 h := by
    have hr2_pos : 0 < r2 h := by linarith [hr2_ge h]
    have hre := (cusp_gram_shift s b (-k h) h).2.1
    change (inner (π h)).re = (inner h).re + 4 * ((-k h : ℤ) : ℝ) * r2 h at hre
    rw [Int.cast_neg] at hre; rw [abs_le]
    have hm1 := mul_le_mul_of_nonneg_right (Int.floor_le ((inner h).re / (4 * r2 h) + 1 / 2))
      (show 0 ≤ 4 * r2 h by positivity)
    have hm2 := mul_lt_mul_of_pos_right (Int.sub_one_lt_floor ((inner h).re / (4 * r2 h) + 1 / 2))
      (show 0 < 4 * r2 h by positivity)
    rw [add_mul, div_mul_cancel₀ _ (by positivity)] at hm1
    rw [sub_mul, add_mul, div_mul_cancel₀ _ (by positivity)] at hm2
    constructor <;> linarith
  have him_bd (h : Γ) : 0 ≤ (inner h).im ∧ (inner h).im ≤ 2 * r2 h := by
    have hnn (i : Fin 4) : 0 ≤ decodeSpin (bisectorHyperbolicAction (g_s * h.val) 1) i := by
      have hH : (bisectorHyperbolicAction ((if b then bkH3HalfTranslation else 1) * h.val) 1)ᴴ =
          bisectorHyperbolicAction ((if b then bkH3HalfTranslation else 1) * h.val) 1 := by
        simp [bisectorHyperbolicAction, Matrix.conjTranspose_mul]
      rw [show g_s * h.val = apollonianCuspBase s * ((if b then bkH3HalfTranslation else 1) * h.val) by
          simp [g_s, mul_assoc],
        bisectorHyperbolicAction_mul, ← encodeSpin_decodeSpin _ hH, apollonianCuspBase_action,
        decodeSpin_encodeSpin]
      exact decodeSpin_half_mul_one_nonneg b h (apollonianCuspPerm s i)
    have h2 := hnn 2; have h3 := hnn 3
    simp only [bisectorHyperbolicAction, Matrix.mul_one, decodeSpin] at h2 h3
    change 0 ≤ (inner h).im / 2 at h3; change 0 ≤ r2 h - (inner h).im / 2 at h2
    constructor <;> linarith
  have hfrob_π (h : Γ) : bisectorFrobeniusSq (g_s * (π h).val) ≤ 25 * r2 h := by
    let M : BisectorMatrix := (g_s * (π h).val : BisectorSL2)
    have hH : (M * Mᴴ)ᴴ = M * Mᴴ := by simp [Matrix.conjTranspose_mul]
    have h10 : (M * Mᴴ) 1 0 = (starRingEnd ℂ) ((M * Mᴴ) 0 1) := by
      simpa [Matrix.conjTranspose_apply] using (congrArg (fun X : BisectorMatrix => X 1 0) hH).symm
    have h00_im : ((M * Mᴴ) 0 0).im = 0 := by
      have := congrArg (fun X : BisectorMatrix => (X 0 0).im) hH; simp at this; linarith
    have h11_im : ((M * Mᴴ) 1 1).im = 0 := by
      have := congrArg (fun X : BisectorMatrix => (X 1 1).im) hH; simp at this; linarith
    have hMd : (M * Mᴴ).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_conjTranspose, (g_s * (π h).val).det_coe, star_one, mul_one]
    have hr1 : ((M * Mᴴ) 0 0).re * r2 h = ((M * Mᴴ) 0 1).re ^ 2 + ((M * Mᴴ) 0 1).im ^ 2 + 1 := by
      have hre_d := congrArg Complex.re hMd; rw [Matrix.det_fin_two, h10] at hre_d
      simp [Complex.sub_re, Complex.mul_re, h00_im, h11_im] at hre_d
      have hr2_m : ((M * Mᴴ) 1 1).re = r2 h := hr2_eq h
      rw [hr2_m] at hre_d; linarith
    have hre' : ((M * Mᴴ) 0 1).re ^ 2 ≤ (2 * r2 h) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hre_bd h) 2
    have him' : ((M * Mᴴ) 0 1).im ^ 2 ≤ (2 * r2 h) ^ 2 := by
      have hb := him_bd (π h); rw [hr2_eq h] at hb
      exact pow_le_pow_left₀ hb.1 hb.2 2
    have hr1_le : ((M * Mᴴ) 0 0).re ≤ 24 * r2 h := by nlinarith [hr2_ge h]
    have htr : bisectorFrobeniusSq (g_s * (π h).val) = ((M * Mᴴ) 0 0).re + r2 h := by
      rw [← hr2_eq h]; exact frobeniusSq_eq_gram_diag (g_s * (π h).val)
    linarith
  have hback (h : Γ) : bisectorFrobeniusSq (g_s * h.val) =
      bisectorFrobeniusSq (g_s * (π h).val) + 8 * (k h : ℝ) * (inner (π h)).re +
        16 * (k h : ℝ) ^ 2 * r2 h := by
    have hgs := (cusp_gram_shift s b (k h) (π h)).2.2
    rw [show u_s ^ (k h) * π h = h by dsimp [π]; group, (cusp_gram_shift s b (-k h) h).1] at hgs
    exact hgs
  refine ⟨hinj, hfrob_π, fun h => ?_, fun h => ?_⟩
  · rw [hback h]
    have hmul_abs : |8 * (k h : ℝ) * (inner (π h)).re| ≤ 16 * |(k h : ℝ)| * r2 h := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
      nlinarith [hre_bd h, abs_nonneg (k h : ℝ)]
    have hf_nn : 0 ≤ bisectorFrobeniusSq (g_s * (π h).val) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    by_cases hk0 : k h = 0
    · simp only [hk0, Int.cast_zero, abs_zero, max_eq_left zero_le_one, one_pow, mul_one,
        mul_zero, zero_mul, add_zero]; linarith
    · have hk1 : (1 : ℝ) ≤ |(k h : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      rw [max_eq_right hk1]
      by_cases hk_one : |(k h : ℝ)| = 1
      · rw [hk_one, mul_one] at hmul_abs
        rw [hk_one, one_pow, mul_one, show (k h : ℝ) ^ 2 = 1 by rw [← sq_abs, hk_one, one_pow]]
        linarith [(abs_le.mp hmul_abs).1, hf_nn]
      · have hk2 : (2 : ℝ) ≤ |(k h : ℝ)| := by
          have h1 : (1 : ℤ) ≤ |k h| := Int.one_le_abs hk0
          have hne : |k h| ≠ 1 := fun hh => hk_one (by exact_mod_cast hh)
          exact_mod_cast (show (2 : ℤ) ≤ |k h| by omega)
        rw [show (k h : ℝ) ^ 2 = |(k h : ℝ)| ^ 2 from (sq_abs _).symm]
        have h1 : 8 * |(k h : ℝ)| ^ 2 ≤ 16 * |(k h : ℝ)| ^ 2 - 16 * |(k h : ℝ)| := by nlinarith
        have h2 : (8 / 25 : ℝ) * |(k h : ℝ)| ^ 2 * bisectorFrobeniusSq (g_s * (π h).val) ≤
            8 * |(k h : ℝ)| ^ 2 * r2 h := by
          have := mul_le_mul_of_nonneg_left (hfrob_π h)
            (show 0 ≤ (8 / 25 : ℝ) * |(k h : ℝ)| ^ 2 by positivity)
          linarith
        have h3 : 8 * |(k h : ℝ)| ^ 2 * r2 h ≤
            (16 * |(k h : ℝ)| ^ 2 - 16 * |(k h : ℝ)|) * r2 h :=
          mul_le_mul_of_nonneg_right h1 (by linarith [hr2_ge h])
        linarith [(abs_le.mp hmul_abs).1, hf_nn]
  · rw [hback h]
    have hmul_abs : |8 * (k h : ℝ) * (inner (π h)).re| ≤ 16 * |(k h : ℝ)| * r2 h := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
      nlinarith [hre_bd h, abs_nonneg (k h : ℝ)]
    have hr2_le : r2 h ≤ bisectorFrobeniusSq (g_s * (π h).val) := by
      rw [← hr2_eq h]
      let M : BisectorMatrix := (g_s * (π h).val : BisectorSL2)
      change ((M * Mᴴ) 1 1).re ≤ bisectorFrobeniusSq (g_s * (π h).val)
      have hsum : bisectorFrobeniusSq (g_s * (π h).val) =
          Complex.normSq (M 0 0) + Complex.normSq (M 0 1) + ((M * Mᴴ) 1 1).re := by
        simp [M, bisectorFrobeniusSq, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, Complex.normSq_apply]; ring
      linarith [Complex.normSq_nonneg (M 0 0), Complex.normSq_nonneg (M 0 1)]
    let K := max 1 |(k h : ℝ)|
    have hK1 : 1 ≤ K := le_max_left _ _
    have hK2 : |(k h : ℝ)| ≤ K := le_max_right _ _
    have hKsq : 1 ≤ K ^ 2 := by nlinarith
    have hkm : |(k h : ℝ)| ≤ K ^ 2 := by nlinarith
    have hksq : (k h : ℝ) ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hK2 2
    have hF_nn : 0 ≤ bisectorFrobeniusSq (g_s * (π h).val) := by linarith [hr2_ge h, hr2_le]
    have ht1 : bisectorFrobeniusSq (g_s * (π h).val) ≤
        K ^ 2 * bisectorFrobeniusSq (g_s * (π h).val) := le_mul_of_one_le_left hF_nn hKsq
    have ht2 : |(k h : ℝ)| * r2 h ≤ K ^ 2 * bisectorFrobeniusSq (g_s * (π h).val) :=
      mul_le_mul hkm hr2_le (by linarith [hr2_ge h]) (by positivity)
    have ht3 : (k h : ℝ) ^ 2 * r2 h ≤ K ^ 2 * bisectorFrobeniusSq (g_s * (π h).val) :=
      mul_le_mul hksq hr2_le (by linarith [hr2_ge h]) (by positivity)
    change _ ≤ 33 * K ^ 2 * bisectorFrobeniusSq (g_s * (π h).val)
    linarith [(abs_le.mp hmul_abs).2]

private lemma cusp_south_pullback (s : Fin 6) (b : Bool) :
    let g_s := apollonianCuspBase s * (if b then bkH3HalfTranslation else 1)
    let p_s := boundarySphereAction g_s⁻¹ spinNorth
    ∃ c' : ℝ, 0 < c' ∧
      (g_s : BisectorMatrix)ᴴ * spinLine spinSouth * (g_s : BisectorMatrix) =
        (c' : ℂ) • spinLine (sphereNeg p_s) := by
  intro g_s p_s
  let Q := (g_s : BisectorMatrix)ᴴ * spinLine spinSouth * (g_s : BisectorMatrix)
  have hQH : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc, spinLine_hermitian]
  have hQD : Q.det = 0 := by simp [Q, Matrix.det_mul, spinLine_det]
  have hQtr_pos : 0 < Q.trace.re := by
    have hcyc : Q.trace = ((g_s : BisectorMatrix) * (g_s : BisectorMatrix)ᴴ * spinLine spinSouth).trace := by
      dsimp only [Q]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    rw [hcyc, show (((g_s : BisectorMatrix) * (g_s : BisectorMatrix)ᴴ * spinLine spinSouth).trace).re =
        (((g_s : BisectorMatrix) * (g_s : BisectorMatrix)ᴴ) 1 1).re by
      simp [spinLine_spinSouth, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]]
    linarith [halfGaussian_row2_normSq_ge (show isGaussianMat ((2 : ℂ) • (g_s : BisectorMatrix)) by
      simpa [g_s] using cuspMap_two_gaussian s b 1)]
  have hQim : Q.trace.im = 0 := by
    have h0 : (Q 0 0).im = 0 := by
      have := congrArg (fun M : BisectorMatrix => (M 0 0).im) hQH; simp at this; linarith
    have h1 : (Q 1 1).im = 0 := by
      have := congrArg (fun M : BisectorMatrix => (M 1 1).im) hQH; simp at this; linarith
    simp [Matrix.trace_fin_two, h0, h1]
  let P₀ := (((Q.trace.re)⁻¹ : ℝ) : ℂ) • Q
  obtain ⟨w, hw⟩ : ∃ w : BisectorSphere, spinLine w = P₀ := by
    apply spinLine_of_projector
    · simp [P₀, Matrix.conjTranspose_smul, hQH]
    · rw [Matrix.trace_smul, smul_eq_mul]
      apply Complex.ext <;> simp [hQim, inv_mul_cancel₀ hQtr_pos.ne']
    · rw [Matrix.det_smul, Fintype.card_fin, hQD, mul_zero]
  have horth : (spinLine w * spinLine p_s).trace.re = 0 := by
    have hgp_l : spinLine spinNorth = boundaryProjectorAction g_s (spinLine p_s) := by
      rw [← spinLine_boundarySphereAction]; congr 1
      dsimp only [p_s]; rw [← boundarySphereAction_mul, mul_inv_cancel, boundarySphereAction_one]
    have htr_ne : (bisectorHyperbolicAction g_s (spinLine p_s)).trace ≠ 0 := fun h0 => by
      have h1 : (spinLine spinNorth).trace = 0 := by
        rw [hgp_l, boundaryProjectorAction, h0, inv_zero, zero_smul, Matrix.trace_zero]
      rw [spinLine_trace] at h1; norm_num at h1
    have hmul : bisectorHyperbolicAction g_s (spinLine p_s) =
        (bisectorHyperbolicAction g_s (spinLine p_s)).trace • spinLine spinNorth := by
      rw [hgp_l, boundaryProjectorAction, smul_smul, mul_inv_cancel₀ htr_ne, one_smul]
    have hQorth : (Q * spinLine p_s).trace = 0 := by
      have hcyc : (Q * spinLine p_s).trace =
          (spinLine spinSouth * bisectorHyperbolicAction g_s (spinLine p_s)).trace := by
        dsimp only [Q, bisectorHyperbolicAction]
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
      rw [hcyc, hmul, Matrix.mul_smul, Matrix.trace_smul,
        show spinLine spinSouth * spinLine spinNorth = 0 by
          rw [spinLine_spinSouth, spinLine_spinNorth, spinPole]
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
        Matrix.trace_zero, smul_zero]
    rw [hw, Matrix.smul_mul, Matrix.trace_smul, hQorth, smul_zero, Complex.zero_re]
  have hw_eq : w = sphereNeg p_s := by
    have h1 := spinLine_mul_trace_re w p_s; rw [horth] at h1
    have h2 := dist_sphereNeg_sq p_s w; rw [dist_comm] at h1 h2
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  refine ⟨Q.trace.re, hQtr_pos, ?_⟩
  rw [← hw_eq, hw]; dsimp only [P₀]
  rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hQtr_pos.ne', Complex.ofReal_one, one_smul]

private lemma cusp_coset_atom_zero (A : BisectorCartan)
    (P : PattersonData (bkAppendixH3Subgroup 1) A) (s : Fin 6) (b : Bool) :
    (P.ν₀ : Measure BisectorSphere)
      {boundarySphereAction (apollonianCuspBase s * (if b then bkH3HalfTranslation else 1))⁻¹
        spinNorth} = 0 := by
  let Γ := bkAppendixH3Subgroup 1
  let g_s := apollonianCuspBase s * (if b then bkH3HalfTranslation else 1)
  let p_s := boundarySphereAction g_s⁻¹ spinNorth
  let u_s : Γ := ⟨g_s⁻¹ * northShift.val * g_s, cuspSym_inv_conj_mem s b northShift.property⟩
  let inner (h : Γ) : ℂ := (((g_s * h.val : BisectorSL2) : BisectorMatrix) *
    ((g_s * h.val : BisectorSL2) : BisectorMatrix)ᴴ) 0 1
  let r2 (h : Γ) : ℝ := ((((g_s * h.val : BisectorSL2) : BisectorMatrix) *
    ((g_s * h.val : BisectorSL2) : BisectorMatrix)ᴴ) 1 1).re
  let k (h : Γ) : ℤ := ⌊(inner h).re / (4 * r2 h) + 1 / 2⌋
  let π (h : Γ) : Γ := u_s ^ (-k h) * h
  obtain ⟨hinj, hfrob_π, hfrob_lo, hfrob_hi⟩ := cusp_coset_frob_bounds s b
  let B : ℝ := bisectorFrobeniusSq g_s
  have hB_ge : 2 ≤ B := by
    have hcan : Real.exp (A.radial g_s) * Real.exp (-A.radial g_s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hge : 2 ≤ Real.exp (A.radial g_s) + Real.exp (-A.radial g_s) := by
      nlinarith [sq_nonneg (Real.exp (A.radial g_s) - 1), Real.exp_pos (-A.radial g_s)]
    exact hge.trans_eq (frobeniusSq_eq_exp_add A g_s).symm
  have hfrob_comp (h : Γ) : B⁻¹ * Real.exp (A.radial h.val) ≤ bisectorFrobeniusSq (g_s * h.val) ∧
      bisectorFrobeniusSq (g_s * h.val) ≤ 2 * B * Real.exp (A.radial h.val) := by
    have h1 := frobeniusSq_eq_exp_add A h.val
    have he_le : Real.exp (-A.radial h.val) ≤ Real.exp (A.radial h.val) :=
      Real.exp_le_exp.mpr (by linarith [A.radial_nonneg h.val])
    have hm := frobeniusSq_mul_le g_s⁻¹ (g_s * h.val)
    rw [← mul_assoc, inv_mul_cancel, one_mul, frobeniusSq_inv_eq] at hm
    have hlower := mul_le_mul_of_nonneg_left (show Real.exp (A.radial h.val) ≤
      B * bisectorFrobeniusSq (g_s * h.val) by dsimp [B]; linarith [Real.exp_pos (-A.radial h.val)])
      (show 0 ≤ B⁻¹ by positivity)
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity : B ≠ 0), one_mul] at hlower
    exact ⟨hlower, (frobeniusSq_mul_le g_s h.val).trans (by dsimp [B]; nlinarith [Real.exp_pos (A.radial h.val)])⟩
  let C : ℝ := Real.log (66 * B ^ 2 / (8 / 25)) + Real.log (2 * B ^ 2) + 1
  have hC0 : 0 ≤ C := by
    dsimp only [C]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 66 * B ^ 2 / (8 / 25) by nlinarith),
      Real.log_nonneg (show (1 : ℝ) ≤ 2 * B ^ 2 by nlinarith)]
  have hlo (g : Γ) : A.radial (π g).val + 2 * Real.log (max 1 |(k g : ℝ)|) - C ≤ A.radial g.val := by
    have hm1 : 1 ≤ max 1 |(k g : ℝ)| := le_max_left _ _
    have hstep : (8 / 25) * B⁻¹ * (max 1 |(k g : ℝ)|) ^ 2 * Real.exp (A.radial (π g).val) ≤
        2 * B * Real.exp (A.radial g.val) := by
      have h1 : (8 / 25 : ℝ) * (max 1 |(k g : ℝ)|) ^ 2 * (B⁻¹ * Real.exp (A.radial (π g).val)) ≤
          (8 / 25) * (max 1 |(k g : ℝ)|) ^ 2 * bisectorFrobeniusSq (g_s * (π g).val) :=
        mul_le_mul_of_nonneg_left (hfrob_comp (π g)).1 (by positivity)
      have h2 := h1.trans ((hfrob_lo g).trans (hfrob_comp g).2)
      have heq : (8 / 25 : ℝ) * B⁻¹ * (max 1 |(k g : ℝ)|) ^ 2 * Real.exp (A.radial (π g).val) =
          (8 / 25) * (max 1 |(k g : ℝ)|) ^ 2 * (B⁻¹ * Real.exp (A.radial (π g).val)) := by ring
      linarith
    have hlog := Real.log_le_log (by positivity) hstep
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_pow, Nat.cast_ofNat, Real.log_exp, Real.log_exp] at hlog
    have hC_ge : Real.log (2 * B) - Real.log ((8 / 25) * B⁻¹) ≤ C := by
      rw [← Real.log_div (by positivity) (by positivity),
        show 2 * B / ((8 / 25) * B⁻¹) = 2 * B ^ 2 / (8 / 25) by field_simp [(by positivity : B ≠ 0)]]
      dsimp only [C]
      linarith [Real.log_le_log (by positivity) (show 2 * B ^ 2 / (8 / 25) ≤ 66 * B ^ 2 / (8 / 25) by nlinarith),
        Real.log_nonneg (show (1 : ℝ) ≤ 2 * B ^ 2 by nlinarith)]
    linarith
  have hhi (g : Γ) : A.radial g.val ≤ A.radial (π g).val + 2 * Real.log (max 1 |(k g : ℝ)|) + C := by
    have hm1 : 1 ≤ max 1 |(k g : ℝ)| := le_max_left _ _
    have hstep : B⁻¹ * Real.exp (A.radial g.val) ≤
        66 * B * (max 1 |(k g : ℝ)|) ^ 2 * Real.exp (A.radial (π g).val) :=
      (hfrob_comp g).1.trans ((hfrob_hi g).trans
        ((mul_le_mul_of_nonneg_left (hfrob_comp (π g)).2 (by positivity)).trans_eq (by ring)))
    have hlog := Real.log_le_log (by positivity) hstep
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Nat.cast_ofNat, Real.log_exp, Real.log_exp] at hlog
    have hC_ge : Real.log (66 * B) - Real.log B⁻¹ ≤ C := by
      rw [← Real.log_div (by positivity) (by positivity),
        show 66 * B / B⁻¹ = 66 * B ^ 2 by field_simp [(by positivity : B ≠ 0)]]
      dsimp only [C]
      linarith [Real.log_le_log (by positivity) (show 66 * B ^ 2 ≤ 66 * B ^ 2 / (8 / 25) by nlinarith),
        Real.log_nonneg (show (1 : ℝ) ≤ 2 * B ^ 2 by nlinarith)]
    linarith
  obtain ⟨c', hc'_pos, hQ_eq⟩ := cusp_south_pullback s b
  have htail (K : ℕ) : ∃ (ε : ℝ) (F : Finset Γ), 0 < ε ∧ ∀ g ∉ F,
      dist (A.left g.val) p_s < ε → K ≤ (k g).natAbs := by
    let D : ℝ := 825 * ((K : ℝ) + 1) ^ 2 * c'
    have hD_pos : 0 < D := by positivity
    let ε : ℝ := Real.sqrt (1 / (D * B)); let R : ℝ := Real.log (4 * D * B) / 2
    let F : Finset Γ := (boundary_radial_finite Γ A (spin_height_finite 1) R).toFinset
    refine ⟨ε, F, Real.sqrt_pos.mpr (by positivity), fun g hgF hdist => ?_⟩
    by_contra hlt
    have hk_le : max 1 |(k g : ℝ)| ≤ (K : ℝ) + 1 := by
      apply max_le (by linarith [Nat.cast_nonneg (α := ℝ) K])
      rw [show |(k g : ℝ)| = ((k g).natAbs : ℝ) by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      exact_mod_cast (Nat.lt_of_not_ge hlt).le.trans (Nat.le_succ K)
    have hr2_eq : r2 g = c' * (Real.exp (A.radial g.val) * (dist (A.left g.val) p_s ^ 2 / 4) +
        Real.exp (-A.radial g.val) * (1 - dist (A.left g.val) p_s ^ 2 / 4)) := by
      have h1 : r2 g = (((g_s * g.val : BisectorSL2) : BisectorMatrix) *
          ((g_s * g.val : BisectorSL2) : BisectorMatrix)ᴴ * spinLine spinSouth).trace.re := by
        simp [r2, spinLine_spinSouth, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      have h2 : (((g_s * g.val : BisectorSL2) : BisectorMatrix) *
          ((g_s * g.val : BisectorSL2) : BisectorMatrix)ᴴ * spinLine spinSouth).trace =
          (((g.val : BisectorMatrix) * (g.val : BisectorMatrix)ᴴ) *
            ((g_s : BisectorMatrix)ᴴ * spinLine spinSouth * (g_s : BisectorMatrix))).trace := by
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      rw [h1, h2, hQ_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        bisectorCartan_left_gram A g.val, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, spinLine_mul_neg_trace_re,
        spinLine_mul_trace_re,
        show dist (sphereNeg (A.left g.val)) (sphereNeg p_s) = dist (A.left g.val) p_s by
          change dist (-(A.left g.val).val) (-p_s.val) = dist (A.left g.val).val p_s.val
          exact dist_neg_neg _ _]
    have hlow : B⁻¹ * Real.exp (A.radial g.val) ≤ D * (Real.exp (A.radial g.val) * (ε ^ 2 / 4) +
        Real.exp (-A.radial g.val)) := by
      have hstep : B⁻¹ * Real.exp (A.radial g.val) ≤ 825 * ((K : ℝ) + 1) ^ 2 * r2 g :=
        (hfrob_comp g).1.trans ((hfrob_hi g).trans
          ((mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk_le 2) (by norm_num))
            (hfrob_π g) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
            (by positivity)).trans_eq (by ring)))
      have hr2_le : r2 g ≤ c' * (Real.exp (A.radial g.val) * (ε ^ 2 / 4) + Real.exp (-A.radial g.val)) := by
        rw [hr2_eq]
        refine mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg hdist.le 2)
            (by norm_num)) (Real.exp_pos _).le)
          (mul_le_of_le_one_right (Real.exp_pos _).le (sub_le_self _ (by positivity)))) hc'_pos.le
      exact hstep.trans ((mul_le_mul_of_nonneg_left hr2_le (by positivity)).trans_eq (by dsimp [D]; ring))
    have hrad_gt : R < A.radial g.val := by
      by_contra hle; exact hgF ((Set.Finite.mem_toFinset _).mpr (le_of_not_gt hle))
    have ht1 : D * (Real.exp (A.radial g.val) * (ε ^ 2 / 4)) =
        (1 / 4) * B⁻¹ * Real.exp (A.radial g.val) := by
      rw [Real.sq_sqrt (by positivity)]; field_simp [hD_pos.ne', (by positivity : B ≠ 0)]
    have ht2 : D * Real.exp (-A.radial g.val) < (1 / 4) * B⁻¹ * Real.exp (A.radial g.val) := by
      have h2R : 4 * D * B < Real.exp (2 * A.radial g.val) :=
        (by rw [show 2 * R = Real.log (4 * D * B) by dsimp [R]; ring, Real.exp_log (by positivity)] :
          4 * D * B = Real.exp (2 * R)).trans_lt (Real.exp_lt_exp.mpr (by linarith))
      have hm := mul_lt_mul_of_pos_right h2R (show 0 < (1 / 4) * B⁻¹ * Real.exp (-A.radial g.val) by positivity)
      have hL : 4 * D * B * ((1 / 4) * B⁻¹ * Real.exp (-A.radial g.val)) = D * Real.exp (-A.radial g.val) := by
        field_simp [(by positivity : B ≠ 0)]
      have hR : Real.exp (2 * A.radial g.val) * ((1 / 4) * B⁻¹ * Real.exp (-A.radial g.val)) =
          (1 / 4) * B⁻¹ * Real.exp (A.radial g.val) := by
        calc _ = (1 / 4) * B⁻¹ * (Real.exp (2 * A.radial g.val) * Real.exp (-A.radial g.val)) := by ring
          _ = _ := by rw [← Real.exp_add, show 2 * A.radial g.val + -A.radial g.val = A.radial g.val by ring]
      linarith
    rw [mul_add] at hlow; linarith [show 0 < B⁻¹ * Real.exp (A.radial g.val) by positivity]
  exact patterson_atom_zero_of_coset_shift P
    (show 1 < bisectorCriticalExponent (bkAppendixH3Subgroup 1) A by linarith [(Growth.exponent_bounds A).1])
    p_s π k C hC0
    hinj (fun g => by linarith [hlo g, Real.log_nonneg (le_max_left 1 |(k g : ℝ)|)]) hlo hhi htail

private lemma parabolic_mem_limitSet (A : BisectorCartan)
    (P : PattersonData (bkAppendixH3Subgroup 1) A) {p : BisectorSphere}
    (hp : p ∈ parabolicFixedSet (bkAppendixH3Subgroup 1)) :
    p ∈ boundaryAngularLimitSet (bkAppendixH3Subgroup 1) A := by
  apply P.h_supp; rw [Measure.mem_support_iff_forall]; intro U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr, hball⟩
  have hpos := conformal_parabolic_cap_pos P.h_conf p hp hr
  have hnz : (P.ν₀ : Measure BisectorSphere) (bisectorCap p r) ≠ 0 := fun h0 => by simp [h0] at hpos
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hnz) (measure_mono hball)

/-- Every parabolic fixed point of `bkAppendixH3Subgroup 1` has zero `P.ν₀`-mass. -/
theorem apollonian_parabolic_atom_zero (A : BisectorCartan)
    (P : PattersonData (bkAppendixH3Subgroup 1) A) {p : BisectorSphere}
    (hp : p ∈ parabolicFixedSet (bkAppendixH3Subgroup 1)) :
    (P.ν₀ : Measure BisectorSphere) {p} = 0 := by
  rcases apollonian_limit_conical_or_parabolic A (parabolic_mem_limitSet A P hp) with hcon | ⟨g, s, b, rfl⟩
  · exact (parabolic_not_conical A hp apollonianConicalConst hcon).elim
  · let q := boundarySphereAction (apollonianCuspBase s * (if b then bkH3HalfTranslation else 1))⁻¹
      spinNorth
    have h0 : (P.ν₀ : Measure BisectorSphere) {q} = 0 := cusp_coset_atom_zero A P s b
    have hconf := boundary_conformal_set P.h_conf g⁻¹ (MeasurableSet.singleton q)
    have him : boundarySphereAction (g⁻¹).val⁻¹ '' {q} = {boundarySphereAction g.val q} := by
      rw [Subgroup.coe_inv, inv_inv, Set.image_singleton]
    rw [him, Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure] at hconf
    exact hconf

/-- The set of parabolic fixed points of `bkAppendixH3Subgroup 1` is countable. -/
theorem apollonian_parabolic_countable :
    (parabolicFixedSet (bkAppendixH3Subgroup 1)).Countable := by
  obtain ⟨A⟩ := spin_cartan_exists
  obtain ⟨P⟩ := exists_patterson_conformal_data (bkAppendixH3Subgroup 1) A (spin_height_finite 1)
    (zero_lt_one.trans (show 1 < bisectorCriticalExponent (bkAppendixH3Subgroup 1) A by
      linarith [(Growth.exponent_bounds A).1]))
  refine (Set.countable_range (fun q : bkAppendixH3Subgroup 1 × Fin 6 × Bool =>
    boundarySphereAction q.1.val (boundarySphereAction
      (apollonianCuspBase q.2.1 * (if q.2.2 then bkH3HalfTranslation else 1))⁻¹ spinNorth))).mono ?_
  intro p hp
  rcases apollonian_limit_conical_or_parabolic A (parabolic_mem_limitSet A P hp) with hcon | ⟨g, s, b, rfl⟩
  · exact (parabolic_not_conical A hp apollonianConicalConst hcon).elim
  · exact ⟨(g, s, b), rfl⟩

/-- The set of parabolic fixed points of `bkAppendixH3Subgroup 1` has zero `P.ν₀`-measure. -/
theorem apollonian_parabolic_measure_zero (A : BisectorCartan)
    (P : PattersonData (bkAppendixH3Subgroup 1) A) :
    (P.ν₀ : Measure BisectorSphere) (parabolicFixedSet (bkAppendixH3Subgroup 1)) = 0 := by
  have : Countable (parabolicFixedSet (bkAppendixH3Subgroup 1)) :=
    apollonian_parabolic_countable.to_subtype
  rw [show parabolicFixedSet (bkAppendixH3Subgroup 1) =
    ⋃ p : parabolicFixedSet (bkAppendixH3Subgroup 1), ({p.1} : Set BisectorSphere) by
      ext x; simp]
  exact measure_iUnion_null fun p => apollonian_parabolic_atom_zero A P p.2

/-- The conical limit set has full `P.ν₀`-measure `1`. -/
theorem apollonian_conical_full_measure (A : BisectorCartan)
    (P : PattersonData (bkAppendixH3Subgroup 1) A) :
    (P.ν₀ : Measure BisectorSphere)
      (conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst) = 1 := by
  let ν : Measure BisectorSphere := P.ν₀
  have hsub : ν.support \ parabolicFixedSet (bkAppendixH3Subgroup 1) ⊆
      conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst := by
    intro z ⟨hz_supp, hz_npar⟩
    rcases apollonian_limit_conical_or_parabolic A (P.h_supp hz_supp) with hcon | ⟨g, s, b, rfl⟩
    · exact hcon
    · exact (hz_npar (cusp_orbit_mem_parabolic s b g)).elim
  have hsupp_one : ν ν.support = 1 := by
    have hcompl : ν ν.supportᶜ = 0 := by have := Measure.support_mem_ae (μ := ν); rwa [] at this
    have hu := measure_union (μ := ν) (disjoint_compl_right (a := ν.support))
      (Measure.isClosed_support (μ := ν)).isOpen_compl.measurableSet
    rw [Set.union_compl_self, measure_univ, hcompl, add_zero] at hu; exact hu.symm
  have hdiff_one : ν (ν.support \ parabolicFixedSet (bkAppendixH3Subgroup 1)) = 1 := by
    have hle1 : ν ν.support ≤ ν (ν.support \ parabolicFixedSet (bkAppendixH3Subgroup 1)) +
        ν (parabolicFixedSet (bkAppendixH3Subgroup 1)) :=
      (measure_mono (fun x hx => by by_cases h : x ∈ parabolicFixedSet (bkAppendixH3Subgroup 1) <;> simp [hx, h])).trans
        (measure_union_le _ _)
    rw [hsupp_one, apollonian_parabolic_measure_zero A P, add_zero] at hle1
    exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) hle1
  exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    (hdiff_one ▸ measure_mono hsub)

/-- Non-circular critical divergence of the Poincaré series of `bkAppendixH3Subgroup 1` at `δ`. -/
theorem apollonian_critical_diverges (A : BisectorCartan) :
    ¬ Summable (fun g : bkAppendixH3Subgroup 1 =>
      Real.exp (-bisectorCriticalExponent (bkAppendixH3Subgroup 1) A * A.radial g.val)) := by
  let Γ := bkAppendixH3Subgroup 1
  let δ := bisectorCriticalExponent Γ A
  have hδ : 0 < δ := zero_lt_one.trans (show 1 < δ by linarith [(Growth.exponent_bounds A).1])
  obtain ⟨P⟩ := exists_patterson_conformal_data Γ A (spin_height_finite 1) hδ
  let ν : Measure BisectorSphere := P.ν₀
  let C₀ := apollonianConicalConst
  have hC₀ : 0 ≤ C₀ := by norm_num [C₀, apollonianConicalConst, apollonianThickHeight]
  have hfull : ν (conicalLimitSet Γ A C₀) = 1 := apollonian_conical_full_measure A P
  intro hsum
  let M : ℝ := (1 + C₀ ^ 2 / 4) ^ δ
  let f : Γ → ℝ := fun g => M * Real.exp (-δ * A.radial g.val)
  have hf_nn (g : Γ) : 0 ≤ f g := mul_nonneg (by positivity) (Real.exp_pos _).le
  have hf_sum : Summable f := hsum.mul_left M
  have hF_ex : ∃ F : Finset Γ, (∑' g : Γ, f g) - 1 / 2 < ∑ g ∈ F, f g :=
    (hf_sum.hasSum.eventually (eventually_gt_nhds (by linarith))).exists
  obtain ⟨F, hF⟩ := hF_ex
  let R : ℝ := if hFne : F.Nonempty then F.sup' hFne (fun g => A.radial g.val) + 1 else 0
  let Bset : Γ → Set BisectorSphere := fun g =>
    if g ∈ F then ∅ else bisectorCap (A.left g.val) (C₀ * Real.exp (-A.radial g.val))
  let ftail : Γ → ℝ := fun g => if g ∈ F then 0 else f g
  let fhead : Γ → ℝ := fun g => if g ∈ F then f g else 0
  have hcov : conicalLimitSet Γ A C₀ ⊆ ⋃ g : Γ, Bset g := by
    intro z hz; obtain ⟨g, hR, hdist⟩ := hz R
    have hgF : g ∉ F := fun hmem => by
      have hFne : F.Nonempty := ⟨g, hmem⟩
      have hle := Finset.le_sup' (fun x : Γ => A.radial x.val) hmem
      have hReq : R = F.sup' hFne (fun x => A.radial x.val) + 1 := by simp [R, hFne]
      linarith
    exact Set.mem_iUnion.mpr ⟨g, by simpa [Bset, hgF, bisectorCap, dist_comm] using hdist⟩
  have hm1 : (1 : ℝ≥0∞) ≤ ∑' g : Γ, ν (Bset g) :=
    hfull ▸ (measure_mono hcov).trans (measure_iUnion_le _)
  have hm2 : ∑' g : Γ, ν (Bset g) ≤ ∑' g : Γ, ENNReal.ofReal (ftail g) :=
    Summable.tsum_le_tsum (fun g => by
      dsimp only [Bset, ftail]; split_ifs
      · simp
      · rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
        exact ENNReal.ofReal_le_ofReal (conformal_cartan_shadow_le A hδ P.h_conf g hC₀))
      CompleteLattice.summable CompleteLattice.summable
  have hft_nn (g : Γ) : 0 ≤ ftail g := by dsimp [ftail]; split_ifs <;> [exact le_rfl; exact hf_nn g]
  have hft_sum : Summable ftail := hf_sum.of_nonneg_of_le hft_nn fun g => by
    dsimp [ftail]; split_ifs <;> [exact hf_nn g; exact le_rfl]
  have hfh_sum : Summable fhead := summable_of_ne_finset_zero (s := F) fun g hg => by simp [fhead, hg]
  have hsum_eq : (∑ g ∈ F, f g) + ∑' g : Γ, ftail g = ∑' g : Γ, f g := by
    have h1 : ∑' g : Γ, fhead g = ∑ g ∈ F, f g := by
      rw [tsum_eq_sum (s := F) (fun g hg => by simp [fhead, hg])]
      exact Finset.sum_congr rfl fun g hg => by simp [fhead, hg]
    rw [← h1, ← hfh_sum.tsum_add hft_sum]
    refine tsum_congr fun g => ?_; dsimp [fhead, ftail]; split_ifs <;> ring
  have hm3 : ∑' g : Γ, ENNReal.ofReal (ftail g) = ENNReal.ofReal (∑' g : Γ, ftail g) :=
    (ENNReal.ofReal_tsum_of_nonneg hft_nn hft_sum).symm
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm1.trans (hm2.trans_eq hm3))
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (tsum_nonneg hft_nn)] at hreal
  linarith

end Kontorovich.ApollonianLocalGlobal
