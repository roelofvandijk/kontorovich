module

public import Kontorovich.ApollonianLocalGlobal.SpinEulerProjector
import PaperLib.InformationTheory.QuantumEntropy.BlochSphere
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Cartan
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators Matrix
open Matrix

private def cartanPhase (z : ℂ) : BisectorMatrix :=
  diagonal ![z, star z]

private theorem cartanPhase_mul (z w : ℂ) :
    cartanPhase z * cartanPhase w = cartanPhase (z * w) := by
  unfold cartanPhase
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [star_mul, mul_comm]

private theorem cartanPhase_adjoint (z : ℂ) : (cartanPhase z)ᴴ = cartanPhase (star z) := by
  unfold cartanPhase
  rw [diagonal_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem bisectorEulerSection_det (x : BisectorSphere) :
    (bisectorEulerSection x).det = 1 := by
  let v := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3) x.val
  let t := Real.arccos (v 2) / 2
  let p := Complex.exp (↑((Complex.arg ⟨v 0, v 1⟩) / 2) * Complex.I)
  let a := p * (Real.cos t : ℂ)
  let b := star p * (Real.sin t : ℂ)
  change (!![a, -star b; b, star a] : BisectorMatrix).det = 1
  have h := congrArg (fun M : BisectorMatrix => M 0 0) (bisectorEulerSection_unitary x).1
  change ((!![a, -star b; b, star a] : BisectorMatrix) * (!![a, -star b; b, star a] : BisectorMatrix)ᴴ) 0 0 = 1 at h
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, star_neg, star_star] at h
  rw [Matrix.det_fin_two_of]
  linear_combination h

/-- The projectors in the paper have the opposite second Pauli coordinate
from the convention used in `QuantumInformation.blochState`. -/
private theorem spin_projector_of_unitary (U : specialUnitaryGroup (Fin 2) ℂ) :
    ∃ x : BisectorSphere,
      (U : BisectorMatrix) * (!![1, 0; 0, 0] : BisectorMatrix) * (U : BisectorMatrix)ᴴ =
        spinLine x := by
  let u : BisectorMatrix := U
  let ψ : Fin 2 → ℂ := fun i => u i 0
  have hu : uᴴ * u = 1 := U.2.1.1
  have hψ : star ψ ⬝ᵥ ψ = 1 := by
    simpa [ψ, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
      using congrArg (fun M : BisectorMatrix => M 0 0) hu
  obtain ⟨v, hv, hprojector⟩ := QuantumInformation.exists_blochState_of_rankOne hψ
  let q : Fin 3 → ℝ := ![v 0, -v 1, v 2]
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)
  have he : ‖e.symm q‖ = 1 := by
    have hsq : ‖e.symm q‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simpa [e, q, dotProduct, Fin.sum_univ_three, sq, add_assoc] using hv
    nlinarith [norm_nonneg (e.symm q)]
  let x : BisectorSphere := ⟨e.symm q, by simpa using he⟩
  refine ⟨x, ?_⟩
  change u * (!![1, 0; 0, 0] : BisectorMatrix) * uᴴ = spinLine x
  calc
    _ = Matrix.vecMulVec ψ (star ψ) := by
      ext i j
      simp [ψ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.vecMulVec_apply]
    _ = QuantumInformation.blochState v := hprojector
    _ = spinLine x := by
      have hx : e x.val = q := e.apply_symm_apply q
      simp only [spinLine, ← show e = EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3) from rfl, hx,
        QuantumInformation.blochState_def, QuantumInformation.blochMatrix_apply]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [q, Complex.ofReal_mul] <;> ring

/-- Two lifts of the same projector differ by a diagonal phase. -/
private theorem spin_euler_phase (U : specialUnitaryGroup (Fin 2) ℂ) :
    ∃ (x : BisectorSphere) (z : ℂ), ‖z‖ = 1 ∧
      (U : BisectorMatrix) = bisectorEulerSection x * cartanPhase z := by
  obtain ⟨x, hx⟩ := spin_projector_of_unitary U
  let u : BisectorMatrix := U
  let E := bisectorEulerSection x
  let P : BisectorMatrix := !![1, 0; 0, 0]
  let W := Eᴴ * u
  have hE := bisectorEulerSection_unitary x
  have hU : uᴴ * u = 1 := U.2.1.1
  have hproj : u * P * uᴴ = E * P * Eᴴ :=
    hx.trans (bisectorEulerSection_projector x).symm
  have hcomm : W * P = P * W := by
    change Eᴴ * u * P = P * (Eᴴ * u)
    have h := congrArg (fun M : BisectorMatrix => Eᴴ * M * u) hproj
    change Eᴴ * (u * P * uᴴ) * u = Eᴴ * (E * P * Eᴴ) * u at h
    simp only [mul_assoc] at h ⊢
    rw [hU, mul_one, ← mul_assoc Eᴴ E, hE.2, one_mul] at h
    exact h
  have h01 : W 0 1 = 0 := by
    have h := congrArg (fun M : BisectorMatrix => M 0 1) hcomm
    simpa [P, Matrix.mul_apply, Fin.sum_univ_two] using h.symm
  have h10 : W 1 0 = 0 := by
    have h := congrArg (fun M : BisectorMatrix => M 1 0) hcomm
    simpa [P, Matrix.mul_apply, Fin.sum_univ_two] using h
  have hW : Wᴴ * W = 1 := by
    change (Eᴴ * u)ᴴ * (Eᴴ * u) = _
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
    rw [← mul_assoc E Eᴴ, hE.1, one_mul, hU]
  have hWdet : W.det = 1 := by
    have hdet : u.det = 1 := U.2.2
    simp [W, E, Matrix.det_mul, Matrix.det_conjTranspose, bisectorEulerSection_det, hdet]
  let z := W 0 0
  have hz : star z * z = 1 := by
    have h := congrArg (fun M : BisectorMatrix => M 0 0) hW
    simpa [z, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h10] using h
  have hnorm : ‖z‖ = 1 := by
    have hsq := hz
    rw [mul_comm, Complex.star_def, Complex.mul_conj'] at hsq
    have hre : ‖z‖ ^ 2 = 1 := by exact_mod_cast hsq
    nlinarith [norm_nonneg z]
  have hz' : W 1 1 = star z := by
    rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at hWdet
    calc
      W 1 1 = (star z * z) * W 1 1 := by rw [hz, one_mul]
      _ = star z := by rw [mul_assoc, hWdet, mul_one]
  have hW' : W = cartanPhase z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cartanPhase, z, h01, h10, hz']
  refine ⟨x, z, hnorm, ?_⟩
  change u = E * cartanPhase z
  rw [← hW']
  change u = E * (Eᴴ * u)
  rw [← mul_assoc, show E * Eᴴ = 1 from hE.1, one_mul]

/-- Every diagonal unitary phase has a representative in the prescribed arc. -/
private theorem cartanPhase_of_norm_eq_one (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ u ∈ Set.Ico (0 : ℝ) 1, cartanPhase z = bisectorTwistDiagonal u := by
  have hp := Real.two_pi_pos
  have harg := Complex.arg_le_pi z
  have harg' := Complex.neg_pi_lt_arg z
  have hpolar : Complex.exp (↑z.arg * Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  let θ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
  have hθ : 0 ≤ θ ∧ θ < 2 * Real.pi := by
    dsimp [θ]
    split <;> constructor <;> linarith [Real.pi_pos]
  have hexp : Complex.exp (↑θ * Complex.I) = z := by
    dsimp [θ]
    split
    · exact hpolar
    · push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hpolar]
  let u := θ / (2 * Real.pi)
  have hu : 2 * Real.pi * u = θ := by
    dsimp [u]
    field_simp
  refine ⟨u, ⟨div_nonneg hθ.1 hp.le, (div_lt_one hp).2 hθ.2⟩, ?_⟩
  unfold bisectorTwistDiagonal
  rw [hu, hexp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cartanPhase]

/-- Pointwise Cartan coordinates, including the compact-locus condition. -/
private theorem spin_cartan_coordinates (g : BisectorSL2) :
    ∃ (x y : BisectorSphere) (t u : ℝ), 0 ≤ t ∧
      (0 < t ↔ (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) ≠ 1) ∧
      u ∈ Set.Ico (0 : ℝ) 1 ∧
      (g : BisectorMatrix) = bisectorEulerSection x * bisectorCartanDiagonal t *
        bisectorTwistDiagonal u * (bisectorEulerSection y)ᴴ := by
  obtain ⟨d, ⟨hd, hanti, hprod, U, V, hg⟩, _⟩ :=
    Matrix.SpecialLinearGroup.existsUnique_pos_antitone_and_eq_specialUnitary_mul_diagonal_mul_specialUnitary g
  let D : BisectorMatrix := diagonal (fun i => (d i : ℂ))
  let A : BisectorMatrix := U
  let B : BisectorMatrix := V
  change (g : BisectorMatrix) = A * D * B at hg
  rw [Fin.prod_univ_two] at hprod
  have hd0 : 1 ≤ d 0 := by
    have h := mul_le_mul_of_nonneg_left (hanti (show (0 : Fin 2) ≤ 1 by decide)) (hd 0).le
    exact (sq_le_sq₀ zero_le_one (hd 0).le).mp (by nlinarith)
  let t := 2 * Real.log (d 0)
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (Real.log_nonneg hd0)
  have htpos : 0 < t ↔ d 0 ≠ 1 := by
    constructor
    · intro h he
      simp [t, he] at h
    · intro h
      exact mul_pos (by norm_num) (Real.log_pos (lt_of_le_of_ne hd0 (Ne.symm h)))
  have ht0 : Real.exp (t / 2) = d 0 := by
    rw [show t / 2 = Real.log (d 0) by dsimp [t]; ring, Real.exp_log (hd 0)]
  have ht1 : Real.exp (-t / 2) = d 1 := by
    rw [show -t / 2 = -(Real.log (d 0)) by dsimp [t]; ring, Real.exp_neg, Real.exp_log (hd 0)]
    rw [← one_div, div_eq_iff (hd 0).ne', mul_comm, hprod]
  have hD : D = bisectorCartanDiagonal t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, bisectorCartanDiagonal, ht0, ht1]
  have hDadj : Dᴴ = D := by
    simp [D, Pi.star_apply]
  have hA : Aᴴ * A = 1 := U.2.1.1
  have hB : B * Bᴴ = 1 := V.2.1.2
  have hB' : Bᴴ * B = 1 := V.2.1.1
  have hgram : (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = Bᴴ * (D * D) * B := by
    rw [hg]
    simp only [Matrix.conjTranspose_mul, hDadj, mul_assoc]
    rw [← mul_assoc Aᴴ A, hA, one_mul]
  have hcompact : (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = 1 ↔ D * D = 1 := by
    rw [hgram]
    constructor
    · intro h
      have h' := congrArg (fun M : BisectorMatrix => B * M * Bᴴ) h
      change B * (Bᴴ * (D * D) * B) * Bᴴ = B * 1 * Bᴴ at h'
      simp only [mul_assoc, hB, mul_one] at h'
      rw [← mul_assoc B Bᴴ, hB, one_mul] at h'
      exact h'
    · intro h
      rw [h, mul_one, hB']
  have hcompact' : D * D = 1 ↔ d 0 = 1 := by
    constructor
    · intro h
      have h' := congrArg (fun M : BisectorMatrix => M 0 0) h
      have hd' : d 0 * d 0 = 1 := by
        exact_mod_cast (show (d 0 : ℂ) * (d 0 : ℂ) = 1 by simpa [D] using h')
      nlinarith [hd 0]
    · intro h
      have h' : d 1 = 1 := by simpa [h] using hprod
      have hD' : D = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [D, h, h']
      simp [hD']
  obtain ⟨x, z, hz, hx⟩ := spin_euler_phase U
  obtain ⟨y, w, hw, hy⟩ := spin_euler_phase (star V)
  change A = bisectorEulerSection x * cartanPhase z at hx
  change Bᴴ = bisectorEulerSection y * cartanPhase w at hy
  have hy' : B = cartanPhase (star w) * (bisectorEulerSection y)ᴴ := by
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, cartanPhase_adjoint]
      using congrArg Matrix.conjTranspose hy
  obtain ⟨u, hu, huz⟩ := cartanPhase_of_norm_eq_one (z * star w)
    (by simp [hz, hw])
  refine ⟨x, y, t, u, ht, htpos.trans (not_congr (hcompact.trans hcompact')).symm, hu, ?_⟩
  have hcomm : cartanPhase z * D = D * cartanPhase z := (Matrix.commute_diagonal _ _).eq
  rw [hg, hx, hy', ← hD, ← huz, ← cartanPhase_mul]
  rw [mul_assoc (bisectorEulerSection x) (cartanPhase z) D, hcomm]
  simp only [mul_assoc]

/-- The chamber and Euler sections of BK (4.9), with a twist in `[0, 1)`. -/
theorem spin_cartan_exists : Nonempty BisectorCartan := by
  choose x y t u ht hpos hu hdecomp using spin_cartan_coordinates
  exact ⟨⟨x, y, t, u, ht, hpos, hu, fun g _ => hdecomp g⟩⟩

end Kontorovich.ApollonianLocalGlobal

