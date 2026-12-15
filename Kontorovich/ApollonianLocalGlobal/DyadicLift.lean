module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open Matrix

variable {R : Type*} [CommRing R]

local notation "M₂" => Matrix (Fin 2) (Fin 2) R

/-- The inductive invariant for the real factors in the dyadic proof of
Varjú's Lemma A.4. The invariant is maintained at precision 16. -/
def dyadicNearIdentity (A : M₂) : Prop :=
  ∃ U : M₂, A = 1 + (16 : R) • U

private theorem scalar_mul_matrix_mul (r s : R) (A B : M₂) :
    (r • A) * (s • B) = (r * s) • (A * B) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem dyadicNearIdentity_mul {A B : M₂}
    (hA : dyadicNearIdentity A) (hB : dyadicNearIdentity B) :
    dyadicNearIdentity (A * B) := by
  obtain ⟨U, rfl⟩ := hA
  obtain ⟨V, rfl⟩ := hB
  refine ⟨U + V + (16 : R) • (U * V), ?_⟩
  simp only [add_mul, mul_add, one_mul, mul_one, scalar_mul_matrix_mul, smul_add, smul_smul]
  abel

private theorem dyadicNearIdentity_add {A : M₂} (hA : dyadicNearIdentity A)
    {d t : R} (hd : d = 16 * t) (X : M₂) :
    dyadicNearIdentity (A + d • X) := by
  obtain ⟨U, rfl⟩ := hA
  exact ⟨U + t • X, by rw [smul_add, smul_smul, ← hd, add_assoc]⟩

private theorem dyadicNearIdentity_conj {A C D : M₂}
    (hA : dyadicNearIdentity A) (hCD : C * D = 1) :
    dyadicNearIdentity (C * A * D) := by
  obtain ⟨U, rfl⟩ := hA
  exact ⟨C * U * D, by rw [mul_add, mul_one, mul_smul_comm, add_mul, smul_mul_assoc, hCD]⟩

private theorem dyadic_pair_linearization {A B : M₂} (d : R)
    (hd16 : (16 : R) * d = 0) (hdd : d * d = 0)
    (hA : dyadicNearIdentity A) (hB : dyadicNearIdentity B) (X Y : M₂) :
    (A + d • X) * (B + d • Y) = A * B + d • (X + Y) := by
  have hleft : A * (d • Y) = d • Y := by
    obtain ⟨U, rfl⟩ := hA
    rw [add_mul, one_mul, scalar_mul_matrix_mul, hd16, zero_smul, add_zero]
  have hright : (d • X) * B = d • X := by
    obtain ⟨V, rfl⟩ := hB
    rw [mul_add, mul_one, scalar_mul_matrix_mul, mul_comm d 16, hd16, zero_smul, add_zero]
  rw [add_mul, mul_add, mul_add, hleft, hright, scalar_mul_matrix_mul, hdd, zero_smul,
    add_zero, smul_add]
  abel

private theorem dyadic_det_linearization {A : M₂} (d : R)
    (hd16 : (16 : R) * d = 0) (hdd : d * d = 0)
    (hA : dyadicNearIdentity A) (X : M₂) :
    (A + d • X).det = A.det + d * X.trace := by
  obtain ⟨U, rfl⟩ := hA
  have expansion :
      ((1 : M₂) + (16 : R) • U + d • X).det =
        ((1 : M₂) + (16 : R) • U).det + d * X.trace +
          ((16 : R) * d) *
            (U 0 0 * X 1 1 + X 0 0 * U 1 1 - U 0 1 * X 1 0 - X 0 1 * U 1 0) +
          (d * d) * X.det := by
    simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
    ring
  simpa only [hd16, hdd, zero_mul, add_zero] using expansion

/-- The three-factor word in the dyadic argument, with (C) and its inverse
provided separately. -/
def dyadicConjugateWord (C D A B E : M₂) : M₂ :=
  A * (C * B * D) * ((C * C) * E * (D * D))

private theorem dyadic_precision (n : ℕ) (hpow : (2 : R) ^ (n + 8) = 0) :
    let d := (2 : R) ^ (n + 4)
    d = 16 * (2 : R) ^ n ∧ 16 * d = 0 ∧ d * d = 0 := by
  let d : R := (2 : R) ^ (n + 4)
  have hd : d = (16 : R) * (2 : R) ^ n := by
    rw [show (16 : R) = 2 ^ 4 by norm_num, ← pow_add, Nat.add_comm]
  have hd16 : (16 : R) * d = 0 := by
    calc
      _ = (2 : R) ^ 4 * (2 : R) ^ (n + 4) := by congr 1; norm_num
      _ = (2 : R) ^ (n + 8) := by rw [← pow_add]; congr 1; omega
      _ = _ := hpow
  refine ⟨hd, hd16, ?_⟩
  calc
    d * d = ((16 : R) * (2 : R) ^ n) * d := congrArg (· * d) hd
    _ = (2 : R) ^ n * (16 * d) := by ring
    _ = 0 := by rw [hd16, mul_zero]

/-- The determinant-one condition forces the trace of the final binary
error to vanish at the full lifting precision. -/
theorem dyadic_trace_error (n : ℕ) (hpow : (2 : R) ^ (n + 8) = 0)
    (A target X : M₂) (hA : dyadicNearIdentity A)
    (hdetA : A.det = 1) (hdetTarget : target.det = 1)
    (herror : target = A + (2 : R) ^ (n + 7) • X) :
    (2 : R) ^ (n + 7) * X.trace = 0 := by
  let d : R := (2 : R) ^ (n + 4)
  let e : R := (2 : R) ^ (n + 7)
  have ⟨_, hd16, hdd⟩ := dyadic_precision n hpow
  have he : e = d * (2 : R) ^ 3 := by
    change (2 : R) ^ (n + 7) = (2 : R) ^ (n + 4) * (2 : R) ^ 3
    rw [← pow_add]
  have he16 : (16 : R) * e = 0 := by
    rw [he, ← mul_assoc, hd16, zero_mul]
  have hee : e * e = 0 := by
    calc
      e * e = (d * d) * ((2 : R) ^ 3 * (2 : R) ^ 3) := by rw [he]; ring
      _ = 0 := by rw [hdd, zero_mul]
  have hdet : target.det = 1 + e * X.trace := by
    rw [herror, dyadic_det_linearization e he16 hee hA, hdetA]
  rw [hdetTarget] at hdet
  calc
    _ = (1 + e * X.trace) - 1 := by change e * X.trace = _; ring
    _ = 0 := by rw [← hdet, sub_self]

/-- In characteristic dividing (2^{n+8}), adding corrections at the
precision (2^{n+4}) linearizes the three-factor word. Here (n=m-8).
The result includes cancellation of every mixed term and uses the
modulo-16 inductive invariant on the original factors. -/
private theorem dyadic_word_linearization (n : ℕ) (hpow : (2 : R) ^ (n + 8) = 0)
    (C D A B E X Y Z : M₂) (hCD : C * D = 1)
    (hA : dyadicNearIdentity A) (hB : dyadicNearIdentity B) (hE : dyadicNearIdentity E) :
    let d := (2 : R) ^ (n + 4)
    dyadicConjugateWord C D (A + d • X) (B + d • Y) (E + d • Z) =
      dyadicConjugateWord C D A B E + d • (X + C * Y * D + (C * C) * Z * (D * D)) := by
  let d : R := (2 : R) ^ (n + 4)
  have ⟨_, hd16, hdd⟩ := dyadic_precision n hpow
  have hCCDD : (C * C) * (D * D) = 1 := by
    calc
      _ = C * (C * D) * D := by simp only [mul_assoc]
      _ = _ := by rw [hCD, mul_one, hCD]
  have hB' := dyadicNearIdentity_conj hB hCD
  have hE' := dyadicNearIdentity_conj hE hCCDD
  have conjugate_add (U V H W : M₂) :
      U * (H + d • W) * V = U * H * V + d • (U * W * V) := by
    rw [mul_add, mul_smul_comm, add_mul, smul_mul_assoc]
  change dyadicConjugateWord C D (A + d • X) (B + d • Y) (E + d • Z) = _
  unfold dyadicConjugateWord
  rw [conjugate_add C D B Y, conjugate_add (C * C) (D * D) E Z,
    dyadic_pair_linearization d hd16 hdd hA hB',
    dyadic_pair_linearization d hd16 hdd (dyadicNearIdentity_mul hA hB') hE']

/-- The Hensel update given the linear trace-free corrections. The three
new factors retain the modulo-16 invariant and determinant one, and their
conjugate product hits the target at the full precision. -/
theorem dyadic_hensel_step (n : ℕ) (hpow : (2 : R) ^ (n + 8) = 0)
    (C D A B E X Y Z target : M₂) (hCD : C * D = 1)
    (hA : dyadicNearIdentity A) (hB : dyadicNearIdentity B) (hE : dyadicNearIdentity E)
    (hdetA : A.det = 1) (hdetB : B.det = 1) (hdetE : E.det = 1)
    (hX : (2 : R) ^ (n + 4) * X.trace = 0)
    (hY : (2 : R) ^ (n + 4) * Y.trace = 0)
    (hZ : (2 : R) ^ (n + 4) * Z.trace = 0)
    (hlinear : dyadicConjugateWord C D A B E +
      (2 : R) ^ (n + 4) • (X + C * Y * D + (C * C) * Z * (D * D)) = target) :
    let d := (2 : R) ^ (n + 4)
    let A' := A + d • X
    let B' := B + d • Y
    let E' := E + d • Z
    dyadicNearIdentity A' ∧ dyadicNearIdentity B' ∧ dyadicNearIdentity E' ∧
      A'.det = 1 ∧ B'.det = 1 ∧ E'.det = 1 ∧ dyadicConjugateWord C D A' B' E' = target := by
  let d : R := (2 : R) ^ (n + 4)
  have ⟨hd, hd16, hdd⟩ := dyadic_precision n hpow
  refine ⟨dyadicNearIdentity_add hA hd X, dyadicNearIdentity_add hB hd Y,
    dyadicNearIdentity_add hE hd Z, ?_, ?_, ?_, ?_⟩
  · rw [dyadic_det_linearization d hd16 hdd hA, hdetA, hX, add_zero]
  · rw [dyadic_det_linearization d hd16 hdd hB, hdetB, hY, add_zero]
  · rw [dyadic_det_linearization d hd16 hdd hE, hdetE, hZ, add_zero]
  · exact (dyadic_word_linearization n hpow C D A B E X Y Z hCD hA hB hE).trans hlinear

/-- The two Gaussian matrices used for conjugation in the dyadic lift. -/
def dyadicConjugator (ι : R) : M₂ := !![1 + 2 * ι, 4; 1, 1 - 2 * ι]

def dyadicInverseConjugator (ι : R) : M₂ := !![1 - 2 * ι, -4; -1, 1 + 2 * ι]

theorem dyadicConjugator_mul_inverse (ι : R) (hι : ι ^ 2 = -1) :
    dyadicConjugator ι * dyadicInverseConjugator ι = 1 := by
  rw [dyadicConjugator, dyadicInverseConjugator, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext r s
  fin_cases r <;> fin_cases s <;> simp <;> ring_nf <;> simp [hι] <;> ring

/-- The exact Gaussian spanning identity for the six error coordinates.
The three displayed corrections have trace zero and their entries are integer
linear combinations of the six coordinates. The remainder is a multiple
of 16 before scaling by (2^{m-4}). -/
theorem dyadic_gaussian_corrections (ι : R) (hι : ι ^ 2 = -1)
    (a b c α β γ : R) :
    let u := -α - β
    let X : M₂ := !![8 * a + 4 * u - 8 * γ + 2 * β, 8 * b + 12 * u + 15 * β;
      8 * c + 4 * u + 6 * γ + 4 * β, -(8 * a + 4 * u - 8 * γ + 2 * β)]
    let Y : M₂ := !![0, 4 * u; 2 * γ, 0]
    let Z : M₂ := !![0, β; 0, 0]
    let C := dyadicConjugator ι
    let D := dyadicInverseConjugator ι
    X.trace = 0 ∧ Y.trace = 0 ∧ Z.trace = 0 ∧
      X + C * Y * D + (C * C) * Z * (D * D) =
        (8 : R) • (!![a + ι * α, b + ι * β; c + ι * γ, -(a + ι * α)] : M₂) +
        (16 : R) • (!![-ι * γ, ι * u - 2 * γ; -ι * γ, ι * γ] : M₂) := by
  have hi3 : ι ^ 3 = -ι := by rw [pow_succ, hι]; ring
  have hi4 : ι ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hι]
    norm_num
  refine ⟨by simp [Matrix.trace_fin_two_of], by simp [Matrix.trace_fin_two_of],
    by simp [Matrix.trace_fin_two_of], ?_⟩
  dsimp only [dyadicConjugator, dyadicInverseConjugator]
  simp only [Matrix.mul_fin_two]
  ext r s
  fin_cases r <;> fin_cases s <;> simp <;> ring_nf <;> simp [hι, hi3, hi4] <;> ring

end Kontorovich.ApollonianLocalGlobal
