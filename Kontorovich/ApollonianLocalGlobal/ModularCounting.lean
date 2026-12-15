module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section
namespace Kontorovich.ApollonianLocalGlobal
open Matrix

/-! ## BK §5, large moduli

For rows rᵢ with rᵢ · v ≡ r₀ · v mod q take D with rows rᵢ − r₀.
Use the original coordinates and a Bézout vector b for v. In dimension four,
if each entry of D is at most H in absolute value then |det D| ≤ 24 H⁴.
Once q exceeds that bound every maximal minor vanishes. The remaining step
is to extract one rational normal for the whole family and clear denominators.
This avoids any height assumption on an auxiliary modular change of basis.

Small moduli require counts of individual vectors. A projective direction
loses its scalar, which changes a prescribed nonzero coordinate. Budget for
roughly p³ primitive cone points and p² points on a coordinate fibre at good
primes, then prove the prime-power and bad-prime estimates separately. -/

private theorem modulus_dvd_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℤ) (v b z : ι → ℤ) (q : ℤ)
    (primitive : b ⬝ᵥ v = 1) (congruent : D *ᵥ v = q • z) :
    q ∣ D.det := by
  have h := congrArg (fun x => b ⬝ᵥ (D.adjugate *ᵥ x)) congruent
  change b ⬝ᵥ (D.adjugate *ᵥ (D *ᵥ v)) = b ⬝ᵥ (D.adjugate *ᵥ (q • z)) at h
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, dotProduct_smul,
    primitive, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_one, smul_eq_mul] at h
  exact ⟨_, h⟩

theorem small_minor_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℤ) (v b z : ι → ℤ) (q : ℤ)
    (primitive : b ⬝ᵥ v = 1) (congruent : D *ᵥ v = q • z)
    (small : D.det.natAbs < q.natAbs) : D.det = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (modulus_dvd_det D v b z q primitive congruent) small

/-- BK §5, small moduli. Take Ω to be the finite orbit of the full vector,
not its projectivization, and S the fibre above a prescribed coordinate.
The per-coset error is paid once per vector in S. At good primes the expected
balance is Y^δ/p + p² Y^Θ, so the small-prime range must be recomputed.
Uniformity in the coset and the multiplier of the coordinate is essential. -/
theorem fibre_count_le {Ω : Type*} [Fintype Ω] (S : Finset Ω)
    (mass : Ω → ℝ) (totalMass error : ℝ)
    (h : ∀ v ∈ S, mass v ≤ totalMass / Fintype.card Ω + error) :
    ∑ v ∈ S, mass v ≤
      S.card * (totalMass / Fintype.card Ω) + S.card * error := by
  calc
    _ ≤ ∑ _v ∈ S, (totalMass / Fintype.card Ω + error) := Finset.sum_le_sum h
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_add]

end Kontorovich.ApollonianLocalGlobal
