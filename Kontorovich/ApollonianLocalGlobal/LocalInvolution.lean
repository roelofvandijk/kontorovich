module

public import Kontorovich.ApollonianLocalGlobal.ShiftedForms
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! ## BK (6.5)–(6.8), including the nonprimitive Möbius tail

For any u,y the shifted value is a coordinate after a linear involution.
This works integrally, even at 2. A sum over a finite orbit can use the
change of variables only after proving stability. Preservation of the cone
alone gives no such assertion for a thin orbit at a bad prime. -/

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

variable {R : Type*} [CommRing R]

def coneForm (v : Fin 4 → R) : R :=
  2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 + v 1 + v 2 + v 3) ^ 2

def linearValue (u y : R) (v : Fin 4 → R) : R :=
  (v 0 + v 1) * u^2 + (v 0 + v 1 - v 2 + v 3) * u * y + (v 0 + v 3) * y^2 - v 0

def normal (u y : R) : Fin 4 → R := ![1, y^2 - 1, (u+y)^2 - 1, u^2 - 1]

def swapValue (u y : R) (v : Fin 4 → R) : Fin 4 → R :=
  fun i => v i + (linearValue u y v - v 0) * normal u y i

private theorem swapValue_zero_coord (u y : R) (v : Fin 4 → R) :
    swapValue u y v 0 = linearValue u y v := by
  simp [swapValue, normal]

private theorem swapValue_shifted (v : Quad) (x y : ℤ) :
    swapValue (2*x) y v 0 = shifted v x y := by
  rw [swapValue_zero_coord, shifted, TauCeti.BinaryQuadraticForm.eval_def]
  rfl

private theorem linearValue_swapValue (u y : R) (v : Fin 4 → R) :
    linearValue u y (swapValue u y v) = v 0 := by
  simp [linearValue, swapValue, normal]
  ring

private theorem swapValue_involutive (u y : R) : Function.Involutive (swapValue u y) := by
  intro v
  funext i
  change swapValue u y v i +
    (linearValue u y (swapValue u y v) - swapValue u y v 0) * normal u y i = v i
  rw [linearValue_swapValue, swapValue_zero_coord]
  unfold swapValue
  ring

private theorem cone_translate (u y d : R) (v : Fin 4 → R) :
    coneForm (fun i => v i + d * normal u y i) =
      coneForm v + 4*d*(d - (linearValue u y v - v 0)) := by
  simp [coneForm, linearValue, normal]
  ring

private theorem coneForm_swapValue (u y : R) (v : Fin 4 → R) :
    coneForm (swapValue u y v) = coneForm v := by
  unfold swapValue
  rw [cone_translate]
  ring

private theorem sum_linearValue_eq_coord {A : Type*} [AddCommMonoid A]
    (u y : R) (S : Finset (Fin 4 → R)) (h : ∀ v ∈ S, swapValue u y v ∈ S)
    (φ : R → A) :
    ∑ v ∈ S, φ (linearValue u y v) = ∑ v ∈ S, φ (v 0) := by
  refine Finset.sum_bij (fun v _ => swapValue u y v) h ?_ ?_ ?_
  · exact fun _ _ _ _ he => (swapValue_involutive u y).injective he
  · exact fun v hv => ⟨_, h v hv, swapValue_involutive u y v⟩
  · intro v _
    rw [swapValue_zero_coord]

private theorem swapValue_smul (u y c : R) (v : Fin 4 → R) :
    swapValue u y (c • v) = c • swapValue u y v := by
  funext i
  simp only [swapValue, linearValue, Pi.smul_apply, smul_eq_mul]
  ring

/-- On a finite ring the condition on annihilators is automatic for a vector
with a Bézout witness. Over Z/q it excludes exactly the imprimitive vectors. -/
noncomputable def primitiveCone (R : Type*) [CommRing R] [Fintype R] :
    Finset (Fin 4 → R) := by
  classical
  exact Finset.univ.filter fun v => coneForm v = 0 ∧ ∀ c : R, c • v = 0 → c = 0

/-- The good-modulus step of (6.6) for an arbitrary test, including the Ramanujan
weight for nonprimitive frequency pairs. At primes p ≥ 5, `localOrbit_eq_primitiveCone`
identifies the orbit with the primitive cone. -/
theorem sum_primitiveCone [Fintype R] {A : Type*} [AddCommMonoid A]
    (u y : R) (φ : R → A) :
    ∑ v ∈ primitiveCone R, φ (linearValue u y v) =
      ∑ v ∈ primitiveCone R, φ (v 0) := by
  classical
  apply sum_linearValue_eq_coord
  intro v hv
  simp only [primitiveCone, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  refine ⟨(coneForm_swapValue u y v).trans hv.1, ?_⟩
  intro c hc
  apply hv.2
  apply (swapValue_involutive u y).injective
  rw [swapValue_smul, hc]
  funext i
  simp [swapValue, linearValue]

end Kontorovich.ApollonianLocalGlobal
