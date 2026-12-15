module

public import Kontorovich.ApollonianLocalGlobal.OddSlope
public import Kontorovich.ApollonianLocalGlobal.DyadicSlope

@[expose] public section

namespace Kontorovich.ApollonianLocalGlobal

/-- The four coefficients of the shifted quadratic-form value. -/
def shiftedValueRow {R : Type*} [CommRing R] (u y : R) : Fin 4 → R :=
  ![u ^ 2 + u * y + y ^ 2 - 1, u ^ 2 + u * y, -(u * y), y ^ 2 + u * y]

private theorem coneForm_shiftedValueRow {R : Type*} [CommRing R] (u y : R) :
    coneForm (shiftedValueRow u y) = 1 := by
  simp [coneForm, shiftedValueRow]
  ring

/-- The slope minor for a pair of labels. -/
def pairedSlopeMinor (w v : Quad) (i j : Fin 4) : ℤ :=
  w j * (total v - 2 * v i) - w i * (total v - 2 * v j)

/-- The cone polar of a nonzero isotropic vector cannot be proportional to
a vector of level one, so at least one slope minor is nonzero. -/
private theorem exists_pair_slope_minor {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0)
    (v w : Fin 4 → K) (hv : coneForm v = 0) (hv₀ : v ≠ 0) (hw : coneForm w = 1) :
    ∃ i j : Fin 4, i ≠ j ∧
      w j * ((v 0 + v 1 + v 2 + v 3) - 2 * v i) -
        w i * ((v 0 + v 1 + v 2 + v 3) - 2 * v j) ≠ 0 := by
  classical
  by_contra! h
  let t := v 0 + v 1 + v 2 + v 3
  let a (i : Fin 4) := t - 2 * v i
  have ha : a ≠ 0 := by
    intro he
    obtain ⟨i, _, hi⟩ := exists_descartes_slope h₂ v hv hv₀ 0
    have hz : a i = 0 := congrFun he i
    exact hi (by change 2 * a i = 0; rw [hz, mul_zero])
  have haC : coneForm a = 0 := by
    calc
      coneForm a = 4 * coneForm v := by simp [coneForm, a, t]; ring
      _ = 0 := by rw [hv, mul_zero]
  have hw₀ : w ≠ 0 := by
    intro he
    rw [he] at hw
    simp [coneForm] at hw
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! hh
    exact hw₀ (funext hh)
  let c := a j / w j
  have hae (i : Fin 4) : a i = c * w i := by
    by_cases hi : i = j
    · subst i
      exact (div_mul_cancel₀ _ hj).symm
    · have hmin : w j * a i = w i * a j := sub_eq_zero.mp (h i j hi)
      calc
        a i = (w i * a j) / w j := (eq_div_iff hj).mpr ((mul_comm _ _).trans hmin)
        _ = c * w i := by rw [mul_div_assoc, mul_comm]
  have hc : c ^ 2 = 0 := by
    calc
      c ^ 2 = c ^ 2 * coneForm w := by rw [hw, mul_one]
      _ = coneForm (fun i ↦ c * w i) := by simp only [coneForm]; ring
      _ = coneForm a := congrArg coneForm (funext hae).symm
      _ = 0 := haC
  have hc₀ : c = 0 := mul_self_eq_zero.mp (by simpa only [pow_two] using hc)
  apply ha
  funext i
  rw [hae, hc₀, zero_mul]
  rfl

/-- At an odd prime the shifted-value row has a nonzero slope minor against
every Bézout-primitive integral Descartes vector. -/
private theorem exists_odd_prime_pairedSlopeMinor {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (v : Quad) (hv : descartes v = 0) (hprim : ∃ b : Quad, b ⬝ᵥ v = 1)
    (x y : ℤ) :
    ∃ i j : Fin 4, i ≠ j ∧
      (pairedSlopeMinor (shiftedValueRow (2 * x) y) v i j : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with hp₁ | hp₂'
    · exact hp.ne_one hp₁
    · exact hp₂ hp₂'
  have hc : coneForm (reduceQuad p v) = 0 := by
    rw [reduce_level, hv, Int.cast_zero]
  have hn : reduceQuad p v ≠ 0 := by
    intro h
    obtain ⟨b, hb⟩ := hprim
    have hdot := reduce_dot p b v
    rw [h, dotProduct_zero, hb, Int.cast_one] at hdot
    exact zero_ne_one hdot
  have hrow : reduceQuad p (shiftedValueRow (2 * x) y) =
      shiftedValueRow (2 * (x : ZMod p)) (y : ZMod p) := by
    funext i
    fin_cases i <;> simp [reduceQuad, shiftedValueRow]
  have hw : coneForm (reduceQuad p (shiftedValueRow (2 * x) y)) = 1 := by
    rw [hrow, coneForm_shiftedValueRow]
  simpa [pairedSlopeMinor, total, reduceQuad] using
    exists_pair_slope_minor h₂ (reduceQuad p v) _ hc hn hw

theorem orbit_exists_odd_prime_pairedSlopeMinor {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (s : Seed) (word : List (Fin 4)) (x y : ℤ) :
    ∃ i j : Fin 4, i ≠ j ∧
      (pairedSlopeMinor (shiftedValueRow (2 * x) y) (orbit s.bend word) i j : ZMod p) ≠ 0 := by
  exact exists_odd_prime_pairedSlopeMinor hp hp₂ _ ((orbit_cone ..).trans s.cone)
    (orbit_bezout s word) x y

/-- A dyadic slope minor can be chosen with valuation exactly one. -/
theorem orbit_exists_dyadic_pairedSlopeMinor
    (s : Seed) (word : List (Fin 4)) (x y : ℤ) :
    ∃ i j : Fin 4, i ≠ j ∧ ∃ b : ℤ, Odd b ∧
      pairedSlopeMinor (shiftedValueRow (2 * x) y) (orbit s.bend word) i j = 2 * b := by
  let v := orbit s.bend word
  let W : Quad := shiftedValueRow (2 * x) y
  let H (i : Fin 4) := total v / 2 - v i
  have hrow : reduceQuad 2 W = shiftedValueRow (0 : ZMod 2) (y : ZMod 2) := by
    funext i
    fin_cases i <;> simp [W, reduceQuad, shiftedValueRow, show (2 : ZMod 2) = 0 by decide]
  have hparity : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, reduceQuad 2 W = Pi.single j 1 := by
    rcases hparity (y : ZMod 2) with hy | hy
    · refine ⟨0, ?_⟩
      rw [hrow, hy]
      funext i
      fin_cases i <;> decide
    · refine ⟨3, ?_⟩
      rw [hrow, hy]
      funext i
      fin_cases i <;> decide
  obtain ⟨i, hij, b, hb, hbi⟩ := orbit_odd_dyadic_slope s word j
  have ht := descartes_total_even_mod v ((orbit_cone ..).trans s.cone)
  have hH (k : Fin 4) : total v - 2 * v k = 2 * H k := by
    dsimp only [H]
    omega
  have hbi' : H i = b := by
    change 2 * (total v - 2 * v i) = 4 * b at hbi
    rw [hH] at hbi
    omega
  have hWj : (W j : ZMod 2) = 1 := by
    simpa [reduceQuad] using congrFun hj j
  have hWi : (W i : ZMod 2) = 0 := by
    simpa [reduceQuad, Pi.single_apply, hij, Ne.symm hij] using congrFun hj i
  refine ⟨i, j, hij, W j * H i - W i * H j, ?_, ?_⟩
  · rw [← ZMod.intCast_eq_one_iff_odd]
    push_cast
    rw [hWj, hWi, hbi', ZMod.intCast_eq_one_iff_odd.mpr hb]
    simp
  · change pairedSlopeMinor W v i j = _
    rw [pairedSlopeMinor, hH, hH]
    ring

end Kontorovich.ApollonianLocalGlobal
