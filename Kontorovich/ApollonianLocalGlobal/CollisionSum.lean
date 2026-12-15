module

public import Kontorovich.ApollonianLocalGlobal.CollisionLattice
import Mathlib.NumberTheory.Divisors

/-! BK Proposition 5.14. Sum the gcd weight by counting each divisibility
lattice from Lemma 5.13. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped BigOperators

/-- The collision weight with determinant `a²`. -/
def collisionGcdWeight (A B C a m n : ℤ) : ℝ :=
  Real.sqrt (Int.gcd (A*m^2 + 2*B*m*n + C*n^2) (a^2) : ℝ)

private theorem collision_gcd_box_sum (A B C a : ℤ) (M : ℕ) (ha : a ≠ 0)
    (hprim : Int.gcd (Int.gcd A B : ℤ) C = 1) (hdet : A*C-B^2 = a^2) :
    (∑ z ∈ (Finset.range M).product (Finset.range M),
      collisionGcdWeight A B C a z.1 z.2) ≤
      ((a.natAbs^2).divisors.card : ℝ) * ((M : ℝ)^2 + (2*M+1) * a.natAbs) := by
  classical
  let N := a.natAbs^2
  let S := (Finset.range M).product (Finset.range M)
  let Q (z : ℕ × ℕ) : ℤ := A*(z.1 : ℤ)^2 + 2*B*z.1*z.2 + C*(z.2 : ℤ)^2
  let W (d : ℕ) (z : ℕ × ℕ) : ℝ := if (d : ℤ) ∣ Q z then Real.sqrt (d : ℝ) else 0
  have hN : N ≠ 0 := pow_ne_zero 2 (by simpa using ha)
  have hNa : (N : ℤ) = a^2 := by
    change ((a.natAbs^2 : ℕ) : ℤ) = a^2
    rw [← Int.natAbs_pow]
    exact Int.natAbs_of_nonneg (sq_nonneg a)
  have hpoint (z : ℕ × ℕ) : collisionGcdWeight A B C a z.1 z.2 ≤ ∑ d ∈ N.divisors, W d z := by
    let g := Int.gcd (Q z) (a^2)
    have hg : g ∈ N.divisors := by
      refine Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp ?_, hN⟩
      rw [hNa]
      exact Int.gcd_dvd_right _ _
    have hd : (g : ℤ) ∣ Q z := Int.gcd_dvd_left _ _
    calc
      _ = W g z := (ite_eq_left hd).symm
      _ ≤ _ := Finset.single_le_sum (f := fun d => W d z)
        (fun d _ => by unfold W; split <;> positivity) hg
  have hdiv (d : ℕ) (hd : d ∈ N.divisors) :
      (∑ z ∈ S, W d z) ≤ (M : ℝ)^2 + (2*M+1) * a.natAbs := by
    have hdN := Nat.dvd_of_mem_divisors hd
    have hd₀ := ne_zero_of_dvd_ne_zero hN hdN
    have hda : (d : ℤ) ∣ A*C-B^2 := by
      rw [hdet, ← hNa]
      exact Int.natCast_dvd_natCast.mpr hdN
    have hct := collision_quadratic_box_count A B C M d hd₀ hprim hda
    have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hd₀)
    have hsle : Real.sqrt (d : ℝ) ≤ (a.natAbs : ℝ) := by
      have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdN
      refine (Real.sqrt_le_sqrt (show (d : ℝ) ≤ (N : ℝ) by exact_mod_cast hh)).trans_eq ?_
      rw [show N = a.natAbs^2 from rfl, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
    unfold W
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ ((M : ℝ)^2 / Real.sqrt (d : ℝ) + 2*M+1) * Real.sqrt (d : ℝ) :=
        mul_le_mul_of_nonneg_right hct hs.le
      _ = (M : ℝ)^2 + (2*M+1)*Real.sqrt (d : ℝ) := by
        rw [add_mul, add_mul, div_mul_cancel₀ _ hs.ne']
        ring
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hsle
        (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg M)) zero_le_one))
  calc
    _ ≤ ∑ z ∈ S, ∑ d ∈ N.divisors, W d z := Finset.sum_le_sum fun z _ => hpoint z
    _ = ∑ d ∈ N.divisors, ∑ z ∈ S, W d z := Finset.sum_comm
    _ ≤ _ := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := N.divisors) hdiv)

private def signedCoordinate (neg : Bool) (x : ℕ) : ℤ :=
  if neg then -(x : ℤ) else x

/-- The signed box `|m|, |n| < M` is bounded by the four sign choices.
The axes need no special treatment for the upper bound. -/
theorem collision_gcd_signed_box_sum (A B C a : ℤ) (M : ℕ) (ha : a ≠ 0)
    (hprim : Int.gcd (Int.gcd A B : ℤ) C = 1) (hdet : A*C-B^2 = a^2) :
    (∑ z ∈ (Finset.Ioo (-(M : ℤ)) M).product (Finset.Ioo (-(M : ℤ)) M),
      collisionGcdWeight A B C a z.1 z.2) ≤
      4 * (((a.natAbs^2).divisors.card : ℝ) * ((M : ℝ)^2 + (2*M+1) * a.natAbs)) := by
  classical
  let X := Finset.Ioo (-(M : ℤ)) M
  let S := X.product X
  let N := (Finset.range M).product (Finset.range M)
  let D : Finset ((Bool × Bool) × (ℕ × ℕ)) := Finset.univ ×ˢ N
  let R : ℝ := ((a.natAbs^2).divisors.card : ℝ) * ((M : ℝ)^2 + (2*M+1) * a.natAbs)
  let W (b : (Bool × Bool) × (ℕ × ℕ)) : ℝ :=
    collisionGcdWeight A B C a (signedCoordinate b.1.1 b.2.1) (signedCoordinate b.1.2 b.2.2)
  have hback (x : ℤ) : signedCoordinate (decide (x < 0)) x.natAbs = x := by
    rcases Int.natAbs_eq x with h | h <;> by_cases hx : x < 0 <;>
      simp only [signedCoordinate, hx, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte] <;> omega
  let g (z : ℤ × ℤ) : (Bool × Bool) × (ℕ × ℕ) :=
    ((decide (z.1 < 0), decide (z.2 < 0)), (z.1.natAbs, z.2.natAbs))
  have hg : Function.Injective g := by
    have hl : Function.LeftInverse
        (fun z => (signedCoordinate z.1.1 z.2.1, signedCoordinate z.1.2 z.2.2)) g := by
      intro z
      exact Prod.ext (hback z.1) (hback z.2)
    exact hl.injective
  let e : (ℤ × ℤ) ↪ ((Bool × Bool) × (ℕ × ℕ)) := ⟨g, hg⟩
  have hn (z : ℤ) (hz : z ∈ X) : z.natAbs ∈ Finset.range M := by
    have h := Finset.mem_Ioo.mp hz
    rcases Int.natAbs_eq z with h' | h' <;> apply Finset.mem_range.mpr <;> omega
  have hsub : S.map e ⊆ D := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hn _ h1, hn _ h2⟩⟩
  have hquad (b : Bool × Bool) (x : ℕ × ℕ) :
      W (b,x) = collisionGcdWeight A (if b.1 = b.2 then B else -B) C a x.1 x.2 := by
    have hQ : A*(signedCoordinate b.1 x.1)^2 +
          2*B*(signedCoordinate b.1 x.1)*(signedCoordinate b.2 x.2) +
          C*(signedCoordinate b.2 x.2)^2 =
        A*(x.1 : ℤ)^2 + 2*(if b.1 = b.2 then B else -B)*x.1*x.2 + C*(x.2 : ℤ)^2 := by
      rcases b with ⟨b₁,b₂⟩
      cases b₁ <;> cases b₂ <;> simp [signedCoordinate]
    simp only [W, collisionGcdWeight, hQ]
  have hpart (b : Bool × Bool) : (∑ x ∈ N, W (b,x)) ≤ R := by
    simp_rw [hquad]
    by_cases h : b.1 = b.2
    · simpa only [ite_eq_left h] using collision_gcd_box_sum A B C a M ha hprim hdet
    · have hprim' : Int.gcd (Int.gcd A (-B) : ℤ) C = 1 := by simpa using hprim
      have hdet' : A*C-(-B)^2 = a^2 := by simpa only [neg_sq] using hdet
      simpa only [ite_eq_right h] using collision_gcd_box_sum A (-B) C a M ha hprim' hdet'
  calc
    _ = ∑ z ∈ S.map e, W z := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun z _ => ?_
      change _ = collisionGcdWeight A B C a
        (signedCoordinate (decide (z.1 < 0)) z.1.natAbs)
        (signedCoordinate (decide (z.2 < 0)) z.2.natAbs)
      rw [hback, hback]
    _ ≤ ∑ z ∈ D, W z := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun z _ _ => Real.sqrt_nonneg _)
    _ = ∑ b : Bool × Bool, ∑ x ∈ N, W (b,x) := Finset.sum_product _ _ _
    _ ≤ ∑ _b : Bool × Bool, R := Finset.sum_le_sum fun b _ => hpart b
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
        Fintype.card_bool]
      change ((4 : ℕ) : ℝ) * R = 4 * R
      rw [Nat.cast_ofNat]

/-- The `4a²` occurring in Proposition 5.14 costs at most two in the
square-root weight. -/
private theorem collision_gcd_four_le (z a : ℤ) (ha : a ≠ 0) :
    Real.sqrt (Int.gcd z (4*a^2) : ℝ) ≤ 2 * Real.sqrt (Int.gcd z (a^2) : ℝ) := by
  let x := z.natAbs
  let N := a.natAbs^2
  have hN : 0 < N := pow_pos (Int.natAbs_pos.mpr ha) 2
  have hd : Nat.gcd x (4*N) ∣ 4 * Nat.gcd x N := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x _) 4)
      (Nat.gcd_dvd_right x _)
  have hg : (Nat.gcd x (4*N) : ℝ) ≤ 4 * (Nat.gcd x N : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 4)
      (Nat.gcd_pos_of_pos_right x hN)) hd
  simp only [Int.gcd_def, Int.natAbs_mul, Int.natAbs_pow,
    show (4 : ℤ).natAbs = 4 from rfl]
  refine (Real.sqrt_le_sqrt hg).trans_eq ?_
  rw [Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num)]
  rw [show (4 : ℝ) = 2^2 by ring, Real.sqrt_sq zero_le_two]

private theorem collision_gcd_signed_box_sum_four (A B C a : ℤ) (M : ℕ) (ha : a ≠ 0)
    (hprim : Int.gcd (Int.gcd A B : ℤ) C = 1) (hdet : A*C-B^2 = a^2) :
    (∑ z ∈ (Finset.Ioo (-(M : ℤ)) M).product (Finset.Ioo (-(M : ℤ)) M),
      Real.sqrt (Int.gcd (A*z.1^2 + 2*B*z.1*z.2 + C*z.2^2) (4*a^2) : ℝ)) ≤
      8 * (((a.natAbs^2).divisors.card : ℝ) * ((M : ℝ)^2 + (2*M+1) * a.natAbs)) := by
  let X := Finset.Ioo (-(M : ℤ)) M
  let R : ℝ := ((a.natAbs^2).divisors.card : ℝ) * ((M : ℝ)^2 + (2*M+1) * a.natAbs)
  calc
    _ ≤ ∑ z ∈ X.product X, 2 * collisionGcdWeight A B C a z.1 z.2 :=
      Finset.sum_le_sum fun z _ => collision_gcd_four_le _ a ha
    _ = 2 * ∑ z ∈ X.product X, collisionGcdWeight A B C a z.1 z.2 := by rw [Finset.mul_sum]
    _ ≤ 2 * (4 * R) := mul_le_mul_of_nonneg_left
      (collision_gcd_signed_box_sum A B C a M ha hprim hdet) zero_le_two
    _ = _ := by change 2 * (4 * R) = 8 * R; ring

end Kontorovich.ApollonianLocalGlobal
