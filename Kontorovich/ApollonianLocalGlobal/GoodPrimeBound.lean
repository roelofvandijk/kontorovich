module

public import Kontorovich.ApollonianLocalGlobal.Density
public import Kontorovich.ApollonianLocalGlobal.PrimeConeCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! BK §6. The prime Ramanujan coefficient is a normalized slice discrepancy. -/
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Classical

/-- Rewrite the prime Ramanujan coefficient as a slice count minus the average. -/
private theorem orbitTerm_prime_eq_slice_discrepancy (s : Seed) (σ : Equiv.Perm (Fin 4))
    (n : ℕ) {p : ℕ} [Fact p.Prime] :
    orbitTerm s σ n p =
      ((p : ℝ) * ((localOrbit s σ p).filter (fun v => v 3 = (n : ZMod p))).card -
        (localOrbit s σ p).card) / (localOrbit s σ p).card := by
  have hp : p.Prime := Fact.out
  have hram (b : ZMod p) :
      localRamanujan p n b = (if b = (n : ZMod p) then (p : ℝ) else 0) - 1 := by
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective b
    have he := ZMod.intRamanujanSum_prime_pow_ite_dvd hp (k := 1) (by decide) (x - (n : ℤ))
    simp only [pow_one, Nat.sub_self, pow_zero, one_dvd, ite_true, Nat.totient_prime hp] at he
    have hx : (p : ℤ) ∣ x - (n : ℤ) ↔ (x : ZMod p) = (n : ZMod p) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_natCast, sub_eq_zero]
    simp only [localRamanujan_eq_intRamanujanSum, he, hx]
    by_cases h : (x : ZMod p) = (n : ZMod p) <;> simp [h, Nat.cast_sub hp.one_le]
  rw [orbitTerm, dite_eq_right hp.ne_zero]
  simp_rw [hram]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [mul_comm ((Finset.filter (fun v => v 3 = (n : ZMod p)) (localOrbit s σ p)).card : ℝ)]

/-- A zero slice of size `p²-1` and uniform nonzero slices of size
`p(p-1)+pB` yield both good-prime estimates with constant 2. -/
private theorem orbitTerm_prime_bound_of_slice_counts (s : Seed) (σ : Equiv.Perm (Fin 4))
    (n : ℕ) {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (B : ℕ) (hB : B ≤ 2)
    (hzero : (((localOrbit s σ p).filter (fun v => v 3 = 0)).card : ℝ) = (p : ℝ)^2 - 1)
    (hnonzero : ∀ t : ZMod p, t ≠ 0 →
      (((localOrbit s σ p).filter (fun v => v 3 = t)).card : ℝ) =
        (p : ℝ) * ((p : ℝ) - 1) + (p : ℝ) * B) :
    (¬ p ∣ n → |orbitTerm s σ n p| ≤ 2 / (p : ℝ)^2) ∧
      (p ∣ n → |orbitTerm s σ n p| ≤ 2 / (p : ℝ)) := by
  let O := localOrbit s σ p
  let P : ℝ := p
  let A : ℝ := P * (P - 1) + P * B
  let Z : ℝ := P^2 - 1
  let D : ℝ := O.card
  have hpR : 5 ≤ P := by
    change (5 : ℝ) ≤ (p : ℝ)
    exact_mod_cast hp
  have hp0 : 0 < P := by linarith
  have hp₁ : 0 < P - 1 := by linarith
  have hP1 : 0 ≤ P - 1 := hp₁.le
  have hz : ((O.filter (fun v => v 3 = 0)).card : ℝ) = Z := hzero
  have ha (t : ZMod p) (ht : t ≠ 0) :
      ((O.filter (fun v => v 3 = t)).card : ℝ) = A := hnonzero t ht
  have htotal : D = (P - 1) * A + Z := by
    let f (t : ZMod p) : ℝ := (O.filter (fun v => v 3 = t)).card
    have hc := Finset.card_eq_sum_card_fiberwise (s := O) (f := fun v => v 3)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    have hsum : D = ∑ t : ZMod p, f t := by
      dsimp only [D, f]
      exact_mod_cast hc
    rw [hsum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
    have hsum' : (∑ t ∈ Finset.univ.erase (0 : ZMod p), f t) = (P - 1) * A := by
      calc
        _ = ∑ _t ∈ Finset.univ.erase (0 : ZMod p), A := Finset.sum_congr rfl fun t ht =>
          ha t (Finset.mem_erase.mp ht).1
        _ = _ := by
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, ZMod.card]
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hsum', show f 0 = Z from hz]
  have hA : P * (P - 1) ≤ A := le_add_of_nonneg_right (by positivity)
  have hZ : P * (P - 1) ≤ Z := by dsimp [Z]; nlinarith
  have hsmall : P^2 * (P - 1) ≤ D := by
    rw [htotal]
    nlinarith [mul_le_mul_of_nonneg_left hA hP1]
  have hmin : 0 < P^2 * (P - 1) := mul_pos (sq_pos_of_pos hp0) hp₁
  have hD0 : 0 < D := hmin.trans_le hsmall
  have hBR : (B : ℝ) ≤ 2 := by exact_mod_cast hB
  have hgap : |A - Z| ≤ P + 1 := by
    apply abs_le.mpr
    dsimp [A, Z]
    constructor <;> nlinarith [mul_nonneg hp0.le (Nat.cast_nonneg (α := ℝ) B),
      mul_nonneg hp0.le (sub_nonneg.mpr hBR)]
  have hre : |A - Z| / D ≤ 2 / P^2 := by
    calc
      _ ≤ (P + 1) / D := div_le_div_of_nonneg_right hgap hD0.le
      _ ≤ (2 * (P - 1)) / D := div_le_div_of_nonneg_right (by linarith) hD0.le
      _ ≤ (2 * (P - 1)) / (P^2 * (P - 1)) :=
        div_le_div_of_nonneg_left (by positivity) hmin hsmall
      _ = _ := by field_simp [hp0.ne', hp₁.ne']
  have hdvd := ZMod.natCast_eq_zero_iff n p
  rw [orbitTerm_prime_eq_slice_discrepancy]
  change (¬p ∣ n → |(P * ((O.filter (fun v => v 3 = (n : ZMod p))).card : ℝ) - D) / D| ≤
      2 / P^2) ∧ (p ∣ n → |(P * ((O.filter (fun v => v 3 = (n : ZMod p))).card : ℝ) - D) / D| ≤ 2 / P)
  constructor
  · intro hn
    rw [ha (n : ZMod p) (fun hz' => hn (hdvd.mp hz')),
      show P * A - D = A - Z by rw [htotal]; ring, abs_div, abs_of_pos hD0]
    exact hre
  · intro hn
    rw [hdvd.mpr hn, hz, show P * Z - D = (P - 1) * (Z - A) by rw [htotal]; ring,
      abs_div, abs_mul, abs_of_pos hD0, abs_of_pos hp₁, abs_sub_comm Z A, mul_div_assoc]
    calc
      _ ≤ (P - 1) * (2 / P^2) := mul_le_mul_of_nonneg_left hre hP1
      _ ≤ P * (2 / P^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp [hp0.ne']

/-- The orbit-image hypothesis at a good prime gives both coefficient bounds. -/
theorem orbitTerm_good_prime_bound (s : Seed) (σ : Equiv.Perm (Fin 4))
    (n : ℕ) {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (himage : localOrbit s σ p = primitiveCone (ZMod p)) :
    (¬ p ∣ n → |orbitTerm s σ n p| ≤ 2 / (p : ℝ)^2) ∧
      (p ∣ n → |orbitTerm s σ n p| ≤ 2 / (p : ℝ)) := by
  let T := {b : ZMod p // b^2 = -1}
  have hB : Fintype.card T ≤ 2 := by
    by_cases h : Nonempty T
    · let a := Classical.choice h
      have hcase (b : T) : b.val = a.val ∨ b.val = -a.val := by
        have hg : (b.val - a.val) * (b.val + a.val) = 0 := by
          rw [mul_comm, ← sq_sub_sq, b.property, a.property, sub_self]
        rcases mul_eq_zero.mp hg with hg | hg
        · exact Or.inl (sub_eq_zero.mp hg)
        · exact Or.inr (eq_neg_of_add_eq_zero_left hg)
      let f (b : T) : Bool := decide (b.val = a.val)
      have hi : Function.Injective f := by
        intro b c hbc
        apply Subtype.ext
        by_cases hb : b.val = a.val
        · have hc : c.val = a.val := by simpa [f, hb] using hbc.symm
          exact hb.trans hc.symm
        · have hc : c.val ≠ a.val := by simpa [f, hb] using hbc.symm
          exact ((hcase b).resolve_left hb).trans ((hcase c).resolve_left hc).symm
      exact (Fintype.card_le_of_injective f hi).trans_eq Fintype.card_bool
    · let _ : IsEmpty T := not_nonempty_iff.mp h
      simp
  have hp₂ : p ≠ 2 := by omega
  apply orbitTerm_prime_bound_of_slice_counts s σ n hp (Fintype.card T) hB
  · have hs : 1 ≤ p ^ 2 := Nat.one_le_of_lt (pow_pos (Fact.out : p.Prime).pos _)
    rw [himage, card_primitiveCone_coord_three_zero hp₂, Nat.cast_sub hs, Nat.cast_pow, Nat.cast_one]
  · intro t ht
    rw [himage, card_primitiveCone_coord_three_ne_zero hp₂ ht]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
    rfl

end Kontorovich.ApollonianLocalGlobal
