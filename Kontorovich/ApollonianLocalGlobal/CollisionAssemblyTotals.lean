module

public import Kontorovich.ApollonianLocalGlobal.CollisionAssembly
import Mathlib.NumberTheory.ArithmeticFunction.Misc

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open TauCeti
open scoped BigOperators

private theorem collisionLeadingGcdSum_le (a H : ℕ) (ha : a ≠ 0) :
    (∑ z ∈ Finset.Icc 1 H, Real.sqrt (Nat.gcd z (a^2) : ℝ)) ≤
      (H : ℝ) * ((a^2).divisors.card : ℝ) := by
  classical
  let N := a^2
  let I := Finset.Icc 1 H
  let W (d z : ℕ) : ℝ := if d ∣ z then Real.sqrt (d : ℝ) else 0
  have hN : N ≠ 0 := pow_ne_zero _ ha
  have hp (z : ℕ) : Real.sqrt (Nat.gcd z N : ℝ) ≤ ∑ d ∈ N.divisors, W d z := by
    let d := Nat.gcd z N
    have hd : d ∈ N.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hN⟩
    calc
      _ = W d z := (ite_eq_left (Nat.gcd_dvd_left z N)).symm
      _ ≤ _ := Finset.single_le_sum (f := fun m => W m z)
        (fun m _ => by unfold W; split <;> positivity) hd
  have hdiv (d : ℕ) (hd : d ∈ N.divisors) : (∑ z ∈ I, W d z) ≤ (H : ℝ) := by
    let S := I.filter fun z => d ∣ z
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
    have hcard : S.card ≤ H/d := by
      have h := Finset.card_le_card_of_injOn (s := S) (t := Finset.Icc 1 (H/d))
        (fun z : ℕ => z/d) (by
          intro z hz
          have ⟨hi, hdz⟩ := Finset.mem_filter.mp hz
          obtain ⟨hz₁,hzH⟩ := Finset.mem_Icc.mp hi
          exact Finset.mem_Icc.mpr ⟨(Nat.one_le_div_iff hdpos).mpr (Nat.le_of_dvd hz₁ hdz),
            Nat.div_le_div_right hzH⟩) (by
          intro x hx y hy he
          have h := congrArg (fun z : ℕ => z*d) he
          rw [Nat.div_mul_cancel (Finset.mem_filter.mp hx).2,
            Nat.div_mul_cancel (Finset.mem_filter.mp hy).2] at h
          exact h)
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using h
    have hs : Real.sqrt (d : ℝ) ≤ d := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) by positivity) (sub_nonneg.mpr hd1)]
    unfold W
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change (S.card : ℝ) * Real.sqrt (d : ℝ) ≤ H
    calc
      _ ≤ (S.card : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ ((H/d : ℕ) : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ _ := by exact_mod_cast Nat.div_mul_le_self H d
  change (∑ z ∈ I, Real.sqrt (Nat.gcd z N : ℝ)) ≤ _
  calc
    _ ≤ ∑ z ∈ I, ∑ d ∈ N.divisors, W d z := Finset.sum_le_sum fun z _ => hp z
    _ = ∑ d ∈ N.divisors, ∑ z ∈ I, W d z := Finset.sum_comm
    _ ≤ ∑ _d ∈ N.divisors, (H : ℝ) := Finset.sum_le_sum hdiv
    _ = _ := by simp [N, mul_comm]

theorem collision_total_form_card_le (S : Finset (BinaryQuadraticForm ℤ))
    (a H K : ℕ) (L : ℝ) (ha : a ≠ 0) (hL : 0 ≤ L)
    (hscale : (H : ℤ)^2 ≤ (a : ℤ)^2 * (K : ℤ)^2)
    (hS : ∀ F ∈ S, ∃ B' : ℤ, F.b = 2*B' ∧ F.a*F.c-B'^2 = (a : ℤ)^2 ∧
      0 ≤ F.a ∧ F.a ≤ H ∧ 0 ≤ F.c ∧ F.c ≤ H)
    (hdiv : ∀ z ∈ Finset.Icc 1 H,
      (z.divisors.card : ℝ) * (2 : ℝ)^z.primeFactors.card ≤ L) :
    (S.card : ℝ) ≤ ((2*K+1 : ℕ) : ℝ)^4 * L * ((a^2).divisors.card : ℝ) * (H : ℝ) := by
  classical
  let I := Finset.Icc 1 H
  let key (F : BinaryQuadraticForm ℤ) := F.a.natAbs
  let K₀ := ((2*K+1 : ℕ) : ℝ)^4 * L
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hpos (F : BinaryQuadraticForm ℤ) (hF : F ∈ S) : 0 < F.a := by
    obtain ⟨B', _, he, hA, _, _, _⟩ := hS F hF
    by_contra! h
    have hz : F.a = 0 := le_antisymm h hA
    rw [hz, zero_mul] at he
    have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha
    nlinarith only [he, sq_nonneg B', sq_pos_of_ne_zero haZ]
  have hi (F : BinaryQuadraticForm ℤ) (hF : F ∈ S) : key F ∈ I := by
    obtain ⟨_, _, _, _, hAH, _, _⟩ := hS F hF
    have hcast : ((key F : ℕ) : ℤ) = F.a := Int.natAbs_of_nonneg (hpos F hF).le
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (1 : ℤ) ≤ key F by have hp := hpos F hF; rw [hcast]; omega),
      by exact_mod_cast (show (key F : ℤ) ≤ H by rwa [hcast])⟩
  have hfibre (z : ℕ) (hz : z ∈ I) :
      ((S.filter fun F => key F = z).card : ℝ) ≤ K₀ * Real.sqrt (Nat.gcd z (a^2) : ℝ) := by
    let W : Finset (ℤ × ℤ) := {(1,0)}
    let E := (S.product W).filter fun y => y.1.eval y.2.1 y.2.2 = (z : ℤ)
    have hE : (S.filter fun F => key F = z).card ≤ E.card := by
      apply Finset.card_le_card_of_injOn (fun F => (F, ((1 : ℤ), (0 : ℤ))))
      · intro F hF
        obtain ⟨hF', hq⟩ := Finset.mem_filter.mp hF
        have hcast : ((key F : ℕ) : ℤ) = F.a := Int.natAbs_of_nonneg (hpos F hF').le
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hF', Finset.mem_singleton_self _⟩, ?_⟩
        rw [BinaryQuadraticForm.eval_one_zero, ← hcast, hq]
      · exact fun _ _ _ _ h => congrArg Prod.fst h
    have hzpos : 0 < z := (Finset.mem_Icc.mp hz).1
    have hc := collision_pairs_of_value_le S W a z H K ha hzpos hscale hS
    change (E.card : ℝ) ≤ _ at hc
    calc
      _ ≤ (E.card : ℝ) := by exact_mod_cast hE
      _ ≤ _ := hc
      _ = ((2*K+1 : ℕ) : ℝ)^4 * ((z.divisors.card : ℝ) * (2 : ℝ)^z.primeFactors.card) *
          Real.sqrt (Nat.gcd z (a^2) : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdiv z hz) (by positivity))
        (Real.sqrt_nonneg _)
  have hc : S.card = ∑ z ∈ I, (S.filter fun F => key F = z).card :=
    Finset.card_eq_sum_card_fiberwise hi
  calc
    _ = ∑ z ∈ I, ((S.filter fun F => key F = z).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ z ∈ I, K₀ * Real.sqrt (Nat.gcd z (a^2) : ℝ) := Finset.sum_le_sum hfibre
    _ = K₀ * ∑ z ∈ I, Real.sqrt (Nat.gcd z (a^2) : ℝ) := by rw [Finset.mul_sum]
    _ ≤ K₀ * ((H : ℝ) * ((a^2).divisors.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (collisionLeadingGcdSum_le a H ha) hK₀
    _ = _ := by dsimp only [K₀]; ring

end Kontorovich.ApollonianLocalGlobal
