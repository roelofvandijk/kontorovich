module

public import Kontorovich.ApollonianLocalGlobal.Ramanujan
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

/-! Cancellation of the prime-power Ramanujan weight along a full fibre
of the reduction to the preceding prime power. -/

public section
namespace Kontorovich.ApollonianLocalGlobal
open CircleMethod
open scoped BigOperators

private theorem stdAddChar_prime_pow_shift {p : ℕ} (hp : p.Prime) (k : ℕ)
    [NeZero p] [NeZero (p^(k+1))] (t : ℤ) :
    ZMod.stdAddChar ((p : ZMod (p^(k+1)))^k * (t : ZMod (p^(k+1)))) =
      ZMod.stdAddChar (t : ZMod p) := by
  rw [← Int.cast_natCast p, ← Int.cast_pow, ← Int.cast_mul,
    ← stdExp_div_eq_stdAddChar, ← stdExp_div_eq_stdAddChar]
  congr 1
  push_cast
  rw [pow_succ]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp

/-- Sum a local Ramanujan weight over all translates of a fibre with unit
direction modulo `p`. The identity also holds for `k = 0`. -/
theorem localRamanujan_prime_pow_shift_sum {p : ℕ} (hp : p.Prime) (k n : ℕ)
    [NeZero (p^(k+1))] (b : ZMod (p^(k+1))) (u : ℤ) (hu : (u : ZMod p) ≠ 0) :
    (∑ m ∈ Finset.range p,
      localRamanujan (p^(k+1)) n
        (b + (p : ZMod (p^(k+1)))^k * (u : ZMod (p^(k+1))) * (m : ZMod (p^(k+1))))) = 0 := by
  let Q := p^(k+1)
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let χ := ZMod.stdAddChar (N := Q)
  let ψ := ZMod.stdAddChar (N := p)
  unfold localRamanujan
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a ha => ?_
  have hcop : a.Coprime p := (Finset.mem_filter.mp ha).2.coprime_dvd_right
    (dvd_pow_self p (Nat.succ_ne_zero k))
  have ha₀ : (a : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime a p).mpr hcop).ne_zero
  have hsum : (∑ m ∈ Finset.range p, ψ ((a : ZMod p) * (u : ZMod p) * (m : ZMod p))) = 0 := by
    classical
    have hex : (∑ m ∈ Finset.range p, ψ ((a : ZMod p) * (u : ZMod p) * (m : ZMod p))) =
        ∑ z : ZMod p, ψ ((a : ZMod p) * (u : ZMod p) * z) := by
      refine Finset.sum_bij (fun m _ => (m : ZMod p)) (fun _ _ => Finset.mem_univ _)
        ?_ ?_ (fun _ _ => rfl)
      · intro x hx y hy hxy
        have hval := congrArg ZMod.val hxy
        simpa only [ZMod.val_cast_of_lt (Finset.mem_range.mp hx),
          ZMod.val_cast_of_lt (Finset.mem_range.mp hy)] using hval
      · intro z _
        exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
    rw [hex]
    change (∑ z : ZMod p, ZMod.stdAddChar (((a : ZMod p) * (u : ZMod p)) * z)) = 0
    simpa only [mul_comm _ ((a : ZMod p) * (u : ZMod p)), ite_eq_right (mul_ne_zero ha₀ hu), Nat.cast_zero] using
      AddChar.sum_mulShift ((a : ZMod p) * (u : ZMod p)) (ZMod.isPrimitive_stdAddChar p)
  have hterm (m : ℕ) :
      χ ((a : ZMod Q) * (b + (p : ZMod Q)^k * (u : ZMod Q) * (m : ZMod Q) - n)) =
        χ ((a : ZMod Q) * (b-n)) * ψ ((a : ZMod p) * (u : ZMod p) * (m : ZMod p)) := by
    have h := stdAddChar_prime_pow_shift hp k ((a : ℤ)*u*(m : ℤ))
    push_cast at h
    change χ ((p : ZMod Q)^k * ((a : ZMod Q) * (u : ZMod Q) * (m : ZMod Q))) =
      ψ ((a : ZMod p) * (u : ZMod p) * (m : ZMod p)) at h
    rw [← h, ← χ.map_add_eq_mul]
    congr 1
    ring
  change (∑ m ∈ Finset.range p, (χ ((a : ZMod Q) *
    (b + (p : ZMod Q)^k * (u : ZMod Q) * (m : ZMod Q) - n))).re) = 0
  simp_rw [hterm, ← Complex.reCLM_apply]
  rw [← map_sum, ← Finset.mul_sum, hsum, mul_zero, map_zero]

end Kontorovich.ApollonianLocalGlobal
