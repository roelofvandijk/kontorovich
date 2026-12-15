module

public import Kontorovich.ApollonianLocalGlobal.Conductor
public import Kontorovich.ApollonianLocalGlobal.Ramanujan

/-! BK Lemma 5.7 at inner denominator one. The two complete sums are
identically one, so only the outer additive character contributes. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

private theorem phaseSum_modOne (f : PhaseData 1) (r : (ZMod 1)ˣ) : f.sum r = 1 := by
  have h (z : ZMod 1 × ZMod 1) :
      quadPhase (f.A : ZMod 1) f.B f.C r f.n f.m z = 0 := Subsingleton.elim _ _
  simp [PhaseData.sum, complete, h]

private theorem pairedAt_unit_conductor_eq_ramanujanSum {c : ℕ} [NeZero c] (h : 1 ∣ c)
    (f g : PhaseData 1) (u : (ZMod 1)ˣ) (a : ℤ) :
    pairedAt h f g u a = ZMod.ramanujanSum c (a : ZMod c) := by
  rw [ZMod.ramanujanSum_eq_sum_units]
  simp [pairedAt, phaseSum_modOne]

private theorem norm_pairedAt_unit_conductor_le_gcd {c : ℕ} [NeZero c] (h : 1 ∣ c)
    (f g : PhaseData 1) (u : (ZMod 1)ˣ) (a : ℤ) :
    ‖pairedAt h f g u a‖ ≤ (Nat.gcd c a.natAbs : ℝ) := by
  rw [pairedAt_unit_conductor_eq_ramanujanSum, ← ZMod.ofReal_ramanujanSum_re,
    Complex.norm_real, Real.norm_eq_abs]
  have hg := abs_localRamanujan_intCast_le_gcd c 0 a
  rw [localRamanujan_eq_ramanujanSum_re, Nat.cast_zero, sub_zero, Int.ofNat_zero,
    sub_zero, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Nat.gcd_comm] at hg
  exact hg

/-- The fourth-power form of the outer-modulus bound in BK Lemma 5.7. -/
theorem pairedAt_unit_conductor_fourth_le {c : ℕ} [NeZero c] (h : 1 ∣ c)
    (f g : PhaseData 1) (u : (ZMod 1)ˣ) (a : ℤ) :
    ‖pairedAt h f g u a‖ ^ 4 ≤ (c : ℝ) ^ 3 * (Nat.gcd c a.natAbs : ℝ) := by
  have hg := norm_pairedAt_unit_conductor_le_gcd h f g u a
  have hc : ‖pairedAt h f g u a‖ ≤ (c : ℝ) := by
    rw [pairedAt_unit_conductor_eq_ramanujanSum]
    exact ZMod.norm_ramanujanSum_le c _
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc 3) hg (norm_nonneg _) (by positivity)

end Kontorovich.ApollonianLocalGlobal
