module

public import Kontorovich.ApollonianLocalGlobal.PairedCRT
public import Kontorovich.ApollonianLocalGlobal.UnitConductor
public import Kontorovich.ApollonianLocalGlobal.DyadicPaired
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! BK Lemma 5.7 for odd moduli. The fourth-power loss contributes one
factor of 16 for each prime dividing the outer modulus. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

theorem gcd_twisted_shift {c d : ℕ} (s t a : ℤ)
    (h : s * (d : ℤ) + t * (c : ℤ) = 1) :
    Nat.gcd c (s * a).natAbs = Nat.gcd c a.natAbs := by
  have hc : IsCoprime s (c : ℤ) := ⟨d, t, by simpa [mul_comm] using h⟩
  have hh : s.natAbs.Coprime c := by
    simpa only [Nat.Coprime, Int.gcd_def, Int.natAbs_natCast] using
      Int.isCoprime_iff_gcd_eq_one.mp hc
  rw [Int.natAbs_mul, hh.gcd_mul_left_cancel_right]

theorem PhaseData.amplitude_crt {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (s t : ℤ) (f : PhaseData (m * n)) :
    f.amplitude = (f.crtFactor (crtLeftDvd m n) s).amplitude *
      (f.crtFactor (crtRightDvd m n) t).amplitude := by
  have hg : Int.gcd ((m * n : ℕ) : ℤ) f.det =
      Int.gcd (m : ℤ) f.det * Int.gcd (n : ℤ) f.det := by
    simpa only [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm] using h.gcd_mul f.det.natAbs
  rw [amplitude, amplitude, amplitude, crtFactor_det, crtFactor_det, hg,
    Nat.cast_mul, Real.sqrt_mul (by positivity), div_mul_div_comm, Nat.cast_mul]

/-- Fourth-power loss from the distinct outer prime factors, with
the larger dyadic constant counted once. -/
def pairedCRTLoss (c : ℕ) : ℝ :=
  (if 2 ∣ c then 4096 else 1) * (16 : ℝ)^c.primeFactors.card

theorem pairedCRTLoss_nonneg (c : ℕ) : 0 ≤ pairedCRTLoss c := by
  unfold pairedCRTLoss
  split <;> positivity

theorem pairedCRTLoss_mul {c₁ c₂ : ℕ} (hc : c₁.Coprime c₂) :
    pairedCRTLoss (c₁ * c₂) = pairedCRTLoss c₁ * pairedCRTLoss c₂ := by
  have hn : ¬ (2 ∣ c₁ ∧ 2 ∣ c₂) := by
    rintro ⟨h₁, h₂⟩
    exact (by decide : ¬ 2 ∣ 1) (hc.gcd_eq_one ▸ Nat.dvd_gcd h₁ h₂)
  simp only [pairedCRTLoss, hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors,
    pow_add, Nat.prime_two.dvd_mul]
  by_cases h₁ : 2 ∣ c₁ <;> by_cases h₂ : 2 ∣ c₂ <;>
    simp_all [mul_assoc, mul_comm, mul_left_comm]
  grind only

def CompositePairedBound (c : ℕ) : Prop :=
  ∀ [NeZero c] {q : ℕ} [NeZero q] (h : q ∣ c)
    (f g : PhaseData q) (_ : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (_ : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1) (u : (ZMod q)ˣ) (a : ℤ),
    ‖pairedAt h f g u a‖ ^ 4 ≤ (f.amplitude * g.amplitude)^4 *
      (pairedCRTLoss c * (c : ℝ)^3 * (Nat.gcd c a.natAbs : ℝ))

private theorem compositePairedBound_one : CompositePairedBound 1 := by
  intro _ q _ h f g _ _ u a
  have he : q = 1 := Nat.dvd_one.mp h
  subst q
  simpa [pairedCRTLoss, PhaseData.amplitude] using pairedAt_unit_conductor_fourth_le h f g u a

private theorem compositePairedBound_prime_power (p j : ℕ) (hp : p.Prime) (hj : 0 < j) :
    CompositePairedBound (p ^ j) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  intro _ q _ h f g hf hg u a
  by_cases hp₂ : p = 2
  · subst p
    have hh := h
    obtain ⟨d, hd⟩ := hh
    have hc : pairedCRTLoss (2^(j+1)) = 65536 := by
      simp [pairedCRTLoss, Nat.primeFactors_prime_pow (Nat.succ_ne_zero j) Nat.prime_two,
        dvd_pow_self 2 (Nat.succ_ne_zero j)]
      norm_num
    rw [hc]
    exact (pairedAt_dyadic_power h d (by simpa [mul_comm] using hd.symm) f g u a hf hg).trans_eq
      (by ring)
  · let _ : Fact p.Prime := ⟨hp⟩
    have hn : ¬ p ∣ 2 := by
      intro hd
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with hh | hh
      · exact hp.ne_one hh
      · exact hp₂ hh
    have hodd : ¬ 2 ∣ p^(j+1) :=
      Nat.prime_two.coprime_iff_not_dvd.mp ((hp.coprime_iff_not_dvd.mpr hn).pow_left _).symm
    have hc : pairedCRTLoss (p^(j+1)) = 16 := by
      simp [pairedCRTLoss, hodd, Nat.primeFactors_prime_pow (Nat.succ_ne_zero j) hp]
    rw [hc]
    obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp h
    cases k with
    | zero =>
        change ‖pairedAt (q := 1) h f g u a‖^4 ≤ _
        have ha (F : PhaseData 1) : F.amplitude = 1 := by simp [PhaseData.amplitude]
        ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); rw [ha f, ha g, mul_one, one_pow, one_mul])
        have hbound := pairedAt_unit_conductor_fourth_le h f g u a
        exact hbound.trans (by nlinarith only
          [show 0 ≤ (((p^(j+1) : ℕ) : ℝ)^3 * (Nat.gcd (p^(j+1)) a.natAbs : ℝ)) by positivity])
    | succ k =>
        have hh := h
        obtain ⟨d, hd⟩ := hh
        have htwo : IsUnit (2 : ZMod (p^(k+1))) :=
          (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos k)).2 hn
        exact pairedAt_odd_prime_power hp₂ h d (by simpa [mul_comm] using hd.symm) f g hf hg htwo u a

private theorem compositePairedBound_mul (c₁ c₂ : ℕ) (h₁ : 1 < c₁) (h₂ : 1 < c₂)
    (hc : c₁.Coprime c₂) (B₁ : CompositePairedBound c₁) (B₂ : CompositePairedBound c₂) :
    CompositePairedBound (c₁ * c₂) := by
  intro _ q _ h f g hf hg u a
  obtain ⟨q₁, q₂, hq₁, hq₂, rfl⟩ :
      ∃ q₁ q₂, q₁ ∣ c₁ ∧ q₂ ∣ c₂ ∧ q = q₁ * q₂ :=
    ⟨q.gcd c₁, q.gcd c₂, Nat.gcd_dvd_right _ _, Nat.gcd_dvd_right _ _,
      ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).2 h).symm⟩
  let _ : NeZero q₁ := ⟨left_ne_zero_of_mul (NeZero.ne (q₁ * q₂))⟩
  let _ : NeZero q₂ := ⟨right_ne_zero_of_mul (NeZero.ne (q₁ * q₂))⟩
  let _ : NeZero c₁ := ⟨by omega⟩
  let _ : NeZero c₂ := ⟨by omega⟩
  have hq : q₁.Coprime q₂ := hc.of_dvd hq₁ hq₂
  let s₁ := Nat.gcdB q₁ q₂
  let s₂ := Nat.gcdA q₁ q₂
  let t₁ := Nat.gcdB c₁ c₂
  let t₂ := Nat.gcdA c₁ c₂
  have hs : s₁ * (q₂ : ℤ) + s₂ * (q₁ : ℤ) = 1 := by
    have hz := Nat.gcd_eq_gcd_ab q₁ q₂
    rw [hq.gcd_eq_one, Nat.cast_one] at hz
    dsimp only [s₁, s₂]
    linear_combination -hz
  have ht : t₁ * (c₂ : ℤ) + t₂ * (c₁ : ℤ) = 1 := by
    have hz := Nat.gcd_eq_gcd_ab c₁ c₂
    rw [hc.gcd_eq_one, Nat.cast_one] at hz
    dsimp only [t₁, t₂]
    linear_combination -hz
  let f₁ := f.crtFactor (crtLeftDvd q₁ q₂) s₁
  let f₂ := f.crtFactor (crtRightDvd q₁ q₂) s₂
  let g₁ := g.crtFactor (crtLeftDvd q₁ q₂) s₁
  let g₂ := g.crtFactor (crtRightDvd q₁ q₂) s₂
  let u₁ := crtTwist s₁ s₂ hs * ZMod.unitsMap (crtLeftDvd q₁ q₂) u
  let u₂ := crtTwist (m := q₂) (n := q₁) s₂ s₁ (by simpa [add_comm] using hs) *
    ZMod.unitsMap (crtRightDvd q₁ q₂) u
  have H₁ := B₁ hq₁ f₁ g₁ hf hg u₁ (t₁ * a)
  have H₂ := B₂ hq₂ f₂ g₂ hf hg u₂ (t₂ * a)
  rw [gcd_twisted_shift t₁ t₂ a ht] at H₁
  rw [gcd_twisted_shift (c := c₂) (d := c₁) t₂ t₁ a (by simpa [add_comm] using ht)] at H₂
  have hcrt := pairedAt_crt hc hq₁ hq₂ s₁ s₂ t₁ t₂ hs ht f g u a
  change pairedAt h f g u a =
    pairedAt hq₁ f₁ g₁ u₁ (t₁ * a) * pairedAt hq₂ f₂ g₂ u₂ (t₂ * a) at hcrt
  have hgcd : Nat.gcd (c₁ * c₂) a.natAbs = Nat.gcd c₁ a.natAbs * Nat.gcd c₂ a.natAbs := by
    simpa only [Nat.gcd_comm] using hc.gcd_mul a.natAbs
  have hnonneg₁ := pairedCRTLoss_nonneg c₁
  rw [hcrt, norm_mul, mul_pow]
  calc
    _ ≤ _ := mul_le_mul H₁ H₂ (by positivity) (by positivity)
    _ = _ := by
      rw [pairedCRTLoss_mul hc, f.amplitude_crt hq s₁ s₂, g.amplitude_crt hq s₁ s₂, hgcd]
      push_cast
      (dsimp only [f₁, f₂, g₁, g₂]; dsimp only [Kontorovich.ApollonianLocalGlobal.PhaseData.crtFactor]; ring)

theorem pairedAt_composite {q c : ℕ} [NeZero q] [NeZero c]
    (h : q ∣ c) (f g : PhaseData q)
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (hg : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1) (u : (ZMod q)ˣ) (a : ℤ) :
    ‖pairedAt h f g u a‖ ^ 4 ≤ (f.amplitude * g.amplitude)^4 *
      (pairedCRTLoss c * (c : ℝ)^3 * (Nat.gcd c a.natAbs : ℝ)) := by
  have zero : CompositePairedBound 0 := by
    intro h0
    exact (h0.out rfl).elim
  have all : ∀ c, CompositePairedBound c :=
    Nat.recOnPosPrimePosCoprime compositePairedBound_prime_power zero compositePairedBound_one
      compositePairedBound_mul
  exact all c h f g hf hg u a

/-- BK Lemma 5.7 in fourth powers for an odd outer denominator. The inner
denominator may be any divisor, including one. -/
private theorem pairedAt_odd_composite {q c : ℕ} [NeZero q] [NeZero c]
    (hc : ¬ 2 ∣ c) (h : q ∣ c) (f g : PhaseData q)
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (hg : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1) (u : (ZMod q)ˣ) (a : ℤ) :
    ‖pairedAt h f g u a‖ ^ 4 ≤ (f.amplitude * g.amplitude)^4 *
      ((16 : ℝ)^c.primeFactors.card * (c : ℝ)^3 * (Nat.gcd c a.natAbs : ℝ)) := by
  simpa only [pairedCRTLoss, ite_eq_right hc, one_mul] using pairedAt_composite h f g hf hg u a

end Kontorovich.ApollonianLocalGlobal
