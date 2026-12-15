module

public import Kontorovich.ApollonianLocalGlobal.DualCancellation
public import Kontorovich.ApollonianLocalGlobal.DualLift
public import Kontorovich.ApollonianLocalGlobal.DyadicDual
public import Kontorovich.ApollonianLocalGlobal.FrameCorrelation
public import Kontorovich.ApollonianLocalGlobal.OddComposite
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! CRT for the equal-determinant correlation at zero shift. The local
Bézout twist squares in the dual difference and preserves its gcd. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

private theorem crtFactor_dual_difference {q d : ℕ} (h : d ∣ q) (s D : ℤ)
    (f g : PhaseData q) (hD : g.dual - f.dual = (D : ZMod q)) :
    (g.crtFactor h s).dual - (f.crtFactor h s).dual = ((s * (s * D) : ℤ) : ZMod d) := by
  rw [PhaseData.crtFactor_dual, PhaseData.crtFactor_dual, ← mul_sub, ← map_sub, hD,
    map_intCast, Int.cast_mul, Int.cast_mul, pow_two, mul_assoc]

private theorem pairedAt_refl_zero {q : ℕ} [NeZero q]
    (f g : PhaseData q) (u : (ZMod q)ˣ) :
    pairedAt (dvd_refl q) f g u 0 = paired f g u 0 := by
  have hc : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply mul_left_cancel₀ hc
  simpa only [Nat.cast_one, one_mul, Int.cast_zero] using
    pairedAt_scaled (dvd_refl q) 1 (one_mul q) f g u 0

def DualBound (q : ℕ) (loss : ℝ) : Prop :=
  ∀ [NeZero q] (f g : PhaseData q)
    (_ : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (_ : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1)
    (u : (ZMod q)ˣ) (D : ℤ) (_ : f.det = g.det)
    (_ : g.dual - f.dual = (D : ZMod q)),
    ‖pairedAt (dvd_refl q) f g u 0‖^4 ≤ (f.amplitude * g.amplitude)^4 *
      (loss * (q : ℝ)^3 * (Nat.gcd q D.natAbs : ℝ))

private theorem dualBound_one : DualBound 1 (pairedCRTLoss 1) := by
  intro _ f g _ _ u D _ _
  simpa [pairedCRTLoss, PhaseData.amplitude] using
    pairedAt_unit_conductor_fourth_le (dvd_refl 1) f g u 0

private theorem dualBound_odd_prime_power (p j : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) :
    DualBound (p^(j+1)) (pairedCRTLoss (p^(j+1))) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : ¬ p ∣ 2 := by
    intro hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with hh | hh
    · exact hp.ne_one hh
    · exact hp₂ hh
  have hodd : ¬ 2 ∣ p^(j+1) :=
    Nat.prime_two.coprime_iff_not_dvd.mp ((hp.coprime_iff_not_dvd.mpr hn).pow_left _).symm
  have hc : pairedCRTLoss (p^(j+1)) = 16 := by
    simp [pairedCRTLoss, hodd, Nat.primeFactors_prime_pow (Nat.succ_ne_zero j) hp]
  intro _ f g hf hg u D heq hD
  have htwo : IsUnit (2 : ZMod (p^(j+1))) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos j)).2 hn
  rw [hc, pairedAt_refl_zero]
  simpa only [Int.cast_zero] using paired_dual_fourth hp₂ f g hf hg htwo u 0 D heq hD

private theorem dualBound_mul (m n : ℕ) (hm : 1 < m) (hn : 1 < n) (h : m.Coprime n)
    (Bm : DualBound m (pairedCRTLoss m)) (Bn : DualBound n (pairedCRTLoss n)) :
    DualBound (m*n) (pairedCRTLoss (m*n)) := by
  intro _ f g hf hg u D heq hD
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero n := ⟨by omega⟩
  let s := Nat.gcdB m n
  let t := Nat.gcdA m n
  have hs : s * (n : ℤ) + t * (m : ℤ) = 1 := by
    have hz := Nat.gcd_eq_gcd_ab m n
    rw [h.gcd_eq_one, Nat.cast_one] at hz
    dsimp only [s, t]
    linear_combination -hz
  have ht : t * (m : ℤ) + s * (n : ℤ) = 1 := by simpa only [add_comm] using hs
  let fm := f.crtFactor (crtLeftDvd m n) s
  let gm := g.crtFactor (crtLeftDvd m n) s
  let fn := f.crtFactor (crtRightDvd m n) t
  let gn := g.crtFactor (crtRightDvd m n) t
  let um := crtTwist s t hs * ZMod.unitsMap (crtLeftDvd m n) u
  let un := crtTwist t s ht * ZMod.unitsMap (crtRightDvd m n) u
  have Hm := Bm fm gm hf hg um (s * (s * D)) heq
    (crtFactor_dual_difference (crtLeftDvd m n) s D f g hD)
  have Hn := Bn fn gn hf hg un (t * (t * D)) heq
    (crtFactor_dual_difference (crtRightDvd m n) t D f g hD)
  rw [gcd_twisted_shift s t (s * D) hs, gcd_twisted_shift s t D hs] at Hm
  rw [gcd_twisted_shift t s (t * D) ht, gcd_twisted_shift t s D ht] at Hn
  have hcrt := pairedAt_crt h (dvd_refl m) (dvd_refl n) s t s t hs hs f g u 0
  simp only [mul_zero] at hcrt
  change pairedAt (dvd_refl (m*n)) f g u 0 =
    pairedAt (dvd_refl m) fm gm um 0 * pairedAt (dvd_refl n) fn gn un 0 at hcrt
  have hgcd : Nat.gcd (m*n) D.natAbs = Nat.gcd m D.natAbs * Nat.gcd n D.natAbs := by
    simpa only [Nat.gcd_comm] using h.gcd_mul D.natAbs
  have hnonneg := pairedCRTLoss_nonneg m
  rw [hcrt, norm_mul, mul_pow]
  calc
    _ ≤ _ := mul_le_mul Hm Hn (by positivity) (by positivity)
    _ = _ := by
      rw [pairedCRTLoss_mul h, f.amplitude_crt h s t, g.amplitude_crt h s t, hgcd]
      push_cast
      dsimp only [fm, gm, fn, gn]
      ring

/-- CRT propagates the equal-determinant bound at zero shift from dyadic
prime powers to every modulus. The loss is 16 per distinct odd prime and
65536 once at the dyadic factor. -/
private theorem pairedAt_dual_composite_of_dyadic
    (dyadic : ∀ j : ℕ, ∀ [NeZero (2^(j+1) : ℕ)], ∀ (f g : PhaseData (2^(j+1))),
      Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1 →
      Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1 →
      ∀ (u : (ZMod (2^(j+1)))ˣ) (D : ℤ), f.det = g.det →
      g.dual - f.dual = (D : ZMod (2^(j+1))) →
      ‖pairedAt (dvd_refl (2^(j+1))) f g u 0‖^4 ≤ (f.amplitude * g.amplitude)^4 *
        (65536 * ((2^(j+1) : ℕ) : ℝ)^3 * (Nat.gcd (2^(j+1)) D.natAbs : ℝ)))
    {q : ℕ} [NeZero q] (f g : PhaseData q)
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (hg : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1)
    (u : (ZMod q)ˣ) (D : ℤ) (heq : f.det = g.det)
    (hD : g.dual - f.dual = (D : ZMod q)) :
    ‖pairedAt (dvd_refl q) f g u 0‖^4 ≤ (f.amplitude * g.amplitude)^4 *
      (pairedCRTLoss q * (q : ℝ)^3 * (Nat.gcd q D.natAbs : ℝ)) := by
  have zero : DualBound 0 (pairedCRTLoss 0) := by
    intro h0
    exact (h0.out rfl).elim
  have primePow (p j : ℕ) (hp : p.Prime) (hj : 0 < j) :
      DualBound (p^j) (pairedCRTLoss (p^j)) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    by_cases hp₂ : p = 2
    · subst p
      have hc : pairedCRTLoss (2^(j+1)) = 65536 := by
        simp [pairedCRTLoss, Nat.primeFactors_prime_pow (Nat.succ_ne_zero j) Nat.prime_two,
          dvd_pow_self 2 (Nat.succ_ne_zero j)]
        norm_num
      rw [hc]
      exact dyadic j
    · exact dualBound_odd_prime_power p j hp hp₂
  have all : ∀ q, DualBound q (pairedCRTLoss q) :=
    Nat.recOnPosPrimePosCoprime primePow zero dualBound_one dualBound_mul
  exact all q f g hf hg u D heq hD

/-- The equal-determinant correlation at zero shift, including modulus one. -/
theorem pairedAt_dual_composite {q : ℕ} [NeZero q] (f g : PhaseData q)
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (hg : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1)
    (u : (ZMod q)ˣ) (D : ℤ) (heq : f.det = g.det)
    (hD : g.dual - f.dual = (D : ZMod q)) :
    ‖pairedAt (dvd_refl q) f g u 0‖^4 ≤ (f.amplitude * g.amplitude)^4 *
      (pairedCRTLoss q * (q : ℝ)^3 * (Nat.gcd q D.natAbs : ℝ)) := by
  apply pairedAt_dual_composite_of_dyadic _ f g hf hg u D heq hD
  intro j _ F G hF hG U Δ Hdet HD
  exact pairedAt_dyadic_dual_fourth F G U Δ hF hG Hdet HD

private theorem pairedAt_dual_composite_normalized :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (f g : PhaseData q)
      (u : (ZMod q)ˣ) (a D : ℤ),
      Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1 →
      Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1 →
      f.det = a^2 → g.det = a^2 →
      g.dual - f.dual = (D : ZMod q) → D ≠ 0 →
      (q : ℝ)^8 * ‖pairedAt (dvd_refl q) f g u 0‖^4 ≤
        (C * (q : ℝ)^(1 / 2 : ℝ)) * (q : ℝ)^3 * (D.natAbs : ℝ) *
          (Int.gcd (q : ℤ) (a^2) : ℝ)^4 := by
  obtain ⟨A, hA, hbound⟩ := prime_factor_loss 16 (1/2) (by norm_num) (by norm_num)
  refine ⟨4096*A, by positivity, ?_⟩
  intro q _ f g u a D hf hg hfdet hgdet hD hDne
  have hL : pairedCRTLoss q ≤ 4096 * A * (q : ℝ)^(1/2 : ℝ) := by
    unfold pairedCRTLoss
    rw [mul_assoc]
    exact mul_le_mul (by split <;> norm_num) (hbound q (NeZero.ne _))
      (by positivity) (by norm_num)
  have he (z : PhaseData q) : z.amplitude^4 =
      (Int.gcd (q : ℤ) z.det : ℝ)^2 / (q : ℝ)^4 := by
    rw [PhaseData.amplitude, div_pow, show (4 : ℕ) = 2*2 by decide,
      pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)]
  have hs := pairedAt_dual_composite f g hf hg u D (hfdet.trans hgdet.symm) hD
  rw [mul_pow, he, he, hfdet, hgdet] at hs
  have hq : (q : ℝ) ≠ 0 := NeZero.natCast_ne q ℝ
  have hG : (Nat.gcd q D.natAbs : ℝ) ≤ (D.natAbs : ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hDne) (Nat.gcd_dvd_right _ _))
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (q : ℝ)^8)).trans ?_
  calc
    _ = pairedCRTLoss q * (q : ℝ)^3 * (Nat.gcd q D.natAbs : ℝ) *
        (Int.gcd (q : ℤ) (a^2) : ℝ)^4 := by
      field_simp
    _ ≤ _ := by gcongr

/-- BK Lemma 5.9 for equal square determinants and a nonzero integral
lift of the dual difference. The outer modulus may be any multiple of q. -/
theorem norm_pairedAt_dual_composite_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q c : ℕ} [NeZero q] [NeZero c] (h : q ∣ c)
      (f g : PhaseData q) (u : (ZMod q)ˣ) (a D : ℤ),
      Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1 →
      Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1 →
      f.det = a^2 → g.det = a^2 →
      g.dual - f.dual = (D : ZMod q) → D ≠ 0 →
      ‖pairedAt h f g u 0‖ ≤ C * ((c : ℝ) / q)^5 *
        (Int.gcd (q : ℤ) (a^2) : ℝ) / (c : ℝ)^(9 / 8 : ℝ) * (D.natAbs : ℝ)^(1 / 2 : ℝ) := by
  obtain ⟨C, hC, HC⟩ := pairedAt_dual_composite_normalized
  refine ⟨C^(1 / 4 : ℝ), Real.rpow_pos_of_pos hC _, ?_⟩
  intro q c _ _ h f g u a D hf hg hfdet hgdet hD hDne
  exact norm_pairedAt_dual_le h f g u a D hDne C hC.le (HC f g u a D hf hg hfdet hgdet hD hDne)

end Kontorovich.ApollonianLocalGlobal
