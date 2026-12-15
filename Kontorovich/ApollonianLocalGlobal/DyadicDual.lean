module

public import Kontorovich.ApollonianLocalGlobal.DyadicPaired
public import Kontorovich.ApollonianLocalGlobal.DualCancellation

/-! BK Lemma 5.9 at positive powers of two. -/
noncomputable section
public section

namespace Kontorovich.ApollonianLocalGlobal

private theorem dyadic_dual_gcd {q : ℕ} [NeZero q] (r : ZMod q) (b D : ℤ)
    (h : r * (b : ZMod q) = (D : ZMod q)) :
    Nat.gcd (4*q) b.natAbs ≤ 4 * Nat.gcd q D.natAbs := by
  let d := Nat.gcd q b.natAbs
  have hdq : d ∣ q := Nat.gcd_dvd_left _ _
  have hb : (b : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b d).2
    (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
  have he := congrArg (ZMod.castHom hdq (ZMod d)) h
  rw [map_mul, map_intCast, map_intCast, hb, mul_zero] at he
  have hdD : d ∣ Nat.gcd q D.natAbs := Nat.dvd_gcd hdq
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd D d).1 he.symm))
  have hg : Nat.gcd (4*q) b.natAbs ∣ Nat.gcd (4*q) (4*b.natAbs) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ 4))
  rw [Nat.gcd_mul_left] at hg
  exact Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.gcd_pos_of_pos_left _ (NeZero.pos q)))
    (hg.trans (Nat.mul_dvd_mul_left 4 hdD))

theorem pairedAt_dyadic_dual_fourth {j : ℕ}
    (f g : PhaseData (2^(j+1))) (u : (ZMod (2^(j+1)))ˣ) (D : ℤ)
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (hg : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1)
    (heq : f.det = g.det)
    (hD : g.dual - f.dual = (D : ZMod (2^(j+1)))) :
    ‖pairedAt (dvd_refl (2^(j+1))) f g u 0‖^4 ≤ (f.amplitude * g.amplitude)^4 *
      (65536 * ((2^(j+1) : ℕ) : ℝ)^3 * (Nat.gcd (2^(j+1)) D.natAbs : ℝ)) := by
  let q := 2^(j+1)
  have hq : 0 < q := by dsimp [q]; positivity
  change ‖pairedAt (dvd_refl q) f g u 0‖^4 ≤ _
  by_cases hn : pairedAt (dvd_refl q) f g u 0 = 0
  · rw [hn, norm_zero, zero_pow (by decide : 4 ≠ 0)]
    positivity
  obtain ⟨wt,b,hwt,he,hb⟩ :=
    pairedAt_eq_weighted_dyadic_with_dual (dvd_refl q) 1 (one_mul q) f g u 0 hf hg hn
  have hb' : (f.det : ZMod q) * (u : ZMod q) * (b : ZMod q) = (D : ZMod q) := by
    simpa only [Nat.cast_one, one_mul, hD] using hb heq
  let M := (2*f.amplitude)*(2*g.amplitude)
  have hM : 0 < M := by
    unfold M PhaseData.amplitude
    have hf' : 0 < (Int.gcd (q:ℤ) f.det : ℝ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left f.det.natAbs hq
    have hg' : 0 < (Int.gcd (q:ℤ) g.det : ℝ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left g.det.natAbs hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    exact mul_pos (mul_pos (by norm_num) (div_pos (Real.sqrt_pos.2 hf') hq'))
      (mul_pos (by norm_num) (div_pos (Real.sqrt_pos.2 hg') hq'))
  let w (r : (ZMod 8)ˣ) := wt r / (M : ℂ)
  have hw (r : (ZMod 8)ˣ) : ‖w r‖ ≤ 1 := by
    unfold w
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
    exact (div_le_one hM).2 (hwt r)
  have h8 : 8 ∣ 2^(j+3) := pow_dvd_pow 2 (by omega : 3 ≤ j+3)
  have hsum : (4 : ℂ)*pairedAt (dvd_refl q) f g u 0 =
      (M : ℂ)*weightedKloosterman 8 (2^(j+3)) h8 w 0 b := by
    rw [he, mul_zero, weightedKloosterman, weightedKloosterman, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    unfold w
    rw [← mul_assoc, mul_div_cancel₀ _ hMc]
  rw [weighted_swap] at hsum
  let K := weightedKloosterman 8 (2^(j+3)) h8 (fun r => w r⁻¹) b 0
  have hk : ‖K‖^4 ≤
      256 * ((2^(j+3) : ℕ) : ℝ)^3 * (Nat.gcd (2^(j+3)) b.natAbs : ℝ) :=
    weighted_dyadic_gcd_fourth (fun r => w r⁻¹) (fun r => hw r⁻¹) j h8 b 0
  have hc : (2^(j+3) : ℕ) = 4*q := by
    dsimp [q]
    rw [show j+3 = 2+(j+1) by omega, pow_add]
    norm_num
  have hgcd : Nat.gcd (2^(j+3)) b.natAbs ≤ 4 * Nat.gcd q D.natAbs := by
    rw [hc]
    exact dyadic_dual_gcd _ b D hb'
  have hgcd' : (Nat.gcd (2^(j+3)) b.natAbs : ℝ) ≤
      4 * (Nat.gcd q D.natAbs : ℝ) := by exact_mod_cast hgcd
  have hpow := congrArg (fun z : ℂ => ‖z‖^4) hsum
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, Complex.norm_ofNat, mul_pow] at hpow
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4^4)
  calc
    _ = M^4 * ‖K‖^4 := hpow
    _ ≤ M^4 * (256 * ((2^(j+3) : ℕ) : ℝ)^3 * (4 * (Nat.gcd q D.natAbs : ℝ))) :=
      mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_left hgcd' (by positivity))) (by positivity)
    _ = _ := by rw [hc, Nat.cast_mul, Nat.cast_ofNat]; dsimp [M, q]; ring

end Kontorovich.ApollonianLocalGlobal
