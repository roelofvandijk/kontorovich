module
public import Kontorovich.ApollonianLocalGlobal.MinorDilation

/-! For odd Möbius divisors, the small dual difference at the scaled
frequencies is four times the original difference modulo q. The original
frequency lifts themselves can have size q/2. Keep the gcd until scaling. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Classical

private theorem minor_preimage_dual {q : ℕ} [NeZero q] (u : ℕ) (A B C : ℤ)
    (v w : ZMod q × ZMod q) (hw : w ∈ minorPreimages u v) :
    (PhaseData.ofMinor u A B C v).dual =
      ((minorFirstScale u ^ 2 : ℤ) : ZMod q) * (minorOriginal A B C w).dual := by
  rw [← (mem_filter.mp hw).2]
  simp only [PhaseData.dual,PhaseData.ofMinor,minorOriginal]
  push_cast
  ring

private theorem minor_scaled_dual_normalized :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (f g : PhaseData q)
      (u : (ZMod q)ˣ) (a D l : ℤ),
      Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1 →
      Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1 →
      f.det = a^2 → g.det = a^2 →
      (l:ZMod q) * (g.dual - f.dual) = (D : ZMod q) → D ≠ 0 →
      (q : ℝ)^8 * ‖pairedAt (dvd_refl q) f g u 0‖^4 ≤
        (C * (q : ℝ)^(1 / 2 : ℝ)) * (q : ℝ)^3 * (D.natAbs : ℝ) *
          (Int.gcd (q : ℤ) (a^2) : ℝ)^4 := by
  obtain ⟨A, hA, hbound⟩ := prime_factor_loss 16 (1/2) (by norm_num) (by norm_num)
  refine ⟨4096*A, by positivity, ?_⟩
  intro q _ f g u a D l hf hg hfdet hgdet hD hDne
  have hL : pairedCRTLoss q ≤ 4096 * A * (q : ℝ)^(1/2 : ℝ) := by
    unfold pairedCRTLoss
    rw [mul_assoc]
    exact mul_le_mul (by split <;> norm_num) (hbound q (NeZero.ne _))
      (by positivity) (by norm_num)
  have he (z : PhaseData q) : z.amplitude^4 =
      (Int.gcd (q : ℤ) z.det : ℝ)^2 / (q : ℝ)^4 := by
    rw [PhaseData.amplitude, div_pow, show (4 : ℕ) = 2*2 by decide,
      pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)]
  let d : ℤ := (g.dual - f.dual).val
  have hd : g.dual - f.dual = (d : ZMod q) := by simp [d]
  have hs := pairedAt_dual_composite f g hf hg u d (hfdet.trans hgdet.symm) hd
  rw [mul_pow, he, he, hfdet, hgdet] at hs
  have hq : (q : ℝ) ≠ 0 := NeZero.natCast_ne q ℝ
  have hG : (Nat.gcd q d.natAbs : ℝ) ≤ (D.natAbs : ℝ) :=
    by
      apply Nat.cast_le.mpr
      apply Nat.le_of_dvd (Int.natAbs_pos.mpr hDne)
      have hz : (q:ℤ) ∣ l*d-D := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        rw [Int.cast_sub,Int.cast_mul,← hd,hD,sub_self]
      let m := Nat.gcd q d.natAbs
      have hm : (m:ℤ) ∣ (q:ℤ) := by exact_mod_cast Nat.gcd_dvd_left q d.natAbs
      have hmd : (m:ℤ) ∣ d := by
        apply Int.natAbs_dvd_natAbs.mp
        simpa [m] using Nat.gcd_dvd_right q d.natAbs
      have hmD : (m:ℤ) ∣ D := by
        simpa using dvd_sub (dvd_mul_of_dvd_right hmd l) (hm.trans hz)
      simpa using Int.natAbs_dvd_natAbs.mpr hmD
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (q : ℝ)^8)).trans ?_
  calc
    _ = pairedCRTLoss q * (q : ℝ)^3 * (Nat.gcd q d.natAbs : ℝ) *
        (Int.gcd (q : ℤ) (a^2) : ℝ)^4 := by
      field_simp
    _ ≤ _ := by gcongr

theorem minor_paired_bound {q c : ℕ} [NeZero q] [NeZero c] (h : q ∣ c)
    (u : ℕ) (A B C A' B' C' : ℤ) (v v' : ZMod q × ZMod q) (U : (ZMod q)ˣ)
    (a : ℤ) (M : ℝ) (hm : 0 ≤ M)
    (ht : ∀ w ∈ minorPreimages u v, ∀ w' ∈ minorPreimages u v',
      ‖pairedAt h (minorOriginal A B C w) (minorOriginal A' B' C' w') U a‖ ≤ M) :
    ‖pairedAt h (PhaseData.ofMinor u A B C v) (PhaseData.ofMinor u A' B' C' v') U a‖ ≤ 4*M := by
  rw [minor_paired_preimages]
  refine (norm_sum_le _ _).trans ?_
  have hh {α : Type} (I : Finset α) (hc : I.card ≤ 2) (f : α → ℝ)
      (D : ℝ) (hd : 0 ≤ D) (hf : ∀ i ∈ I, f i ≤ D) : ∑ i ∈ I, f i ≤ 2*D := by
    refine (sum_le_sum hf).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hd
  rw [show 4*M = 2*(2*M) by ring]
  refine hh _ (minorPreimages_card _ _) _ _ (by positivity) ?_
  intro w hw
  exact (norm_sum_le _ _).trans (hh _ (minorPreimages_card _ _) _ M hm (ht w hw))

/-- BK (5.33) on the Möbius-scaled coefficients. D is an integral
lift of the scaled difference. No bound on a preimage frequency is assumed. -/
theorem minor_equal_bend_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {q c : ℕ} [NeZero q] [NeZero c] (h : q ∣ c)
      (u : ℕ) (A B C A' B' C' : ℤ) (v v' : ZMod q × ZMod q) (U : (ZMod q)ˣ)
      (a D : ℤ), Int.gcd (Int.gcd A B : ℤ) C = 1 →
      Int.gcd (Int.gcd A' B' : ℤ) C' = 1 →
      A*C-B^2 = a^2 → A'*C'-B'^2 = a^2 →
      (PhaseData.ofMinor u A' B' C' v').dual - (PhaseData.ofMinor u A B C v).dual =
        (D : ZMod q) → D ≠ 0 →
      ‖pairedAt h (PhaseData.ofMinor u A B C v) (PhaseData.ofMinor u A' B' C' v') U 0‖ ≤
        K * ((c:ℝ)/q)^5 * (Int.gcd (q:ℤ) (a^2):ℝ) / (c:ℝ)^(9/8:ℝ) * (D.natAbs:ℝ)^(1/2:ℝ) := by
  obtain ⟨K,hK,H⟩ := minor_scaled_dual_normalized
  refine ⟨4*K^(1/4:ℝ),by positivity,?_⟩
  intro q c _ _ h u A B C A' B' C' v v' U a D hf hg hdet hdet' he hn
  simp only [mul_assoc, div_eq_mul_inv]
  apply minor_paired_bound _ _ _ _ _ _ _ _ _ _ _ _ _ (by positivity)
  intro w hw w' hw'
  rw [minor_preimage_dual u A B C v w hw, minor_preimage_dual u A' B' C' v' w' hw',
      ← mul_sub] at he
  have hb := H (minorOriginal A B C w) (minorOriginal A' B' C' w') U a D
    (minorFirstScale u ^ 2) hf hg hdet hdet' he hn
  simpa only [div_eq_mul_inv, mul_assoc] using
    norm_pairedAt_dual_le h _ _ U a D hn K hK.le hb

end Kontorovich.ApollonianLocalGlobal
