module

public import Kontorovich.ApollonianLocalGlobal.SelbergGapPoincare
public import Kontorovich.ApollonianLocalGlobal.SelbergGapKloosterman
public import PaperLib.NumberTheory.Kloosterman.CompositeBound
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic

/-! Selberg’s 3/16 theorem. Exclusion of an exceptional eigenvalue.

For 0 < λ < 3/16, the spectral parameter s₁ = 1/2 + √(1/4 − λ) lies in (3/4, 1).
The Weil–Estermann bound from PaperLib gives holomorphy of the off-diagonal
Kloosterman series for Re(w) > 3/4. The resolvent identity forces the pairing
with the Poincaré series to vanish at s₁. Unfolding against a nonzero Fourier
mode gives a nonzero pairing by the integral formula for the Bessel solution. -/

@[expose] public section

namespace Kontorovich.ApollonianLocalGlobal

open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped BigOperators InnerProductSpace MatrixGroups Real Topology

noncomputable section

/-! ### 1. Holomorphy of `kloostermanSeries` and `selbergPoincareZeta` -/

/-- Exact identification of `stdKloostermanSum` with `PaperLib`'s `Int.kloostermanSum`. -/
theorem stdKloostermanSum_eq_int_kloostermanSum (a b : ℤ) (c : ℕ) [NeZero c] :
    stdKloostermanSum a b c = Int.kloostermanSum a b c := by
  rw [stdKloostermanSum, Int.kloostermanSum_eq_sum]
  exact Finset.sum_congr rfl fun α _ => (ZMod.stdExpChar_eq_stdAddChar c _).symm

/-- Estermann–Weil composite Kloosterman bound for `stdKloostermanSum`. -/
theorem norm_stdKloostermanSum_le_card_divisors {c : ℕ} (hc : 1 ≤ c) [NeZero c] (a b : ℤ) :
    ‖stdKloostermanSum a b c‖ ≤
      (c.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Int.gcd a b) c) * Real.sqrt c := by
  rw [stdKloostermanSum_eq_int_kloostermanSum]
  exact Int.norm_kloostermanSum_le_card_divisors hc a b

/-- Holomorphy of the off-diagonal `Γ(N)` Kloosterman series on
`{w : ℂ | 3 / 4 < w.re}`. -/
theorem differentiableOn_kloostermanSeries_unconditional (N m : ℕ) [NeZero N] (hm : 1 ≤ m) :
    DifferentiableOn ℂ (kloostermanSeries N m) {w : ℂ | (3 : ℝ) / 4 < w.re} :=
  differentiableOn_kloostermanSeries_of_bound
    (fun _ hc a b _ => norm_stdKloostermanSum_le_card_divisors hc a b) N m hm

/-- Identity-coset Gamma term `N * (4 π m / N)^{-2 w} * Γ(2 w)` of the unfolded Poincaré pairing. -/
def selbergPoincareDiag (N m : ℕ) (w : ℂ) : ℂ :=
  (N : ℂ) * ((4 * Real.pi * ((m : ℝ) / N) : ℝ) : ℂ) ^ (-2 * w) * Complex.Gamma (2 * w)

/-- Full unfolded Poincaré-series pairing `Z_m(w) = diag_m(w) + kloostermanSeries N m w`. -/
def selbergPoincareZeta (N m : ℕ) [NeZero N] (w : ℂ) : ℂ :=
  selbergPoincareDiag N m w + kloostermanSeries N m w

/-- Holomorphy of the identity-coset Gamma term `selbergPoincareDiag N m` on `{w | 0 < w.re}`. -/
theorem differentiableOn_selbergPoincareDiag (N m : ℕ) [NeZero N] (hm : 1 ≤ m) :
    DifferentiableOn ℂ (selbergPoincareDiag N m) {w : ℂ | 0 < w.re} := by
  intro w hw
  have hα : 0 < 4 * Real.pi * ((m : ℝ) / N) := by
    have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    positivity
  have hpow : DifferentiableAt ℂ
      (fun z : ℂ => ((4 * Real.pi * ((m : ℝ) / N) : ℝ) : ℂ) ^ (-2 * z)) w :=
    (((hasDerivAt_id w).const_mul (-2 : ℂ)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hα.ne'))).differentiableAt
  have hgam : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (2 * z)) w := by
    have hne : ∀ n : ℕ, 2 * w ≠ -(n : ℂ) := fun n h => by
      have hre := congrArg Complex.re h
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
        Complex.neg_re, Complex.natCast_re] at hre
      linarith [show 0 < w.re from hw, Nat.cast_nonneg (α := ℝ) n]
    exact (Complex.differentiableAt_Gamma (2 * w) hne).comp w
      (differentiableAt_id.const_mul (2 : ℂ))
  exact ((hpow.const_mul (N : ℂ)).mul hgam).differentiableWithinAt

/-- Holomorphy of `selbergPoincareZeta N m` on `{w : ℂ | 3 / 4 < w.re}`. -/
theorem differentiableOn_selbergPoincareZeta (N m : ℕ) [NeZero N] (hm : 1 ≤ m) :
    DifferentiableOn ℂ (selbergPoincareZeta N m) {w : ℂ | (3 : ℝ) / 4 < w.re} :=
  ((differentiableOn_selbergPoincareDiag N m hm).mono fun w hw => by
    change 0 < w.re; linarith [show (3 : ℝ) / 4 < w.re from hw]).add
    (differentiableOn_kloostermanSeries_unconditional N m hm)

/-! ### 2. Identity-Coset Gamma Integral and Off-Diagonal Bruhat Unfolding -/

private lemma poincareSeedXY_diag_integrand (α : ℝ) (w : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    poincareSeedXY α w x y * star (poincareSeedXY α (star w + 1) x y) / (y : ℂ) ^ 2 =
      ((Real.exp (-4 * Real.pi * α * y) : ℝ) : ℂ) * (y : ℂ) ^ (2 * w - 1) := by
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hstar_pow : star ((y : ℂ) ^ (star w + 1)) = (y : ℂ) ^ (w + 1) := by
    rw [RCLike.star_def, Complex.cpow_def_of_ne_zero hyC, Complex.cpow_def_of_ne_zero hyC,
      ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hy.le, Complex.conj_ofReal,
      map_add, map_one, ← RCLike.star_def, star_star]
  have hstar_exp : star (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + y * Complex.I))) =
      Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) - y * Complex.I)) := by
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    congr 1; ring
  have hexp_mul : Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + y * Complex.I)) *
      Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) - y * Complex.I)) =
      ((Real.exp (-4 * Real.pi * α * y) : ℝ) : ℂ) := by
    rw [← Complex.exp_add, Complex.ofReal_exp]; congr 1; push_cast
    linear_combination 4 * (Real.pi : ℂ) * (α : ℂ) * (y : ℂ) * Complex.I_sq
  have hpow_mul : (y : ℂ) ^ w * (y : ℂ) ^ (w + 1) / (y : ℂ) ^ 2 = (y : ℂ) ^ (2 * w - 1) := by
    rw [← Complex.cpow_add _ _ hyC, ← Complex.cpow_natCast (y : ℂ) 2, ← Complex.cpow_sub _ _ hyC]
    congr 1; push_cast; ring
  unfold poincareSeedXY
  rw [star_mul', hstar_pow, hstar_exp]
  linear_combination ((y : ℂ) ^ w * (y : ℂ) ^ (w + 1) / (y : ℂ) ^ 2) * hexp_mul +
    ((Real.exp (-4 * Real.pi * α * y) : ℝ) : ℂ) * hpow_mul

/-- Exact evaluation of the identity-coset strip integral as `selbergPoincareDiag N m w`. -/
theorem integral_poincareDiag_eq (N m : ℕ) [NeZero N] (hm : 1 ≤ m) {w : ℂ} (hw : 0 < w.re) :
    (∫ y in Ioi (0 : ℝ), ∫ x in Ioc (0 : ℝ) N,
      poincareSeedXY ((m : ℝ) / N) w x y *
        star (poincareSeedXY ((m : ℝ) / N) (star w + 1) x y) / (y : ℂ) ^ 2) =
      selbergPoincareDiag N m w := by
  let a : ℝ := 4 * Real.pi * ((m : ℝ) / N)
  have ha : 0 < a := by
    have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    positivity
  have hinner : ∀ y ∈ Ioi (0 : ℝ),
      (∫ x in Ioc (0 : ℝ) N,
        poincareSeedXY ((m : ℝ) / N) w x y *
          star (poincareSeedXY ((m : ℝ) / N) (star w + 1) x y) / (y : ℂ) ^ 2) =
        (N : ℂ) * (((Real.exp (-a * y) : ℝ) : ℂ) * (y : ℂ) ^ (2 * w - 1)) := by
    intro y hy
    have heq : (∫ x in Ioc (0 : ℝ) N,
        poincareSeedXY ((m : ℝ) / N) w x y *
          star (poincareSeedXY ((m : ℝ) / N) (star w + 1) x y) / (y : ℂ) ^ 2) =
        ∫ _x in Ioc (0 : ℝ) N, (((Real.exp (-a * y) : ℝ) : ℂ) * (y : ℂ) ^ (2 * w - 1)) :=
      setIntegral_congr_fun measurableSet_Ioc fun x _ => by
        simpa [a, mul_assoc] using poincareSeedXY_diag_integrand ((m : ℝ) / N) w x hy
    (rw [heq, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (Nat.cast_nonneg N), Complex.real_smul]; (dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })))
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  have hgam := Complex.Gamma_eq_integral (show 0 < (2 * w).re by simp [hw])
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (2 * w - 1)) 0 ha
  rw [mul_zero] at hchg
  have hpt : ∀ y ∈ Ioi (0 : ℝ),
      ((Real.exp (-a * y) : ℝ) : ℂ) * (y : ℂ) ^ (2 * w - 1) =
        ((a : ℝ) : ℂ) ^ (-2 * w) *
          (a • (((Real.exp (-(a * y)) : ℝ) : ℂ) * ((a * y : ℝ) : ℂ) ^ (2 * w - 1))) := by
    intro y hy
    have hy' : 0 < y := hy
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hmul : ((a * y : ℝ) : ℂ) ^ (2 * w - 1) = (a : ℂ) ^ (2 * w - 1) * (y : ℂ) ^ (2 * w - 1) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le hy'.le]
    have hapow : (a : ℂ) ^ (-2 * w) * (a : ℂ) * (a : ℂ) ^ (2 * w - 1) = 1 := by
      calc
        (a : ℂ) ^ (-2 * w) * (a : ℂ) * (a : ℂ) ^ (2 * w - 1)
            = (a : ℂ) ^ (-2 * w) * ((a : ℂ) ^ (1 : ℂ) * (a : ℂ) ^ (2 * w - 1)) := by
              rw [Complex.cpow_one]; ring
        _ = (a : ℂ) ^ (-2 * w) * (a : ℂ) ^ (2 * w) := by
              rw [← Complex.cpow_add _ _ haC]; congr 2; ring
        _ = (a : ℂ) ^ (0 : ℂ) := by rw [← Complex.cpow_add _ _ haC]; simp
        _ = 1 := Complex.cpow_zero _
    rw [hmul, Complex.real_smul, neg_mul]
    linear_combination -(((Real.exp (-(a * y)) : ℝ) : ℂ) * (y : ℂ) ^ (2 * w - 1)) * hapow
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, integral_smul, hchg,
    ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ ha.ne', one_smul, selbergPoincareDiag, hgam,
    Complex.GammaIntegral, mul_assoc]

/-- Canonical `GammaNCoset N` representative with bottom row `(±c, ±d₀.val)` for a double coset. -/
def offDiagCosetRep (N : ℕ) [NeZero N] (c : {c : ℕ // 1 ≤ c ∧ N ∣ c}) (eps : Bool)
    (d₀ : {d : (ZMod (N * c.1))ˣ //
      ZMod.castHom (dvd_mul_right N c.1) (ZMod N) (d : ZMod (N * c.1)) =
        ((if eps then (1 : ℤ) else -1) : ZMod N)}) : GammaNCoset N :=
  letI : NeZero (N * c.1) := ⟨mul_ne_zero (NeZero.ne N) (by have := c.2.1; omega)⟩
  let c_signed : ℤ := if eps then (c.1 : ℤ) else -(c.1 : ℤ)
  let r : ℤ := ((d₀.1 : ZMod (N * c.1)).val : ℤ)
  ⟨(c_signed, if eps then r else -r), by
    have hdvd_c : (N : ℤ) ∣ c_signed := by
      rcases c.2.2 with ⟨t, ht⟩
      cases eps <;> simp [c_signed, ht]
    have hcop_r : IsCoprime (c.1 : ℤ) r := by
      have hu : IsUnit (((d₀.1 : ZMod (N * c.1)).val : ℕ) : ZMod (N * c.1)) := by
        rw [ZMod.natCast_zmod_val]; exact d₀.1.isUnit
      have hcopc : Nat.Coprime c.1 (d₀.1 : ZMod (N * c.1)).val :=
        (((ZMod.isUnit_iff_coprime _ _).mp hu).coprime_dvd_right (dvd_mul_left c.1 N)).symm
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by
        dsimp only [r]; rw [Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast]; exact hcopc)
    have hcop : IsCoprime c_signed (if eps then r else -r) := by
      cases eps
      · simpa [c_signed] using hcop_r.neg_left.neg_right
      · simpa [c_signed] using hcop_r
    have hrN : (r : ZMod N) = ((if eps then (1 : ℤ) else -1) : ZMod N) := by
      have hv : ((d₀.1 : ZMod (N * c.1)).val : ZMod (N * c.1)) = (d₀.1 : ZMod (N * c.1)) :=
        ZMod.natCast_zmod_val _
      have hmap := congrArg (ZMod.castHom (dvd_mul_right N c.1) (ZMod N)) hv
      rw [map_natCast, d₀.2] at hmap; simpa [r] using hmap
    exact ⟨hdvd_c, hcop, by cases eps <;> simp [hrN]⟩⟩

private lemma offDiag_phase_eq_stdAddChar (N m : ℕ) [NeZero N]
    (c : {c : ℕ // 1 ≤ c ∧ N ∣ c}) (eps : Bool)
    (d₀ : {d : (ZMod (N * c.1))ˣ //
      ZMod.castHom (dvd_mul_right N c.1) (ZMod N) (d : ZMod (N * c.1)) =
        ((if eps then (1 : ℤ) else -1) : ZMod N)}) :
    letI : NeZero (N * c.1) := ⟨mul_ne_zero (NeZero.ne N) (by have := c.2.1; omega)⟩
    let γ := liftGammaNCoset N (offDiagCosetRep N c eps d₀)
    CircleMethod.stdExp (((m : ℝ) / N) * ((γ 0 0 : ℝ) + (γ 1 1 : ℝ)) / (γ 1 0 : ℝ)) =
      ZMod.stdAddChar ((m : ZMod (N * c.1)) * (↑d₀.1⁻¹ : ZMod (N * c.1)) +
        (m : ZMod (N * c.1)) * (d₀.1 : ZMod (N * c.1))) := by
  let _ : NeZero (N * c.1) := ⟨mul_ne_zero (NeZero.ne N) (by have := c.2.1; omega)⟩
  dsimp only
  set γ := liftGammaNCoset N (offDiagCosetRep N c eps d₀)
  have hmem := liftGammaNCoset_mem_gamma N (offDiagCosetRep N c eps d₀)
  have hbot := liftGammaNCoset_bottom N (offDiagCosetRep N c eps d₀)
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.property; rwa [Matrix.det_fin_two] at this
  have hNb : (N : ℤ) ∣ γ 0 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma_mem.mp hmem).2.1
  have hNc_dvd : ((N * c.1 : ℕ) : ℤ) ∣ γ 0 1 * γ 1 0 := by
    rcases hNb with ⟨t, ht⟩
    rw [ht, hbot.1]
    cases eps
    · exact ⟨-t, by simp [offDiagCosetRep]; ring⟩
    · exact ⟨t, by simp [offDiagCosetRep]; ring⟩
  have had_mod : ((γ 0 0 : ℤ) : ZMod (N * c.1)) * ((γ 1 1 : ℤ) : ZMod (N * c.1)) = 1 := by
    have h1 : ((γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 : ℤ) : ZMod (N * c.1)) = 1 := by rw [hdet]; simp
    have h0 : ((γ 0 1 * γ 1 0 : ℤ) : ZMod (N * c.1)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hNc_dvd
    simpa [Int.cast_sub, Int.cast_mul, h0] using h1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hc0 : (c.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := c.2.1; omega)
  cases eps
  · have hc_eq : (γ 1 0 : ℝ) = -(c.1 : ℝ) := by rw [hbot.1]; simp [offDiagCosetRep]
    have hd_mod : ((γ 1 1 : ℤ) : ZMod (N * c.1)) = -(d₀.1 : ZMod (N * c.1)) := by
      rw [hbot.2]; simp [offDiagCosetRep]
    have ha_mod : ((-γ 0 0 : ℤ) : ZMod (N * c.1)) = (↑d₀.1⁻¹ : ZMod (N * c.1)) := by
      refine Units.mul_eq_one_iff_eq_inv.mp ?_
      rw [hd_mod, mul_neg] at had_mod; simpa [Int.cast_neg] using had_mod
    have harg : ((m : ℝ) / N) * ((γ 0 0 : ℝ) + (γ 1 1 : ℝ)) / (γ 1 0 : ℝ) =
        (((m : ℤ) * (-γ 0 0 + -γ 1 1) : ℤ) : ℝ) / ((N * c.1 : ℕ) : ℝ) := by
      rw [hc_eq]; push_cast; field_simp [hN0, hc0]; ring
    rw [harg, CircleMethod.stdExp_div_eq_stdAddChar]
    congr 1; rw [Int.cast_mul, Int.cast_add, ha_mod, Int.cast_neg, hd_mod, neg_neg, mul_add]; simp
  · have hc_eq : (γ 1 0 : ℝ) = (c.1 : ℝ) := by rw [hbot.1]; simp [offDiagCosetRep]
    have hd_mod : ((γ 1 1 : ℤ) : ZMod (N * c.1)) = (d₀.1 : ZMod (N * c.1)) := by
      rw [hbot.2]; simp [offDiagCosetRep]
    have ha_mod : ((γ 0 0 : ℤ) : ZMod (N * c.1)) = (↑d₀.1⁻¹ : ZMod (N * c.1)) := by
      refine Units.mul_eq_one_iff_eq_inv.mp ?_; rwa [← hd_mod]
    have harg : ((m : ℝ) / N) * ((γ 0 0 : ℝ) + (γ 1 1 : ℝ)) / (γ 1 0 : ℝ) =
        (((m : ℤ) * (γ 0 0 + γ 1 1) : ℤ) : ℝ) / ((N * c.1 : ℕ) : ℝ) := by
      rw [hc_eq]; push_cast; field_simp [hN0, hc0]
    rw [harg, CircleMethod.stdExp_div_eq_stdAddChar]
    congr 1; rw [Int.cast_mul, Int.cast_add, ha_mod, hd_mod, mul_add]; simp

/-- Exact double-coset unfolding at modulus `c` (`1 ≤ c`, `N ∣ c`): summing the unfolded
single-coset integrals from `integral_poincare_coset_eq` over `eps ∈ {true, false}` and
`d₀ ∈ (ZMod (N * c))ˣ` with `d₀ ≡ ±1 (mod N)` yields the `c`-th term of `kloostermanSeries N m w`. -/
theorem sum_offDiag_coset_eq_kloostermanTerm (N m : ℕ) [NeZero N] (hm : 1 ≤ m)
    (c : {c : ℕ // 1 ≤ c ∧ N ∣ c}) {w : ℂ} (hw : 1 / 2 < w.re) :
    letI : NeZero c.1 := ⟨by have := c.2.1; omega⟩
    (∑ eps : Bool,
      ∑ d₀ : {d : (ZMod (N * c.1))ˣ //
        ZMod.castHom (dvd_mul_right N c.1) (ZMod N) (d : ZMod (N * c.1)) =
          ((if eps then (1 : ℤ) else -1) : ZMod N)},
        let γ := liftGammaNCoset N (offDiagCosetRep N c eps d₀)
        ∫ y in Ioi (0 : ℝ), ∫ x : ℝ,
          ((y / ((γ 1 0 : ℝ) ^ 2 * y ^ 2 + ((γ 1 0 : ℝ) * x + (γ 1 1 : ℝ)) ^ 2) : ℝ) : ℂ) ^ w *
            Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) / N : ℝ) : ℂ) *
              (((γ 0 0 : ℂ) * (x + y * Complex.I) + γ 0 1) /
                ((γ 1 0 : ℂ) * (x + y * Complex.I) + γ 1 1))) *
          ((y : ℂ) ^ (w + 1) *
            Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / N : ℝ) : ℂ) * (x - y * Complex.I))) /
          ((y : ℂ) ^ 2)) =
      ((c.1 : ℝ) : ℂ) ^ (-2 * w) *
        (gammaNKloostermanSum N m m c.1 1 + gammaNKloostermanSum N m m c.1 (-1)) *
        kloostermanArchIntegral ((m : ℝ) / N) c.1 w := by
  let _ : NeZero c.1 := ⟨by have := c.2.1; omega⟩
  let _ : NeZero (N * c.1) := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne c.1)⟩
  have hα : 0 < (m : ℝ) / N := div_pos (by exact_mod_cast hm) (Nat.cast_pos.mpr (NeZero.pos N))
  have hterm (eps : Bool)
      (d₀ : {d : (ZMod (N * c.1))ˣ //
        ZMod.castHom (dvd_mul_right N c.1) (ZMod N) (d : ZMod (N * c.1)) =
          ((if eps then (1 : ℤ) else -1) : ZMod N)}) :
      (let γ := liftGammaNCoset N (offDiagCosetRep N c eps d₀)
       ∫ y in Ioi (0 : ℝ), ∫ x : ℝ,
        ((y / ((γ 1 0 : ℝ) ^ 2 * y ^ 2 + ((γ 1 0 : ℝ) * x + (γ 1 1 : ℝ)) ^ 2) : ℝ) : ℂ) ^ w *
          Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) / N : ℝ) : ℂ) *
            (((γ 0 0 : ℂ) * (x + y * Complex.I) + γ 0 1) /
              ((γ 1 0 : ℂ) * (x + y * Complex.I) + γ 1 1))) *
        ((y : ℂ) ^ (w + 1) *
          Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / N : ℝ) : ℂ) * (x - y * Complex.I))) /
        ((y : ℂ) ^ 2)) =
        ((c.1 : ℝ) : ℂ) ^ (-2 * w) *
          ZMod.stdAddChar ((m : ZMod (N * c.1)) * (↑d₀.1⁻¹ : ZMod (N * c.1)) +
            (m : ZMod (N * c.1)) * (d₀.1 : ZMod (N * c.1))) *
          kloostermanArchIntegral ((m : ℝ) / N) c.1 w := by
    let γ := liftGammaNCoset N (offDiagCosetRep N c eps d₀)
    have hbot := liftGammaNCoset_bottom N (offDiagCosetRep N c eps d₀)
    have hc_ne : γ 1 0 ≠ 0 := by
      dsimp [γ]; rw [hbot.1]; cases eps <;> simp [offDiagCosetRep] <;> have := c.2.1 <;> omega
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have := γ.property; rwa [Matrix.det_fin_two] at this
    have hc_abs : (γ 1 0).natAbs = c.1 := by
      dsimp [γ]; rw [hbot.1]; cases eps <;> simp [offDiagCosetRep]
    have hinner : EqOn
        (fun y : ℝ => ∫ x : ℝ,
          ((y / ((γ 1 0 : ℝ) ^ 2 * y ^ 2 + ((γ 1 0 : ℝ) * x + (γ 1 1 : ℝ)) ^ 2) : ℝ) : ℂ) ^ w *
            Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) / N : ℝ) : ℂ) *
              (((γ 0 0 : ℂ) * (x + y * Complex.I) + γ 0 1) /
                ((γ 1 0 : ℂ) * (x + y * Complex.I) + γ 1 1))) *
          ((y : ℂ) ^ (w + 1) *
            Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / N : ℝ) : ℂ) * (x - y * Complex.I))) /
          ((y : ℂ) ^ 2))
        (fun y : ℝ => ((c.1 : ℝ) : ℂ) ^ (-2 * w) *
          ZMod.stdAddChar ((m : ZMod (N * c.1)) * (↑d₀.1⁻¹ : ZMod (N * c.1)) +
            (m : ZMod (N * c.1)) * (d₀.1 : ZMod (N * c.1))) *
          ∫ u : ℝ, kloostermanArchIntegrand ((m : ℝ) / N) c.1 w y u) (Ioi 0) := fun y hy => by
      have h := integral_poincare_coset_eq hα hw hc_ne hdet y hy
      rwa [hc_abs, offDiag_phase_eq_stdAddChar N m c eps d₀] at h
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul, kloostermanArchIntegral]
  simp_rw [hterm]
  have hsum_b (eps : Bool) :
      (∑ d₀ : {d : (ZMod (N * c.1))ˣ //
        ZMod.castHom (dvd_mul_right N c.1) (ZMod N) (d : ZMod (N * c.1)) =
          ((if eps then (1 : ℤ) else -1) : ZMod N)},
        ((c.1 : ℝ) : ℂ) ^ (-2 * w) *
          ZMod.stdAddChar ((m : ZMod (N * c.1)) * (↑d₀.1⁻¹ : ZMod (N * c.1)) +
            (m : ZMod (N * c.1)) * (d₀.1 : ZMod (N * c.1))) *
          kloostermanArchIntegral ((m : ℝ) / N) c.1 w) =
        ((c.1 : ℝ) : ℂ) ^ (-2 * w) * gammaNKloostermanSum N m m c.1 (if eps then 1 else -1) *
          kloostermanArchIntegral ((m : ℝ) / N) c.1 w := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    congr 2; rw [gammaNKloostermanSum]
    refine Finset.sum_nbij (fun d₀ => d₀.1)
      (fun d₀ _ => by have h := d₀.2; cases eps <;> simpa using h)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun d hd => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd
        exact ⟨⟨d, by cases eps <;> simpa using hd⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => by simp)
  simp_rw [hsum_b]
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-! ### 3. Coercive Lax–Milgram Resolvent and Analytic Continuation Contradiction -/

private lemma inner_hermitian_expand {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (hH : ∀ x y : H, ⟪x, A y⟫_ℂ = ⟪A x, y⟫_ℂ) (x y : H) (t : ℂ) :
    ⟪x + t • y, A (x + t • y)⟫_ℂ =
      ⟪x, A x⟫_ℂ + t * ⟪x, A y⟫_ℂ + star t * star (⟪x, A y⟫_ℂ) + (star t * t) * ⟪y, A y⟫_ℂ := by
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left,
    show ⟪y, A x⟫_ℂ = star (⟪x, A y⟫_ℂ) by rw [RCLike.star_def, inner_conj_symm, hH]]
  simp only [RCLike.star_def]; ring

lemma sq_norm_inner_le_of_hermitian_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (hH : ∀ x y : H, ⟪x, A y⟫_ℂ = ⟪A x, y⟫_ℂ)
    (hnn : ∀ x : H, 0 ≤ (⟪x, A x⟫_ℂ).re) (x y : H) :
    ‖⟪x, A y⟫_ℂ‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re * (⟪y, A y⟫_ℂ).re := by
  have hreal (v : H) : ⟪v, A v⟫_ℂ = ((⟪v, A v⟫_ℂ).re : ℂ) := by
    refine Complex.ext rfl ?_
    have him := congrArg Complex.im (show star (⟪v, A v⟫_ℂ) = ⟪v, A v⟫_ℂ by rw [RCLike.star_def, inner_conj_symm, hH])
    simp only [RCLike.star_def, Complex.conj_im] at him; simp; linarith
  by_cases hy0 : (⟪y, A y⟫_ℂ).re = 0
  · have hzero : ⟪x, A y⟫_ℂ = 0 := by
      by_contra hne
      let t : ℂ := -((⟪x, A x⟫_ℂ).re + 1) / (2 * ⟪x, A y⟫_ℂ)
      have hnonneg := hnn (x + t • y)
      rw [inner_hermitian_expand A hH x y t, hreal x, hreal y, hy0, Complex.ofReal_zero,
        mul_zero, add_zero] at hnonneg
      have h1 : t * ⟪x, A y⟫_ℂ = -(((⟪x, A x⟫_ℂ).re + 1 : ℝ) : ℂ) / 2 := by
        dsimp [t]; field_simp [hne]; push_cast; ring
      have h2 : (t * ⟪x, A y⟫_ℂ + star t * star (⟪x, A y⟫_ℂ)).re = -((⟪x, A x⟫_ℂ).re + 1) := by
        rw [← star_mul', h1, RCLike.star_def]
        simp only [Complex.add_re, Complex.conj_re, Complex.neg_re, Complex.div_ofNat_re,
          Complex.ofReal_re]; ring
      rw [Complex.add_re, Complex.add_re, Complex.ofReal_re] at hnonneg
      rw [Complex.add_re] at h2; linarith
    simp [hzero, hy0]
  · have hypos : 0 < (⟪y, A y⟫_ℂ).re := lt_of_le_of_ne (hnn y) (Ne.symm hy0)
    let t : ℂ := -(star (⟪x, A y⟫_ℂ)) / ((⟪y, A y⟫_ℂ).re : ℂ)
    have hnonneg := hnn (x + t • y)
    have hnormsq : (starRingEnd ℂ) (⟪x, A y⟫_ℂ) * ⟪x, A y⟫_ℂ = (‖⟪x, A y⟫_ℂ‖ : ℂ) ^ 2 :=
      Complex.conj_mul' _
    have hyC : ((⟪y, A y⟫_ℂ).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hypos.ne'
    have hsimp : ⟪x + t • y, A (x + t • y)⟫_ℂ =
        (((⟪x, A x⟫_ℂ).re - ‖⟪x, A y⟫_ℂ‖ ^ 2 / (⟪y, A y⟫_ℂ).re : ℝ) : ℂ) := by
      rw [inner_hermitian_expand A hH x y t, hreal x, hreal y]
      have hst : star t = -(⟪x, A y⟫_ℂ) / ((⟪y, A y⟫_ℂ).re : ℂ) := by
        dsimp [t]; rw [map_div₀, map_neg, Complex.conj_conj, Complex.conj_ofReal]
      rw [hst]; dsimp [t]; push_cast; field_simp [hyC]
      linear_combination -hnormsq
    rw [hsimp, Complex.ofReal_re] at hnonneg
    exact (div_le_iff₀ hypos).mp (by linarith)

private lemma isUnit_of_hermitian_coercive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hH : ∀ x y : H, ⟪x, A y⟫_ℂ = ⟪A x, y⟫_ℂ)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ x : H, c * ‖x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re) :
    IsUnit A := by
  have hlow (x : H) : c * ‖x‖ ≤ ‖A x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have h1 : c * ‖x‖ ^ 2 ≤ ‖x‖ * ‖A x‖ :=
        (hcoer x).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm x (A x)))
      nlinarith
  have hinj : Function.Injective A := fun x y hxy => by
    have hle := hlow (x - y); rw [map_sub, hxy, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith))
  have hclosed : IsClosed (Set.range (A : H → H)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu htend; choose v hv using hu
    have hcauchy : CauchySeq v := Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := hlow (v m - v n); rw [map_sub, hv m, hv n, ← dist_eq_norm, ← dist_eq_norm] at h1
      nlinarith [hN m hm n hn]
    obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    exact ⟨v₀, tendsto_nhds_unique ((A.continuous.tendsto v₀).comp hv₀)
      (by simpa [Function.comp_def, hv] using htend)⟩
  have hsurj : Function.Surjective A := by
    let K : Submodule ℂ H := LinearMap.range (A : H →ₗ[ℂ] H)
    have : CompleteSpace K := hclosed.completeSpace_coe
    have hbot : K.orthogonal = ⊥ := (Submodule.eq_bot_iff _).mpr fun w hw => by
      have h0 : ⟪w, A w⟫_ℂ = 0 := by rw [hH]; exact hw (A w) ⟨w, rfl⟩
      have hle := hcoer w; rw [h0, Complex.zero_re] at hle
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
    intro y
    have hy : y ∈ K := by rw [Submodule.orthogonal_eq_bot_iff.mp hbot]; trivial
    exact hy
  let eLin : H ≃ₗ[ℂ] H := LinearEquiv.ofBijective (A : H →ₗ[ℂ] H) ⟨hinj, hsurj⟩
  let Ainv : H →L[ℂ] H := eLin.symm.toLinearMap.mkContinuous c⁻¹ fun y => by
    have h1 := hlow (eLin.symm y)
    have hAe : A (eLin.symm y) = y := eLin.apply_symm_apply y
    rw [hAe] at h1
    calc ‖eLin.symm y‖ = c⁻¹ * (c * ‖eLin.symm y‖) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
  exact ⟨⟨A, Ainv, ContinuousLinearMap.ext eLin.apply_symm_apply,
    ContinuousLinearMap.ext eLin.symm_apply_apply⟩, rfl⟩

/-- Spectral parameter `s₁ = 1/2 + √(1/4 - lam)` lies in `(3/4, 1)` and satisfies
`s₁ (1 - s₁) = lam` whenever `0 < lam < 3/16`. -/
theorem selberg_spectral_param {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 3 / 16) :
    3 / 4 < 1 / 2 + Real.sqrt (1 / 4 - lam) ∧
      1 / 2 + Real.sqrt (1 / 4 - lam) < 1 ∧
      (1 / 2 + Real.sqrt (1 / 4 - lam)) * (1 - (1 / 2 + Real.sqrt (1 / 4 - lam))) = lam := by
  have hsqrt_gt : (1 / 4 : ℝ) < Real.sqrt (1 / 4 - lam) := by
    rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsqrt_lt : Real.sqrt (1 / 4 - lam) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hsq : (Real.sqrt (1 / 4 - lam)) ^ 2 = 1 / 4 - lam := Real.sq_sqrt (by linarith)
  exact ⟨by linarith, by linarith, by nlinarith⟩

private lemma shiftedOp_coercive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (hM_nn : ∀ x : H, 0 ≤ (⟪x, M x⟫_ℂ).re)
    {lam s : ℝ} (hlam0 : 0 < lam) (hμ : s * (1 - s) < lam)
    (hray : ∀ x : H, (1 + lam) * (⟪x, M x⟫_ℂ).re ≤ ‖x‖ ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ^ 2 ≤ (⟪x, (1 - (1 + (s : ℂ) * (1 - (s : ℂ))) • M) x⟫_ℂ).re := by
  refine ⟨min 1 ((lam - s * (1 - s)) / (1 + lam)),
    lt_min zero_lt_one (div_pos (by linarith) (by linarith)), fun x => ?_⟩
  have hre : (⟪x, (1 - (1 + (s : ℂ) * (1 - (s : ℂ))) • M) x⟫_ℂ).re =
      ‖x‖ ^ 2 - (1 + s * (1 - s)) * (⟪x, M x⟫_ℂ).re := by
    simp only [sub_apply, one_apply_eq_self, smul_apply, inner_sub_right, inner_smul_right]
    rw [show (1 + (s : ℂ) * (1 - (s : ℂ))) = ((1 + s * (1 - s) : ℝ) : ℂ) by push_cast; ring,
      Complex.sub_re,
      show (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 by rw [inner_self_eq_norm_sq_to_K, pow_two, pow_two]; simp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  by_cases h1μ : 1 + s * (1 - s) ≤ 0
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (by nlinarith [hM_nn x])
  · push Not at h1μ
    have hMle : (⟪x, M x⟫_ℂ).re ≤ ‖x‖ ^ 2 / (1 + lam) :=
      (le_div_iff₀ (by linarith)).mpr (by linarith [hray x])
    have hstep := mul_le_mul_of_nonneg_left hMle h1μ.le
    have halg : ‖x‖ ^ 2 - (1 + s * (1 - s)) * (‖x‖ ^ 2 / (1 + lam)) =
        ((lam - s * (1 - s)) / (1 + lam)) * ‖x‖ ^ 2 := by
      field_simp [show (1 + lam : ℝ) ≠ 0 by linarith]; ring
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (by linarith)

/-- **Selberg's Coercive Lax–Milgram Resolvent Orthogonality**:
On a complex Hilbert space `H` with self-adjoint nonnegative `L²` operator `M` and Rayleigh floor
`lam ∈ (0, 3/16)` (`(1 + lam) Re ⟪v, M v⟫ ≤ ‖v‖²`), given holomorphic Poincaré data `(F, L)` on
`{w | 0 < w.re}` matching `selbergPoincareZeta N m` on `{w | 1 < w.re}`, every `lam`-minimizer
`u : H` (`‖u‖² ≤ (1 + lam) Re ⟪u, M u⟫`) satisfies `L (s₁ : ℂ) u = 0` at `s₁ = 1/2 + √(1/4 - lam)`. -/
theorem selberg_resolvent_orthogonality {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N m : ℕ) [NeZero N] (hm : 1 ≤ m)
    (M : H →L[ℂ] H)
    (hM_herm : ∀ x y : H, ⟪x, M y⟫_ℂ = ⟪M x, y⟫_ℂ)
    (hM_nn : ∀ x : H, 0 ≤ (⟪x, M x⟫_ℂ).re)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 3 / 16)
    (hray : ∀ x : H, (1 + lam) * (⟪x, M x⟫_ℂ).re ≤ ‖x‖ ^ 2)
    (F : ℂ → H) (hF : DifferentiableOn ℂ F {w : ℂ | 0 < w.re})
    (L : ℂ → (H →L[ℂ] ℂ)) (hL : DifferentiableOn ℂ L {w : ℂ | 0 < w.re})
    (hreal : ∀ s : ℝ, 0 < s → ∀ v : H, L (s : ℂ) v = ⟪F (s : ℂ), v⟫_ℂ)
    (hpoinc : ∀ w : ℂ, 1 < w.re → ∃ P : H,
      (1 - (1 + w * (1 - w)) • M) P = (((4 * Real.pi * ((m : ℝ) / N) : ℝ) : ℂ) * w) • F w ∧
      L w P = selbergPoincareZeta N m w)
    (u : H) (hu : ‖u‖ ^ 2 ≤ (1 + lam) * (⟪u, M u⟫_ℂ).re) :
    L ((1 / 2 + Real.sqrt (1 / 4 - lam) : ℝ) : ℂ) u = 0 := by
  set s₁ : ℝ := 1 / 2 + Real.sqrt (1 / 4 - lam)
  have hs₁_gt : 3 / 4 < s₁ := (selberg_spectral_param hlam0 hlam1).1
  have hs₁_lt : s₁ < 1 := (selberg_spectral_param hlam0 hlam1).2.1
  have hs₁_eq : s₁ * (1 - s₁) = lam := (selberg_spectral_param hlam0 hlam1).2.2
  let α : ℝ := (m : ℝ) / N
  have hα : 0 < α := div_pos (by exact_mod_cast hm) (Nat.cast_pos.mpr (NeZero.pos N))
  let T : ℂ → (H →L[ℂ] H) := fun w => 1 - (1 + w * (1 - w)) • M
  have hT_diff : Differentiable ℂ T := (differentiable_const (1 : H →L[ℂ] H)).sub
    (((differentiable_const (1 : ℂ)).add
      (differentiable_id.mul ((differentiable_const (1 : ℂ)).sub differentiable_id))).smul
      (differentiable_const M))
  have hT_herm (s : ℝ) (x y : H) : ⟪x, T (s : ℂ) y⟫_ℂ = ⟪T (s : ℂ) x, y⟫_ℂ := by
    simp only [T, sub_apply, one_apply_eq_self, smul_apply, inner_sub_right, inner_sub_left,
      inner_smul_right, inner_smul_left, hM_herm]
    rw [show (starRingEnd ℂ) (1 + (s : ℂ) * (1 - (s : ℂ))) = 1 + (s : ℂ) * (1 - (s : ℂ)) by simp]
  have hT_unit (s : ℝ) (hs : s₁ < s) : IsUnit (T (s : ℂ)) := by
    obtain ⟨c, hc, hcoer⟩ := shiftedOp_coercive (s := s) M hM_nn hlam0 (by rw [← hs₁_eq]; nlinarith) hray
    exact isUnit_of_hermitian_coercive (T (s : ℂ)) (hT_herm s) hc hcoer
  let U : Set ℂ := {w : ℂ | IsUnit (T w) ∧ (3 : ℝ) / 4 < w.re}
  have hU_open : IsOpen U :=
    (Units.isOpen.preimage hT_diff.continuous).inter (isOpen_lt continuous_const Complex.continuous_re)
  let Ω : Set ℂ := connectedComponentIn U (2 : ℂ)
  have hΩ_open : IsOpen Ω := isOpen_iff_mem_nhds.mpr fun z hz => by
    rw [show Ω = connectedComponentIn U z from connectedComponentIn_eq hz]
    exact connectedComponentIn_mem_nhds (hU_open.mem_nhds (connectedComponentIn_subset U _ hz))
  have hΩ_sub : Ω ⊆ U := connectedComponentIn_subset U (2 : ℂ)
  have hray_sub : Complex.ofReal '' Ioi s₁ ⊆ Ω :=
    (isPreconnected_Ioi.image Complex.ofReal Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
      ⟨(2 : ℝ), show s₁ < 2 by linarith, by norm_num⟩ (by rintro _ ⟨s, hs, rfl⟩; exact ⟨hT_unit s hs, by simp; linarith [show s₁ < s from hs]⟩)
  let c_fun : ℂ → ℂ := fun w => ((4 * Real.pi * α : ℝ) : ℂ) * w
  let R : ℂ → H := fun w => (Ring.inverse (T w)) (c_fun w • F w)
  let Φ : ℂ → ℂ := fun w => L w (R w)
  have hΩ_pos : Ω ⊆ {w : ℂ | 0 < w.re} := fun w hw => by change 0 < w.re; linarith [(hΩ_sub hw).2]
  have hΦ_diff : DifferentiableOn ℂ Φ Ω :=
    (hL.mono hΩ_pos).clm_apply (((hT_diff.differentiableOn).inverse fun w hw => (hΩ_sub hw).1).clm_apply
      (((differentiable_id.const_mul _).differentiableOn).smul (hF.mono hΩ_pos)))
  have hΦ_eq_Z : EqOn Φ (selbergPoincareZeta N m) Ω := by
    have h2Ω : (2 : ℂ) ∈ Ω := hray_sub ⟨(2 : ℝ), show s₁ < 2 by linarith, by norm_num⟩
    have hnhd : (Ω ∩ {w : ℂ | 1 < w.re}) ∈ 𝓝 (2 : ℂ) :=
      (hΩ_open.inter (isOpen_lt continuous_const Complex.continuous_re)).mem_nhds ⟨h2Ω, by norm_num⟩
    refine (hΦ_diff.analyticOnNhd hΩ_open).eqOn_of_preconnected_of_eventuallyEq
      (((differentiableOn_selbergPoincareZeta N m hm).mono fun w hw => (hΩ_sub hw).2).analyticOnNhd hΩ_open)
      isPreconnected_connectedComponentIn h2Ω ?_
    filter_upwards [hnhd] with w ⟨hwΩ, hw1⟩
    obtain ⟨P, hP_pde, hP_L⟩ := hpoinc w hw1
    rcases (hΩ_sub hwΩ).1 with ⟨uT, huT⟩
    have hRP : R w = P := by
      dsimp [R, T] at huT ⊢; rw [← hP_pde, ← huT, Ring.inverse_unit]
      change ((↑uT⁻¹ * ↑uT : H →L[ℂ] H) P) = P
      rw [Units.inv_mul, one_apply_eq_self]
    dsimp [Φ]; rw [hRP, hP_L]
  have hcs (s : ℝ) (hs : s₁ < s) :
      (4 * Real.pi * α * s) * ‖L (s : ℂ) u‖ ^ 2 ≤
        (lam - s * (1 - s)) * (⟪u, M u⟫_ℂ).re * (selbergPoincareZeta N m (s : ℂ)).re := by
    have hs0 : 0 < s := by linarith
    have hc_pos : 0 < 4 * Real.pi * α * s := by positivity
    have hsΩ : (s : ℂ) ∈ Ω := hray_sub ⟨s, hs, rfl⟩
    obtain ⟨c0, hc0, hcoer⟩ := shiftedOp_coercive (s := s) M hM_nn hlam0 (by rw [← hs₁_eq]; nlinarith) hray
    have hnn_T (x : H) : 0 ≤ (⟪x, T (s : ℂ) x⟫_ℂ).re :=
      le_trans (mul_nonneg hc0.le (sq_nonneg _)) (hcoer x)
    have hTR : T (s : ℂ) (R (s : ℂ)) = c_fun (s : ℂ) • F (s : ℂ) := by
      rcases (hΩ_sub hsΩ).1 with ⟨uT, huT⟩
      dsimp [R]; rw [← huT, Ring.inverse_unit]
      change ((↑uT * ↑uT⁻¹ : H →L[ℂ] H) (c_fun (s : ℂ) • F (s : ℂ))) = _
      rw [Units.mul_inv, one_apply_eq_self]
    have hc_eq : c_fun (s : ℂ) = ((4 * Real.pi * α * s : ℝ) : ℂ) := by dsimp [c_fun]; push_cast; ring
    have hLHS : ‖⟪u, T (s : ℂ) (R (s : ℂ))⟫_ℂ‖ ^ 2 = (4 * Real.pi * α * s) ^ 2 * ‖L (s : ℂ) u‖ ^ 2 := by
      rw [hTR, inner_smul_right, norm_mul, mul_pow, hc_eq, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le, ← norm_star (⟪u, F (s : ℂ)⟫_ℂ), RCLike.star_def,
        inner_conj_symm, ← hreal s hs0 u]
    have hRu : (⟪u, T (s : ℂ) u⟫_ℂ).re ≤ (lam - s * (1 - s)) * (⟪u, M u⟫_ℂ).re := by
      simp only [T, sub_apply, one_apply_eq_self, smul_apply, inner_sub_right, inner_smul_right]
      rw [show (1 + (s : ℂ) * (1 - (s : ℂ))) = ((1 + s * (1 - s) : ℝ) : ℂ) by push_cast; ring,
        Complex.sub_re,
        show (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 by rw [inner_self_eq_norm_sq_to_K, pow_two, pow_two]; simp,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; linarith
    have hRR : (⟪R (s : ℂ), T (s : ℂ) (R (s : ℂ))⟫_ℂ).re =
        (4 * Real.pi * α * s) * (selbergPoincareZeta N m (s : ℂ)).re := by
      rw [hTR, inner_smul_right, hc_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hconj : (⟪R (s : ℂ), F (s : ℂ)⟫_ℂ).re = (Φ (s : ℂ)).re := by
        dsimp [Φ]; rw [hreal s hs0 (R (s : ℂ)), ← inner_conj_symm, Complex.conj_re]
      rw [hconj, hΦ_eq_Z hsΩ]
    have hcs_raw := sq_norm_inner_le_of_hermitian_nonneg (T (s : ℂ)) (hT_herm s) hnn_T u (R (s : ℂ))
    have hRR_nn : 0 ≤ (4 * Real.pi * α * s) * (selbergPoincareZeta N m (s : ℂ)).re := by
      rw [← hRR]; exact hnn_T (R (s : ℂ))
    rw [hLHS, hRR] at hcs_raw
    have hcomb := hcs_raw.trans (mul_le_mul_of_nonneg_right hRu hRR_nn)
    nlinarith
  have hL_cont : ContinuousAt (fun s : ℝ => L (s : ℂ) u) s₁ :=
    (((hL.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp; linarith))).clm_apply (differentiableAt_const u)).continuousAt).comp
      Complex.continuous_ofReal.continuousAt
  have hZ_cont : ContinuousAt (fun s : ℝ => (selbergPoincareZeta N m (s : ℂ)).re) s₁ :=
    Complex.continuous_re.continuousAt.comp
      ((((differentiableOn_selbergPoincareZeta N m hm).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by simp; exact hs₁_gt))).continuousAt).comp Complex.continuous_ofReal.continuousAt)
  have htend_L : Tendsto (fun s : ℝ => (4 * Real.pi * α * s) * ‖L (s : ℂ) u‖ ^ 2) (𝓝[>] s₁)
      (𝓝 ((4 * Real.pi * α * s₁) * ‖L (s₁ : ℂ) u‖ ^ 2)) :=
    ((continuousAt_id.const_mul _).mul ((hL_cont.norm).pow 2)).tendsto.mono_left nhdsWithin_le_nhds
  have htend_R : Tendsto (fun s : ℝ => (lam - s * (1 - s)) * (⟪u, M u⟫_ℂ).re *
      (selbergPoincareZeta N m (s : ℂ)).re) (𝓝[>] s₁) (𝓝 0) := by
    rw [show (0 : ℝ) = (lam - s₁ * (1 - s₁)) * (⟪u, M u⟫_ℂ).re * (selbergPoincareZeta N m (s₁ : ℂ)).re by
      rw [hs₁_eq, sub_self, zero_mul, zero_mul]]
    exact (((continuousAt_const.sub (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))).mul
      continuousAt_const).mul hZ_cont).tendsto.mono_left nhdsWithin_le_nhds
  have hle0 := le_of_tendsto_of_tendsto htend_L htend_R (eventually_nhdsWithin_of_forall fun s hs => hcs s hs)
  have hc1_pos : 0 < 4 * Real.pi * α * s₁ := by exact (by
  have hs₁_pos : 0 < s₁ := by linarith
  exact mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hα) hs₁_pos)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))

/-! ### 4. Modified Bessel `L²` Uniqueness and Nonvanishing Fourier–Bessel Pairing -/

private lemma besselK_pow_integrable {x : ℝ} (hx : 0 < x) (ν : ℝ) (n : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ n * Real.cosh (ν * t))
      (Ioi 0) := by
  let B : ℝ := (n : ℝ) + |ν| + 1
  refine ((integrableOn_exp_neg_Ioi (0 : ℝ)).const_mul (Real.exp (B ^ 2 / (x / 2)))).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [Real.norm_of_nonneg (by positivity)]
  have hcosh_lb : t ^ 2 / 8 ≤ Real.cosh t := by
    have h1 : Real.exp t / 2 ≤ Real.cosh t := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
    have h2 : (t / 2 + 1) ^ 2 ≤ Real.exp t := by
      calc (t / 2 + 1) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (t / 2)) 2
        _ = Real.exp t := by rw [pow_two, ← Real.exp_add, add_halves]
    nlinarith
  have hpow : (Real.cosh t) ^ n ≤ Real.exp ((n : ℝ) * t) := by
    have hc : Real.cosh t ≤ Real.exp t := by
      rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]
    calc (Real.cosh t) ^ n ≤ (Real.exp t) ^ n := pow_le_pow_left₀ (Real.cosh_pos t).le hc n
      _ = Real.exp ((n : ℝ) * t) := by rw [← Real.exp_nat_mul]
  have hnu : Real.cosh (ν * t) ≤ Real.exp (|ν| * t) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (ν * t) ≤ Real.exp (|ν| * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self ν) ht0)
    have h2 : Real.exp (-(ν * t)) ≤ Real.exp (|ν| * t) :=
      Real.exp_le_exp.mpr (by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs ν) ht0)
    linarith
  have hquad : -x * Real.cosh t + (n : ℝ) * t + |ν| * t ≤ B ^ 2 / (x / 2) - t := by
    have hsq : 0 ≤ (x / 8) * (t - 4 * B / x) ^ 2 := by positivity
    have hexp : B ^ 2 / (x / 2) - (B * t - (x / 8) * t ^ 2) = (x / 8) * (t - 4 * B / x) ^ 2 := by
      field_simp [hx.ne']; ring
    dsimp [B] at hexp hsq ⊢; nlinarith
  calc
    Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ n * Real.cosh (ν * t)
        ≤ Real.exp (-x * Real.cosh t) * Real.exp ((n : ℝ) * t) * Real.exp (|ν| * t) := by gcongr
    _ = Real.exp (-x * Real.cosh t + (n : ℝ) * t + |ν| * t) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (B ^ 2 / (x / 2) - t) := Real.exp_le_exp.mpr hquad
    _ = Real.exp (B ^ 2 / (x / 2)) * Real.exp (-t) := by rw [sub_eq_add_neg, Real.exp_add]

private lemma besselK_mul_rpow_le {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : 0 < x) :
    x ^ ν * besselK ν x ≤ 2 ^ ν * Real.Gamma ν := by
  let φ : ℝ → ℝ := fun t => (x / 2) * Real.exp t
  have hφ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ t) (Ioi 0) t := fun t _ =>
    ((Real.hasDerivAt_exp t).const_mul (x / 2)).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi 0) := fun _ _ _ _ h =>
    Real.exp_injective (mul_left_cancel₀ (by positivity : x / 2 ≠ 0) h)
  have hφ_im : φ '' Ioi (0 : ℝ) = Ioi (x / 2) := by
    ext u; simp only [mem_image, mem_Ioi, φ]
    exact ⟨fun ⟨t, ht, h⟩ => by have := Real.one_lt_exp_iff.mpr ht; nlinarith, fun hu =>
      ⟨Real.log (u / (x / 2)), Real.log_pos ((one_lt_div (by positivity)).mpr hu), by
        rw [Real.exp_log (div_pos (by linarith) (by positivity))]; field_simp [hx.ne']⟩⟩
  have hpt : EqOn (fun t => |φ t| • (Real.exp (-φ t) * (φ t) ^ (ν - 1)))
      (fun t => (x / 2) ^ ν * (Real.exp (-x / 2 * Real.exp t) * Real.exp (ν * t))) (Ioi 0) := by
    intro t _
    have hφpos : 0 < φ t := mul_pos (by positivity) (Real.exp_pos t)
    dsimp only; rw [abs_of_pos hφpos, smul_eq_mul]
    have hpow : φ t * (φ t) ^ (ν - 1) = (x / 2) ^ ν * Real.exp (ν * t) := by
      calc φ t * (φ t) ^ (ν - 1) = (φ t) ^ (1 : ℝ) * (φ t) ^ (ν - 1) := by rw [Real.rpow_one]
        _ = (φ t) ^ ν := by rw [← Real.rpow_add hφpos]; congr 1; ring
        _ = (x / 2) ^ ν * (Real.exp t) ^ ν := Real.mul_rpow (by positivity) (Real.exp_pos t).le
        _ = (x / 2) ^ ν * Real.exp (ν * t) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, mul_comm t ν]
    have hneg : -φ t = -x / 2 * Real.exp t := by dsimp [φ]; ring
    rw [hneg]; linear_combination Real.exp (-x / 2 * Real.exp t) * hpow
  have hgam_sub : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (ν - 1)) (Ioi (x / 2)) :=
    (Real.GammaIntegral_convergent hν).mono_set (Ioi_subset_Ioi (by positivity))
  have hint_maj : IntegrableOn (fun t : ℝ => Real.exp (-x / 2 * Real.exp t) * Real.exp (ν * t)) (Ioi 0) := by
    have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hφ_deriv hφ_inj (fun u : ℝ => Real.exp (-u) * u ^ (ν - 1))).mp (by rwa [hφ_im])
    have h2 := (h1.congr_fun hpt measurableSet_Ioi).const_mul ((x / 2) ^ ν)⁻¹
    have hpos : (x / 2) ^ ν ≠ 0 := (Real.rpow_pos_of_pos (by positivity) ν).ne'
    exact IntegrableOn.congr_fun h2 (fun t _ => by field_simp [hpos]) measurableSet_Ioi
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hφ_deriv hφ_inj (fun u : ℝ => Real.exp (-u) * u ^ (ν - 1))
  rw [hφ_im, setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul] at hchg
  have hmono : (x / 2) ^ ν * ∫ t in Ioi (0 : ℝ), Real.exp (-x / 2 * Real.exp t) * Real.exp (ν * t) ≤
      Real.Gamma ν := by
    rw [← hchg, Real.Gamma_eq_integral hν]
    refine setIntegral_mono_set (Real.GammaIntegral_convergent hν) ?_
      (Filter.Eventually.of_forall fun u hu => lt_trans (by positivity) hu)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hu) _)
  have hK_le : besselK ν x ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-x / 2 * Real.exp t) * Real.exp (ν * t) := by
    refine setIntegral_mono_on (by simpa using besselK_pow_integrable hx ν 0) hint_maj
      measurableSet_Ioi fun t ht => ?_
    have hcosh : Real.exp t / 2 ≤ Real.cosh t := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
    have hnu : Real.cosh (ν * t) ≤ Real.exp (ν * t) := by
      rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (show -(ν * t) ≤ ν * t by nlinarith [show 0 < t from ht])]
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) hnu (Real.cosh_pos _).le (Real.exp_pos _).le
  have hdiv : (x / 2) ^ ν = x ^ ν / 2 ^ ν := Real.div_rpow hx.le zero_le_two ν
  have h2pos : 0 < (2 : ℝ) ^ ν := Real.rpow_pos_of_pos zero_lt_two ν
  have h1 := mul_le_mul_of_nonneg_left hK_le (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ x / 2) ν)
  rw [hdiv, div_mul_eq_mul_div, div_le_iff₀ h2pos] at h1
  exact h1.trans (by rw [← hdiv]; nlinarith [hmono, h2pos])

private lemma hasDerivAt_besselK_pow (ν : ℝ) (n : ℕ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt
      (fun x : ℝ => ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ n * Real.cosh (ν * t))
      (-(∫ t in Ioi (0 : ℝ), Real.exp (-x₀ * Real.cosh t) * (Real.cosh t) ^ (n + 1) * Real.cosh (ν * t))) x₀ := by
  let δ : ℝ := x₀ / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let F : ℝ → ℝ → ℝ := fun x t => Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ n * Real.cosh (ν * t)
  let F' : ℝ → ℝ → ℝ := fun x t => -(Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ (n + 1) * Real.cosh (ν * t))
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (μ := volume.restrict (Ioi 0)) (Metric.ball_mem_nhds x₀ hδ)
    (by filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hx₀] with x _
        exact (by fun_prop : Continuous (F x)).aestronglyMeasurable)
    (besselK_pow_integrable hx₀ ν n) ((by fun_prop : Continuous (F' x₀)).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ x hx
      have hx_ge : δ ≤ x := by
        have := abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hx)
        dsimp [δ] at *; linarith
      change |F' x t| ≤ _
      dsimp [F']; rw [abs_neg, abs_of_nonneg (by positivity)]
      have hexp : Real.exp (-x * Real.cosh t) ≤ Real.exp (-δ * Real.cosh t) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.cosh_pos t])
      gcongr)
    (besselK_pow_integrable hδ ν (n + 1))
    (Filter.Eventually.of_forall fun t x _ =>
      ((((hasDerivAt_id x).neg.mul_const (Real.cosh t)).exp.mul_const ((Real.cosh t) ^ n)).mul_const
        (Real.cosh (ν * t))).congr_deriv (by dsimp [F']; rw [pow_succ']; ring))).2
  refine hparam.congr_deriv ?_; dsimp [F']; rw [integral_neg]

private lemma besselK_deriv_props (ν : ℝ) :
    (∀ x > 0, DifferentiableAt ℝ (besselK ν) x) ∧
    (∀ x > 0, DifferentiableAt ℝ (deriv (besselK ν)) x) ∧
    (∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 1 ≤ x → -deriv (besselK ν) x ≤ Real.exp (-x / 2) * M) := by
  have hd1 (x : ℝ) (hx : 0 < x) :
      HasDerivAt (besselK ν)
        (-(∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ 1 * Real.cosh (ν * t))) x := by
    have hfun : (fun y : ℝ => ∫ t in Ioi (0 : ℝ),
        Real.exp (-y * Real.cosh t) * (Real.cosh t) ^ 0 * Real.cosh (ν * t)) = besselK ν :=
      funext fun y => by simp [besselK]
    rw [← hfun]; exact hasDerivAt_besselK_pow ν 0 hx
  have hcosh1 (t : ℝ) : 1 ≤ Real.cosh t := by
    rw [Real.cosh_eq]; linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
  refine ⟨fun x hx => (hd1 x hx).differentiableAt, fun x hx => ?_, ?_⟩
  · exact ((hasDerivAt_besselK_pow ν 1 hx).neg.congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_id).mem_nhds hx)
        fun y hy => (hd1 y hy).deriv)).differentiableAt
  · let M : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * Real.cosh t) * (Real.cosh t) ^ 1 * Real.cosh (ν * t)
    have hM_pos : 0 < M := by
      have hint := besselK_pow_integrable (by norm_num : (0 : ℝ) < 1 / 2) ν 1
      have h1 : besselK ν (1 / 2) ≤ M := setIntegral_mono_on
        (by simpa using besselK_pow_integrable (by norm_num : (0 : ℝ) < 1 / 2) ν 0) hint measurableSet_Ioi
        fun t _ => by rw [pow_one]; nlinarith [hcosh1 t, mul_pos (Real.exp_pos (-(1 / 2 : ℝ) * Real.cosh t)) (Real.cosh_pos (ν * t))]
      exact (besselK_pos ν (by norm_num)).trans_le h1
    refine ⟨M, hM_pos, fun x hx => ?_⟩
    rw [(hd1 x (by linarith)).deriv, neg_neg]
    calc
      (∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * (Real.cosh t) ^ 1 * Real.cosh (ν * t))
          ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-x / 2) *
              (Real.exp (-(1 / 2 : ℝ) * Real.cosh t) * (Real.cosh t) ^ 1 * Real.cosh (ν * t)) :=
            setIntegral_mono_on (besselK_pow_integrable (by linarith) ν 1)
              ((besselK_pow_integrable (by norm_num : (0 : ℝ) < 1 / 2) ν 1).const_mul _)
              measurableSet_Ioi fun t _ => by
                have hexp : Real.exp (-x * Real.cosh t) ≤
                    Real.exp (-x / 2) * Real.exp (-(1 / 2 : ℝ) * Real.cosh t) := by
                  rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hcosh1 t])
                have hnn : 0 ≤ (Real.cosh t) ^ 1 * Real.cosh (ν * t) := by positivity
                nlinarith
      _ = Real.exp (-x / 2) * M := integral_const_mul _ _

private lemma bessel_ode_no_pos_inc {ν : ℝ} {f : ℝ → ℝ}
    (hf1 : ∀ t > 0, DifferentiableAt ℝ f t) (hf2 : ∀ t > 0, DifferentiableAt ℝ (deriv f) t)
    (hode : ∀ t > 0, t ^ 2 * deriv (deriv f) t + t * deriv f t - (t ^ 2 + ν ^ 2) * f t = 0)
    (hL2 : IntegrableOn (fun t : ℝ => f t ^ 2 / t) (Ioi 1))
    {t₁ : ℝ} (ht₁ : 1 ≤ t₁) (hfpos : 0 < f t₁) (hdnn : 0 ≤ deriv f t₁) : False := by
  let g : ℝ → ℝ := fun t => t * deriv f t
  have hg_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt g ((t ^ 2 + ν ^ 2) / t * f t) t :=
    ((hasDerivAt_id t).mul (hf2 t ht).hasDerivAt).congr_deriv (by
      have := hode t ht; dsimp only [id_eq]; field_simp [ht.ne']; linarith)
  have hge : ∀ T ≥ t₁, f t₁ ≤ f T := by
    intro T hT; by_contra hlt; push Not at hlt
    let c₀ : ℝ := max (f T) (f t₁ / 2)
    have hc₀_pos : 0 < c₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hc₀_lt : c₀ < f t₁ := max_lt hlt (by linarith)
    let A : Set ℝ := Icc t₁ T ∩ f ⁻¹' Iic c₀
    have hA_ne : A.Nonempty := ⟨T, ⟨hT, le_rfl⟩, le_max_left _ _⟩
    have hA_closed : IsClosed A :=
      ContinuousOn.preimage_isClosed_of_isClosed
        (fun s hs => (hf1 s (by linarith [hs.1])).continuousAt.continuousWithinAt)
        isClosed_Icc isClosed_Iic
    let t₂ : ℝ := sInf A
    have ht₂_mem : t₂ ∈ A := hA_closed.csInf_mem hA_ne ⟨t₁, fun s hs => hs.1.1⟩
    have ht₁_lt : t₁ < t₂ := lt_of_le_of_ne ht₂_mem.1.1
      (fun h => by rw [← h] at ht₂_mem; linarith [show f t₁ ≤ c₀ from ht₂_mem.2])
    have hg_mono : StrictMonoOn g (Icc t₁ t₂) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hg_deriv s (by linarith [hs.1])).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        have hfs : c₀ < f s := by
          by_contra hle; push Not at hle
          exact not_lt_of_ge (csInf_le (s := A) ⟨t₁, fun r hr => hr.1.1⟩ ⟨⟨hs.1.le, hs.2.le.trans ht₂_mem.1.2⟩, hle⟩) hs.2
        rw [(hg_deriv s (by linarith [hs.1])).deriv]
        have hs_pos : 0 < s := by linarith [hs.1]
        exact mul_pos (by positivity) (hc₀_pos.trans hfs))
    obtain ⟨ξ, hξ, hce⟩ := exists_deriv_eq_slope f ht₁_lt
      (fun s hs => (hf1 s (by linarith [hs.1])).continuousAt.continuousWithinAt)
      (fun s hs => (hf1 s (by linarith [hs.1])).differentiableWithinAt)
    have hg_gt : g t₁ < g ξ := hg_mono ⟨le_rfl, ht₁_lt.le⟩ ⟨hξ.1.le, hξ.2.le⟩ hξ.1
    have hξ_pos : 0 < ξ := by linarith [hξ.1]
    have hd_pos : 0 < deriv f ξ := pos_of_mul_pos_right (by dsimp [g] at hg_gt; nlinarith) hξ_pos.le
    rw [hce, div_pos_iff_of_pos_right (sub_pos.mpr ht₁_lt)] at hd_pos
    linarith [show f t₂ ≤ c₀ from ht₂_mem.2]
  have hsub : IntegrableOn (fun t : ℝ => f t₁ ^ 2 / t) (Ioi t₁) := by
    refine (hL2.mono_set (Ioi_subset_Ioi ht₁)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := by linarith [show t₁ < t from ht]
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by nlinarith [hge t (le_of_lt ht)]) htpos.le
  have hinv : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioi t₁) :=
    IntegrableOn.congr_fun (hsub.const_mul (f t₁ ^ 2)⁻¹) (fun t _ => by
      rw [Real.rpow_neg_one]; field_simp [pow_ne_zero 2 hfpos.ne']) measurableSet_Ioi
  exact absurd ((integrableOn_Ioi_rpow_iff (by linarith : 0 < t₁)).mp hinv) (by norm_num)

private lemma bessel_ode_no_pos_wronskian {ν : ℝ} {g : ℝ → ℝ}
    (hg1 : ∀ t > 0, DifferentiableAt ℝ g t) (hg2 : ∀ t > 0, DifferentiableAt ℝ (deriv g) t)
    (hgode : ∀ t > 0, t ^ 2 * deriv (deriv g) t + t * deriv g t - (t ^ 2 + ν ^ 2) * g t = 0)
    (hgL2 : IntegrableOn (fun t : ℝ => g t ^ 2 / t) (Ioi 1))
    {C : ℝ} (hCpos : 0 < C)
    (hgW : ∀ t > 0, t * (deriv g t * besselK ν t - g t * deriv (besselK ν) t) = C) : False := by
  obtain ⟨hK1, _, M, hM_pos, hK'_bd⟩ := besselK_deriv_props ν
  let q : ℝ → ℝ := fun t => g t / besselK ν t
  have hq_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt q (C / (t * (besselK ν t) ^ 2)) t :=
    ((hg1 t ht).hasDerivAt.div (hK1 t ht).hasDerivAt (besselK_pos ν ht).ne').congr_deriv (by
      have := hgW t ht; field_simp [ht.ne', (besselK_pos ν ht).ne']; linarith)
  let c₀ : ℝ := C / (besselK ν (1 / 2)) ^ 2
  have hc₀_pos : 0 < c₀ := div_pos hCpos (sq_pos_of_pos (besselK_pos ν (by norm_num)))
  have hq_slope (t : ℝ) (ht : 1 ≤ t) : c₀ ≤ deriv q t := by
    rw [(hq_deriv t (by linarith)).deriv]
    have hsq : (besselK ν t) ^ 2 ≤ Real.exp (-t) * (besselK ν (1 / 2)) ^ 2 := by
      calc (besselK ν t) ^ 2 ≤ (Real.exp (-t / 2) * besselK ν (1 / 2)) ^ 2 :=
            pow_le_pow_left₀ (besselK_pos ν (by linarith)).le (besselK_le_exp_mul ν ht) 2
        _ = Real.exp (-t) * (besselK ν (1 / 2)) ^ 2 := by
            rw [mul_pow, pow_two, ← Real.exp_add]; congr 2; ring
    have hte : t * Real.exp (-t) ≤ 1 := by
      have h1 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-t)]
    have hden : t * (besselK ν t) ^ 2 ≤ (besselK ν (1 / 2)) ^ 2 := by
      calc t * (besselK ν t) ^ 2 ≤ (t * Real.exp (-t)) * (besselK ν (1 / 2)) ^ 2 := by nlinarith
        _ ≤ 1 * (besselK ν (1 / 2)) ^ 2 := mul_le_mul_of_nonneg_right hte (sq_nonneg _)
        _ = (besselK ν (1 / 2)) ^ 2 := one_mul _
    exact div_le_div_of_nonneg_left hCpos.le
      (mul_pos (by linarith) (sq_pos_of_pos (besselK_pos ν (by linarith)))) hden
  let T₁ : ℝ := max 1 (1 + (|q 1| + 1) / c₀)
  have hT₁_ge1 : 1 ≤ T₁ := le_max_left _ _
  have hg_pos (t : ℝ) (ht : T₁ ≤ t) : 0 < g t := by
    have hqt : 0 < q t := by
      have hlb : q 1 + c₀ * (t - 1) ≤ q t := by
        rcases eq_or_lt_of_le (hT₁_ge1.trans ht) with rfl | hlt
        · simp
        · obtain ⟨ξ, hξ, hce⟩ := exists_deriv_eq_slope q hlt
            (fun r hr => (hq_deriv r (by linarith [hr.1])).continuousAt.continuousWithinAt)
            (fun r hr => (hq_deriv r (by linarith [hr.1])).differentiableAt.differentiableWithinAt)
          have hle := hq_slope ξ hξ.1.le
          rw [hce, le_div_iff₀ (sub_pos.mpr hlt)] at hle; linarith
      have h2 : (|q 1| + 1) / c₀ ≤ t - 1 := by linarith [le_max_right (1 : ℝ) (1 + (|q 1| + 1) / c₀)]
      have h3 : |q 1| + 1 ≤ c₀ * (t - 1) := by
        have := mul_le_mul_of_nonneg_left h2 hc₀_pos.le; rwa [mul_div_cancel₀ _ hc₀_pos.ne'] at this
      linarith [neg_abs_le (q 1)]
    simpa [q, div_mul_cancel₀ _ (besselK_pos ν (by linarith : 0 < t)).ne'] using
      mul_pos hqt (besselK_pos ν (by linarith : 0 < t))
  have hg'_neg (t : ℝ) (ht : T₁ ≤ t) : deriv g t < 0 := by
    by_contra hnn; push Not at hnn
    exact bessel_ode_no_pos_inc hg1 hg2 hgode hgL2 (hT₁_ge1.trans ht) (hg_pos t ht) hnn
  have hg_le (t : ℝ) (ht : T₁ ≤ t) : g t ≤ g T₁ := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · obtain ⟨ξ, hξ, hce⟩ := exists_deriv_eq_slope g hlt
        (fun r hr => (hg1 r (by linarith [hr.1])).continuousAt.continuousWithinAt)
        (fun r hr => (hg1 r (by linarith [hr.1])).differentiableWithinAt)
      have hlt0 := hg'_neg ξ hξ.1.le
      rw [hce, div_lt_iff₀ (sub_pos.mpr hlt)] at hlt0; linarith
  have hC_le (t : ℝ) (ht : T₁ ≤ t) : C ≤ g T₁ * (t * Real.exp (-t / 2) * M) := by
    have hWt := hgW t (by linarith)
    have h1 : t * deriv g t * besselK ν t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (hg'_neg t ht).le)
        (besselK_pos ν (by linarith)).le
    have h3 : 0 ≤ -deriv (besselK ν) t := by
      nlinarith [hWt, h1, mul_pos (show 0 < t by linarith) (hg_pos t ht)]
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul (hg_le t ht) (hK'_bd t (hT₁_ge1.trans ht)) h3
      (by linarith [hg_pos T₁ le_rfl])) (show 0 ≤ t by linarith)
    linarith
  have htend : Tendsto (fun t : ℝ => g T₁ * (t * Real.exp (-t / 2) * M)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t * Real.exp (-t / 2)) atTop (𝓝 0) := by
      have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).const_mul (2 : ℝ)
      simp only [mul_zero] at h
      exact h.congr fun t => by simp [pow_one]; ring_nf
    simpa using (h1.mul_const M).const_mul (g T₁)
  linarith [ge_of_tendsto htend (eventually_atTop.mpr ⟨T₁, hC_le⟩)]

/-- **Uniqueness of `L²` solutions of the modified Bessel ODE**: every `C²` solution on `(0, ∞)`
with `∫_1^∞ f(t)² / t dt < ∞` is a constant scalar multiple of `besselK ν`. -/
theorem bessel_ode_L2_unique {ν : ℝ} {f : ℝ → ℝ}
    (hf1 : ∀ t > 0, DifferentiableAt ℝ f t) (hf2 : ∀ t > 0, DifferentiableAt ℝ (deriv f) t)
    (hode : ∀ t > 0, t ^ 2 * deriv (deriv f) t + t * deriv f t - (t ^ 2 + ν ^ 2) * f t = 0)
    (hL2 : IntegrableOn (fun t : ℝ => f t ^ 2 / t) (Ioi 1)) :
    ∃ c : ℝ, ∀ t > 0, f t = c * besselK ν t := by
  obtain ⟨hK1, hK2, _⟩ := besselK_deriv_props ν
  let W : ℝ → ℝ := fun t => t * (deriv f t * besselK ν t - f t * deriv (besselK ν) t)
  have hW_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt W 0 t :=
    ((hasDerivAt_id t).mul (((hf2 t ht).hasDerivAt.mul (hK1 t ht).hasDerivAt).sub
      ((hf1 t ht).hasDerivAt.mul (hK2 t ht).hasDerivAt))).congr_deriv (by
      dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]
      apply mul_left_cancel₀ ht.ne'
      linear_combination besselK ν t * hode t ht - f t * besselK_ode ν ht)
  have hconst_of_zero {h : ℝ → ℝ} (hh : ∀ s > 0, HasDerivAt h 0 s) {t : ℝ} (ht : 0 < t) :
      h t = h 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne (show t ≠ 1 by rintro rfl; exact hne rfl) with hlt | hgt
    · obtain ⟨ξ, hξ, hce⟩ := exists_deriv_eq_slope h hlt
        (fun s hs => (hh s (by linarith [hs.1])).continuousAt.continuousWithinAt)
        (fun s hs => (hh s (by linarith [hs.1])).differentiableAt.differentiableWithinAt)
      rw [(hh ξ (by linarith [hξ.1])).deriv] at hce
      exact hne (sub_eq_zero.mp ((div_eq_zero_iff.mp hce.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))).symm
    · obtain ⟨ξ, hξ, hce⟩ := exists_deriv_eq_slope h hgt
        (fun s hs => (hh s (by linarith [hs.1])).continuousAt.continuousWithinAt)
        (fun s hs => (hh s (by linarith [hs.1])).differentiableAt.differentiableWithinAt)
      rw [(hh ξ (by linarith [hξ.1])).deriv] at hce
      exact hne (sub_eq_zero.mp ((div_eq_zero_iff.mp hce.symm).resolve_right (sub_ne_zero.mpr hgt.ne')))
  have hW_const (t : ℝ) (ht : 0 < t) : W t = W 1 := hconst_of_zero hW_deriv ht
  have hW1_zero : W 1 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdn : deriv (fun s => -f s) = fun s => -deriv f s := funext fun _ => deriv.neg
      exact bessel_ode_no_pos_wronskian (ν := ν) (g := fun s => -f s) (C := -W 1)
        (fun t ht => (hf1 t ht).neg) (fun t ht => by rw [hdn]; exact (hf2 t ht).neg)
        (fun t ht => by
          rw [hdn, show deriv (fun s => -deriv f s) t = -deriv (deriv f) t from deriv.neg]
          linarith [hode t ht])
        (by simpa [neg_sq] using hL2) (by linarith)
        (fun t ht => by rw [hdn]; dsimp [W] at hW_const ⊢; linarith [hW_const t ht])
    · exact bessel_ode_no_pos_wronskian (ν := ν) hf1 hf2 hode hL2 hgt hW_const
  have hq_deriv (s : ℝ) (hs : 0 < s) : HasDerivAt (fun t => f t / besselK ν t) 0 s :=
    ((hf1 s hs).hasDerivAt.div (hK1 s hs).hasDerivAt (besselK_pos ν hs).ne').congr_deriv (by
      have hnum : deriv f s * besselK ν s - f s * deriv (besselK ν) s = 0 :=
        mul_left_cancel₀ hs.ne' (by simpa [W] using (hW_const s hs).trans hW1_zero)
      rw [hnum, zero_div])
  exact ⟨f 1 / besselK ν 1, fun t ht => (div_eq_iff (besselK_pos ν ht).ne').mp (hconst_of_zero hq_deriv ht)⟩

/-- Complex-valued uniqueness of `L²` modified Bessel solutions. -/
theorem bessel_ode_L2_unique_complex {ν : ℝ} {f : ℝ → ℂ}
    (hf1 : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t)
    (hf2 : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (deriv f) t)
    (hode : ∀ t : ℝ, 0 < t → (t : ℂ) ^ 2 * deriv (deriv f) t + (t : ℂ) * deriv f t -
      ((t ^ 2 + ν ^ 2 : ℝ) : ℂ) * f t = 0)
    (hL2 : IntegrableOn (fun t : ℝ => ‖f t‖ ^ 2 / t) (Ioi 1)) :
    ∃ c : ℂ, ∀ t : ℝ, 0 < t → f t = c * (besselK ν t : ℂ) := by
  have hd_re (g : ℝ → ℂ) (t : ℝ) (hg : DifferentiableAt ℝ g t) :
      HasDerivAt (fun s => (g s).re) (deriv g t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt
  have hd_im (g : ℝ → ℂ) (t : ℝ) (hg : DifferentiableAt ℝ g t) :
      HasDerivAt (fun s => (g s).im) (deriv g t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt
  have hd2_re (t : ℝ) (ht : 0 < t) : HasDerivAt (deriv (fun s => (f s).re)) (deriv (deriv f) t).re t :=
    (hd_re (deriv f) t (hf2 t ht)).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_id).mem_nhds ht)
        fun s hs => (hd_re f s (hf1 s hs)).deriv)
  have hd2_im (t : ℝ) (ht : 0 < t) : HasDerivAt (deriv (fun s => (f s).im)) (deriv (deriv f) t).im t :=
    (hd_im (deriv f) t (hf2 t ht)).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_id).mem_nhds ht)
        fun s hs => (hd_im f s (hf1 s hs)).deriv)
  obtain ⟨cR, hcR⟩ := bessel_ode_L2_unique (ν := ν) (f := fun t => (f t).re)
    (fun t ht => (hd_re f t (hf1 t ht)).differentiableAt) (fun t ht => (hd2_re t ht).differentiableAt)
    (fun t ht => by
      have h := congrArg Complex.re (hode t ht)
      rw [(hd_re f t (hf1 t ht)).deriv, (hd2_re t ht).deriv]; simpa [pow_two] using h)
    (hL2.mono' (ContinuousOn.aestronglyMeasurable (fun t ht =>
      (((hd_re f t (hf1 t (by linarith [show 1 < t from ht]))).continuousAt.pow 2).div
        continuousAt_id (show t ≠ 0 by linarith [show 1 < t from ht])).continuousWithinAt) measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := by linarith [show 1 < t from ht]
          rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) ht0.le)]
          exact div_le_div_of_nonneg_right
            (sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using Complex.abs_re_le_norm (f t)))
            ht0.le))
  obtain ⟨cI, hcI⟩ := bessel_ode_L2_unique (ν := ν) (f := fun t => (f t).im)
    (fun t ht => (hd_im f t (hf1 t ht)).differentiableAt) (fun t ht => (hd2_im t ht).differentiableAt)
    (fun t ht => by
      have h := congrArg Complex.im (hode t ht)
      rw [(hd_im f t (hf1 t ht)).deriv, (hd2_im t ht).deriv]; simpa [pow_two] using h)
    (hL2.mono' (ContinuousOn.aestronglyMeasurable (fun t ht =>
      (((hd_im f t (hf1 t (by linarith [show 1 < t from ht]))).continuousAt.pow 2).div
        continuousAt_id (show t ≠ 0 by linarith [show 1 < t from ht])).continuousWithinAt) measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := by linarith [show 1 < t from ht]
          rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) ht0.le)]
          exact div_le_div_of_nonneg_right
            (sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using Complex.abs_im_le_norm (f t)))
            ht0.le))
  exact ⟨⟨cR, cI⟩, fun t ht => Complex.ext (by simp [hcR t ht]) (by simp [hcI t ht])⟩

/-- Positivity of the unfolded Bessel–Poincaré integral
`∫_0^∞ y^{s₁ - 1/2} exp(-2π α y) K_{s₁ - 1/2}(2π α y) dy > 0` for `α > 0` and `s₁ > 1/2`. -/
theorem integral_besselK_pairing_pos {α s₁ : ℝ} (hα : 0 < α) (hs₁ : 1 / 2 < s₁) :
    0 < ∫ y in Ioi (0 : ℝ),
      y ^ (s₁ - 1 / 2) * Real.exp (-2 * Real.pi * α * y) * besselK (s₁ - 1 / 2) (2 * Real.pi * α * y) := by
  let ν : ℝ := s₁ - 1 / 2
  have hν : 0 < ν := by dsimp [ν]; linarith
  let c : ℝ := 2 * Real.pi * α
  have hc : 0 < c := by positivity
  let g : ℝ → ℝ := fun y => y ^ ν * Real.exp (-c * y) * besselK ν (c * y)
  have hg_eq : g = fun y => y ^ (s₁ - 1 / 2) * Real.exp (-2 * Real.pi * α * y) *
      besselK (s₁ - 1 / 2) (2 * Real.pi * α * y) := by
    ext y; dsimp [g, ν, c]; congr 2; ring_nf
  rw [← hg_eq]
  have hcont : ContinuousOn g (Ioi 0) := fun y hy =>
    (((ContinuousAt.rpow_const continuousAt_id (Or.inl (show 0 < y from hy).ne')).mul (by fun_prop)).mul
      (((besselK_deriv_props ν).1 (c * y) (mul_pos hc hy)).continuousAt.comp
        (continuousAt_id.const_mul c))).continuousWithinAt
  have hint : IntegrableOn g (Ioi 0) := by
    let B : ℝ := (2 / c) ^ ν * Real.Gamma ν
    refine ((integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0).const_mul B).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    have hKpos : 0 < besselK ν (c * y) := besselK_pos ν (mul_pos hc hy')
    rw [Real.norm_of_nonneg (by dsimp [g]; positivity)]
    have hbd := besselK_mul_rpow_le hν (mul_pos hc hy')
    rw [Real.mul_rpow hc.le hy'.le, mul_assoc] at hbd
    have h1 : y ^ ν * besselK ν (c * y) ≤ B := by
      calc y ^ ν * besselK ν (c * y) ≤ (2 ^ ν * Real.Gamma ν) / c ^ ν :=
            (le_div_iff₀' (Real.rpow_pos_of_pos hc ν)).mpr hbd
        _ = B := by dsimp [B]; rw [mul_div_right_comm, ← Real.div_rpow zero_le_two hc.le ν]
    dsimp [g]; nlinarith [Real.exp_pos (-c * y)]
  have hK_anti : ∀ y ∈ Ioc (1 : ℝ) 2, besselK ν (c * 2) ≤ besselK ν (c * y) := fun y hy =>
    setIntegral_mono_on (by simpa using besselK_pow_integrable (by positivity) ν 0)
      (by simpa using besselK_pow_integrable (mul_pos hc (by linarith [hy.1])) ν 0)
      measurableSet_Ioi fun t _ => mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [mul_pos hc (Real.cosh_pos t), hy.2])) (Real.cosh_pos _).le
  have h1 : ∫ _y in Ioc (1 : ℝ) 2, Real.exp (-c * 2) * besselK ν (c * 2) ≤ ∫ y in Ioc (1 : ℝ) 2, g y :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint.mono_set fun _ hy => lt_trans zero_lt_one hy.1) measurableSet_Ioc fun y hy => by
        dsimp [g]
        have hypos : 0 < y := by linarith [hy.1]
        have hpow : 1 ≤ y ^ ν := Real.one_le_rpow hy.1.le hν.le
        have hexp : Real.exp (-c * 2) ≤ Real.exp (-c * y) := Real.exp_le_exp.mpr (by nlinarith [hy.2])
        have h12 := mul_le_mul hexp (hK_anti y hy) (besselK_pos ν (by positivity)).le (Real.exp_pos _).le
        nlinarith [mul_pos (Real.exp_pos (-c * y)) (besselK_pos ν (mul_pos hc hypos))]
  have h2 : ∫ y in Ioc (1 : ℝ) 2, g y ≤ ∫ y in Ioi (0 : ℝ), g y :=
    setIntegral_mono_set hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          dsimp [g]; exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hy) _) (Real.exp_pos _).le)
            (besselK_pos ν (mul_pos hc hy)).le)
      (Filter.Eventually.of_forall fun _ hy => lt_trans zero_lt_one hy.1)
  have hconst : (∫ _y in Ioc (1 : ℝ) 2, Real.exp (-c * 2) * besselK ν (c * 2)) =
      Real.exp (-c * 2) * besselK ν (c * 2) := by simp; norm_num
  rw [hconst] at h1
  exact (mul_pos (Real.exp_pos _) (besselK_pos ν (by positivity))).trans_le (h1.trans h2)

/-- Nonvanishing of the unfolded Fourier–Bessel pairing for any nonzero `L²` modified Bessel mode. -/
theorem bessel_pairing_ne_zero {α s₁ : ℝ} (hα : 0 < α) (hs₁ : 1 / 2 < s₁) {f : ℝ → ℂ}
    (hf1 : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t)
    (hf2 : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (deriv f) t)
    (hode : ∀ t : ℝ, 0 < t → (t : ℂ) ^ 2 * deriv (deriv f) t + (t : ℂ) * deriv f t -
      ((t ^ 2 + (s₁ - 1 / 2) ^ 2 : ℝ) : ℂ) * f t = 0)
    (hL2 : IntegrableOn (fun t : ℝ => ‖f t‖ ^ 2 / t) (Ioi 1))
    (hne : ∃ t : ℝ, 0 < t ∧ f t ≠ 0) :
    (∫ y in Ioi (0 : ℝ),
      ((y ^ (s₁ - 1 / 2) * Real.exp (-2 * Real.pi * α * y) : ℝ) : ℂ) * f (2 * Real.pi * α * y)) ≠ 0 := by
  obtain ⟨c, hc⟩ := bessel_ode_L2_unique_complex hf1 hf2 hode hL2
  have hc_ne : c ≠ 0 := by rcases hne with ⟨t, ht, hft⟩; rintro rfl; simp [hc t ht] at hft
  have hpt : EqOn
      (fun y : ℝ => ((y ^ (s₁ - 1 / 2) * Real.exp (-2 * Real.pi * α * y) : ℝ) : ℂ) *
        f (2 * Real.pi * α * y))
      (fun y : ℝ => c * (((y ^ (s₁ - 1 / 2) * Real.exp (-2 * Real.pi * α * y) *
        besselK (s₁ - 1 / 2) (2 * Real.pi * α * y) : ℝ) : ℂ))) (Ioi 0) := fun y hy => by
    dsimp only
    rw [hc (2 * Real.pi * α * y) (mul_pos (by positivity) hy)]; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  have hofR : (∫ y in Ioi (0 : ℝ),
      ((y ^ (s₁ - 1 / 2) * Real.exp (-2 * Real.pi * α * y) *
        besselK (s₁ - 1 / 2) (2 * Real.pi * α * y) : ℝ) : ℂ)) =
      ((∫ y in Ioi (0 : ℝ),
        y ^ (s₁ - 1 / 2) * Real.exp (-2 * Real.pi * α * y) *
          besselK (s₁ - 1 / 2) (2 * Real.pi * α * y) : ℝ) : ℂ) := integral_ofReal
  rw [hofR]
  exact mul_ne_zero hc_ne (Complex.ofReal_ne_zero.mpr (integral_besselK_pairing_pos hα hs₁).ne')

/-- For 0 < λ < 3/16, resolvent orthogonality contradicts the nonvanishing
of the unfolded pairing for a nonzero Fourier mode. -/
theorem selberg_no_exceptional_eigenfunction_below_3_16 {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N m : ℕ) [NeZero N] (hm : 1 ≤ m)
    (M : H →L[ℂ] H)
    (hM_herm : ∀ x y : H, ⟪x, M y⟫_ℂ = ⟪M x, y⟫_ℂ)
    (hM_nn : ∀ x : H, 0 ≤ (⟪x, M x⟫_ℂ).re)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 3 / 16)
    (hray : ∀ x : H, (1 + lam) * (⟪x, M x⟫_ℂ).re ≤ ‖x‖ ^ 2)
    (F : ℂ → H) (hF : DifferentiableOn ℂ F {w : ℂ | 0 < w.re})
    (L : ℂ → (H →L[ℂ] ℂ)) (hL : DifferentiableOn ℂ L {w : ℂ | 0 < w.re})
    (hreal : ∀ s : ℝ, 0 < s → ∀ v : H, L (s : ℂ) v = ⟪F (s : ℂ), v⟫_ℂ)
    (hpoinc : ∀ w : ℂ, 1 < w.re → ∃ P : H,
      (1 - (1 + w * (1 - w)) • M) P = (((4 * Real.pi * ((m : ℝ) / N) : ℝ) : ℂ) * w) • F w ∧
      L w P = selbergPoincareZeta N m w)
    (u : H) (hu : ‖u‖ ^ 2 ≤ (1 + lam) * (⟪u, M u⟫_ℂ).re)
    (f : ℝ → ℂ)
    (hf1 : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t)
    (hf2 : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (deriv f) t)
    (hode : ∀ t : ℝ, 0 < t → (t : ℂ) ^ 2 * deriv (deriv f) t + (t : ℂ) * deriv f t -
      ((t ^ 2 + (Real.sqrt (1 / 4 - lam)) ^ 2 : ℝ) : ℂ) * f t = 0)
    (hL2 : IntegrableOn (fun t : ℝ => ‖f t‖ ^ 2 / t) (Ioi 1))
    (hne : ∃ t : ℝ, 0 < t ∧ f t ≠ 0)
    (hunfold : L ((1 / 2 + Real.sqrt (1 / 4 - lam) : ℝ) : ℂ) u =
      (N : ℂ) * ∫ y in Ioi (0 : ℝ),
        ((y ^ (Real.sqrt (1 / 4 - lam)) * Real.exp (-2 * Real.pi * ((m : ℝ) / N) * y) : ℝ) : ℂ) *
          f (2 * Real.pi * ((m : ℝ) / N) * y)) :
    False := by
  have horth := selberg_resolvent_orthogonality N m hm M hM_herm hM_nn hlam0 hlam1 hray F hF L hL
    hreal hpoinc u hu
  rw [hunfold] at horth
  have hα : 0 < (m : ℝ) / N := div_pos (by exact_mod_cast hm) (Nat.cast_pos.mpr (NeZero.pos N))
  have hs₁ : 1 / 2 < 1 / 2 + Real.sqrt (1 / 4 - lam) := by
    linarith [(selberg_spectral_param hlam0 hlam1).1]
  have hne_int := bessel_pairing_ne_zero hα hs₁ hf1 hf2
    (by simpa [add_sub_cancel_left] using hode) hL2 hne
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
    (by simpa [add_sub_cancel_left] using hne_int) horth

end

end Kontorovich.ApollonianLocalGlobal
