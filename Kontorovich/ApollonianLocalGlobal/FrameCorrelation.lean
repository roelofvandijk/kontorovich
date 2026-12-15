module

public import Kontorovich.ApollonianLocalGlobal.Conductor
public import Kontorovich.ApollonianLocalGlobal.Ellipticity
public import Kontorovich.ApollonianLocalGlobal.FrameSums
public import Kontorovich.ApollonianLocalGlobal.OddComposite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! BK (5.30)–(5.31) in the normalization of the frame sums.
The prime-factor loss follows the small/large prime argument of
TauCeti.NumberTheory.PrimeFactors.Bounds, without the Mertens dependency. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset Filter

def framePhase (q : ℕ) (v : Quad) (n m : ZMod q) : PhaseData q :=
  ⟨(form v).a, (form v).b / 2, (form v).c, n, m⟩

theorem framePhase_data (s : Seed) (w : List (Fin 4)) (σ : Equiv.Perm (Fin 4))
    (q : ℕ) (n m : ZMod q) :
    let v := frame s w σ
    let f := framePhase q v n m
    Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1 ∧ f.det = v 0 ^ 2 := by
  intro v f
  obtain ⟨B,hB,hp⟩ := frame_form_primitive s w σ
  have hd := form_discrim v
  have hv : descartes v = 0 := frame_cone s w σ
  change (form v).b = 2*B at hB
  have hb : (form v).b / 2 = B := by omega
  simp only [f,framePhase,PhaseData.det,hb]
  refine ⟨hp,?_⟩
  rw [hv, TauCeti.BinaryQuadraticForm.discrim_def,hB] at hd
  unfold discrim at hd
  nlinarith only [hd]

theorem prime_factor_loss (D ε : ℝ) (hd : 1 ≤ D) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℕ, c ≠ 0 →
      D ^ c.primeFactors.card ≤ C * (c:ℝ)^ε := by
  obtain ⟨L,hL⟩ := exists_nat_gt (D^(1/ε))
  refine ⟨D^L, pow_pos (zero_lt_one.trans_le hd) _, ?_⟩
  intro c hc
  let S := c.primeFactors
  have hcount : (S.filter (· < L)).card ≤ L := by
    simpa using Finset.card_le_card (show S.filter (· < L) ⊆ range L from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)
  have hc' : (∏ p ∈ S, (p:ℝ)) ≤ c := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) c.prod_primeFactors_dvd)
  calc
    _ = ∏ _p ∈ S, D := (prod_const D).symm
    _ ≤ ∏ p ∈ S, (if p < L then D else 1) * (p:ℝ)^ε := by
      apply prod_le_prod₀ (fun _ _ => zero_le_one.trans hd)
      intro p hp
      have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      split
      · exact le_mul_of_one_le_right (zero_le_one.trans hd) (Real.one_le_rpow hp1 he.le)
      · rename_i h
        rw [one_mul]
        have hl : (L:ℝ) ≤ p := by exact_mod_cast le_of_not_gt h
        have hle := Real.rpow_le_rpow (by positivity) (hL.le.trans hl) he.le
        rwa [← Real.rpow_mul (by linarith : 0 ≤ D), one_div, inv_mul_cancel₀ he.ne', Real.rpow_one] at hle
    _ = D^(S.filter (· < L)).card * (∏ p ∈ S, (p:ℝ))^ε := by
      rw [prod_mul_distrib, ← prod_filter, prod_const, Real.finsetProd_rpow]
      exact fun _ _ => Nat.cast_nonneg _
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hd hcount)
      (Real.rpow_le_rpow (by positivity) hc' he.le) (by positivity) (by positivity)

/-- BK Lemma 5.7 for all frame pairs and denominators, in fourth
powers with a subpower loss for the composite modulus. Here q denotes
the reduced denominator, c the outer denominator. -/
theorem frame_correlation_fourth (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Seed) (w w' : List (Fin 4))
      (σ σ' : Equiv.Perm (Fin 4)) (q c : ℕ) [NeZero q] [NeZero c] (h : q ∣ c)
      (u : (ZMod q)ˣ) (n m n' m' : ZMod q),
      let v := frame s w σ
      let v' := frame s w' σ'
      let a := v' 0 - v 0
      let f := framePhase q v n m
      let g := framePhase q v' n' m'
      (q:ℝ)^8 * ‖pairedAt h f g u a‖^4 ≤ C * (c:ℝ)^ε * (c:ℝ)^3 *
        (Nat.gcd c a.natAbs : ℝ) *
        (Int.gcd (q:ℤ) (v 0 ^ 2) : ℝ)^2 * (Int.gcd (q:ℤ) (v' 0 ^ 2) : ℝ)^2 := by
  obtain ⟨A,hA,hbound⟩ := prime_factor_loss 16 ε (by norm_num) hε
  refine ⟨4096*A, by positivity, ?_⟩
  intro s w w' σ σ' q c _ _ h u n m n' m' v v' a f g
  obtain ⟨hf,df⟩ := framePhase_data s w σ q n m
  obtain ⟨hg,dg⟩ := framePhase_data s w' σ' q n' m'
  have hL : pairedCRTLoss c ≤ 4096 * A * (c:ℝ)^ε := by
    unfold pairedCRTLoss
    rw [mul_assoc]
    exact mul_le_mul (by split <;> norm_num) (hbound c (NeZero.ne _))
      (by positivity) (by norm_num)
  have he (z : PhaseData q) : z.amplitude^4 =
      (Int.gcd (q:ℤ) z.det : ℝ)^2 / (q:ℝ)^4 := by
    rw [PhaseData.amplitude, div_pow, show (4:ℕ) = 2*2 by decide,
      pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)]
  have hs := pairedAt_composite h f g hf hg u a
  change f.det = v 0 ^ 2 at df
  change g.det = v' 0 ^ 2 at dg
  rw [mul_pow, he, he, df, dg] at hs
  have hq : (q:ℝ) ≠ 0 := NeZero.natCast_ne q ℝ
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (q:ℝ)^8)).trans ?_
  calc
    _ = pairedCRTLoss c * (c:ℝ)^3 * (Nat.gcd c a.natAbs : ℝ) *
        (Int.gcd (q:ℤ) (v 0 ^ 2) : ℝ)^2 * (Int.gcd (q:ℤ) (v' 0 ^ 2) : ℝ)^2 := by
      field_simp
    _ ≤ _ := by gcongr

end Kontorovich.ApollonianLocalGlobal
