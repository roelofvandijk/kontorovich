module
public import Kontorovich.ApollonianLocalGlobal.MediumDivisors
public import Kontorovich.ApollonianLocalGlobal.MinorDual

/-! BK (8.4). Transfer the fourth-power estimate to the parity
pullbacks. A factor (c/q)² records the change of conductor. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Classical

private theorem medium_weight_fourth (a b c : ℕ) :
    mediumWeight a b c ^ 4 =
      (Nat.gcd c ((b:ℤ)-a).natAbs:ℝ) * (Nat.gcd c (a^2):ℝ)^2 * (Nat.gcd c (b^2):ℝ)^2 := by
  have hs (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ^ 4 = x^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hx]
  have hr (x : ℝ) (hx : 0 ≤ x) : (x^(1/4:ℝ))^4 = x := by
    rw [← Real.rpow_ofNat _ 4, ← Real.rpow_mul hx]
    norm_num
  rw [mediumWeight,mul_pow,mul_pow,hs _ (by positivity),hs _ (by positivity),
    hr _ (by positivity),← neg_sub (b:ℤ) a, Int.natAbs_neg]
  ring

private theorem medium_fourth_root (q c K ε z W : ℝ)
    (hq : 0 < q) (hc : 0 < c) (hK : 0 < K) (hz : 0 ≤ z) (hw : 0 ≤ W)
    (h : q^8*z^4 ≤ K*c^(4*ε)*c^3*W^4) :
    z ≤ K^(1/4:ℝ) * c^ε * (c/q)^2 * W / c^(5/4:ℝ) := by
  have hr (x t : ℝ) (hx : 0 < x) : (x^t)^4 = x^(t*4) := by
    rw [Real.rpow_mul hx.le,Real.rpow_ofNat]
  apply (pow_le_pow_iff_left₀ hz (by positivity) (by decide : 4 ≠ 0)).mp
  rw [div_pow,mul_pow,mul_pow,mul_pow,hr _ _ hK,hr _ _ hc,hr _ _ hc,
    show (1/4:ℝ)*4 = 1 by norm_num,Real.rpow_one,show (5/4:ℝ)*4 = 5 by norm_num,
    Real.rpow_ofNat,mul_comm ε,← pow_mul]
  rw [show (2:ℕ)*4=8 by decide,div_pow]
  refine (le_div_iff₀' (by positivity : 0 < q^8)).mpr h |>.trans_eq ?_
  field_simp

theorem medium_frame_paired (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : Seed) (w w' : List (Fin 4))
      (σ σ' : Equiv.Perm (Fin 4)) (q c : ℕ) [NeZero q] [NeZero c] (h : q ∣ c)
      (U : (ZMod q)ˣ) (u : ℕ) (v v' : ZMod q × ZMod q) (a b : ℕ),
      frame s w σ 0 = (a:ℤ) → frame s w' σ' 0 = (b:ℤ) →
      let f := form (frame s w σ)
      let g := form (frame s w' σ')
      ‖pairedAt h (PhaseData.ofMinor u f.a (f.b/2) f.c v)
        (PhaseData.ofMinor u g.a (g.b/2) g.c v') U ((b:ℤ)-a)‖ ≤
        K * (c:ℝ)^ε * ((c:ℝ)/q)^2 * mediumWeight a b c / (c:ℝ)^(5/4:ℝ) := by
  obtain ⟨K,hK,H⟩ := frame_correlation_fourth (4*ε) (by positivity)
  refine ⟨4*K^(1/4:ℝ),by positivity,?_⟩
  intro s w w' σ σ' q c _ _ h U u v v' a b ha hb f g
  have hw := medium_weight_nonneg a b c
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hc : (0:ℝ) < c := by exact_mod_cast NeZero.pos c
  simp only [mul_assoc,div_eq_mul_inv]
  apply minor_paired_bound _ _ _ _ _ _ _ _ _ _ _ _ _ (by positivity)
  intro x _ y _
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← div_eq_mul_inv]
  apply medium_fourth_root _ _ _ _ _ _ hq hc hK (norm_nonneg _) hw
  have hd (d : ℕ) : (Nat.gcd q (d^2):ℝ) ≤ Nat.gcd c (d^2) := by
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (NeZero.pos c))
      (Nat.dvd_gcd ((Nat.gcd_dvd_left q (d^2)).trans h) (Nat.gcd_dvd_right _ _))
  have he := H s w w' σ σ' q c h U x.1 x.2 y.1 y.2
  dsimp only at he
  rw [ha,hb] at he
  simp only [Int.gcd_def, Int.natAbs_natCast, Int.natAbs_pow] at he
  refine he.trans ?_
  rw [medium_weight_fourth, ← mul_assoc, ← mul_assoc]
  bound

end Kontorovich.ApollonianLocalGlobal
