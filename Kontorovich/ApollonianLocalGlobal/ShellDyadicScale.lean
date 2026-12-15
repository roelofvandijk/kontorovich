module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! BK (3.3)–(3.5). Bounds for the dyadic and normalized spatial scales. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Filter
open scoped Topology

theorem shell_dyadic_scale (d r : ℝ) (hd : 0 < d) (hr : 0 < r)
    (_hdr : d ≤ r/100000) (M : ℝ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let N := (2:ℝ)^k
      let T := (2*N)^(1/100:ℝ)
      let R := N^(r/100)
      1 < T ∧ M ≤ T^d ∧ 4 ≤ T^d ∧ (k:ℝ)+1 ≤ T^d ∧
        T^((100:ℝ)-d) ≤ N ∧ N ≤ T^(100:ℝ) ∧ T^(r-d) ≤ R ∧ R ≤ T^r := by
  let B : ℝ := (2:ℝ)^(d/100)
  have hB : 1 < B := Real.one_lt_rpow (by norm_num) (by positivity)
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 hB
  have he : ∀ᶠ k : ℕ in atTop, (k:ℝ)^1 / B^k < 1/2 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨j,hj⟩ := eventually_atTop.mp he
  obtain ⟨l,hl⟩ := exists_nat_gt (max (max M 4) (max 1 (max 100 r / d)))
  refine ⟨max j l, ?_⟩
  intro k hk N T R
  have hjk : j ≤ k := (le_max_left _ _).trans hk
  have hlk : l ≤ k := (le_max_right _ _).trans hk
  have hk' : max (max M 4) (max 1 (max 100 r / d)) ≤ (k:ℝ) :=
    hl.le.trans (Nat.cast_le.mpr hlk)
  have hM : M ≤ (k:ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hk')
  have h4 : 4 ≤ (k:ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hk')
  have h1 : 1 ≤ (k:ℝ) := by linarith
  have hexp : max 100 r ≤ (k:ℝ)*d :=
    (div_le_iff₀ hd).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hk'))
  have h100 : 100 ≤ (k:ℝ)*d := (le_max_left _ _).trans hexp
  have hrk : r ≤ (k:ℝ)*d := (le_max_right _ _).trans hexp
  have hTk (e : ℝ) : T^e = (2:ℝ)^(((k:ℝ)+1)*(e/100)) := by
    change ((2*(2:ℝ)^k)^(1/100:ℝ))^e = _
    rw [← pow_succ', ← Real.rpow_mul (by positivity), ← Real.rpow_natCast_mul (by norm_num)]
    push_cast
    congr 1
    ring
  have hNk : N = (2:ℝ)^(k:ℝ) := (Real.rpow_natCast _ _).symm
  have hRk : R = (2:ℝ)^((k:ℝ)*(r/100)) := by
    change ((2:ℝ)^k)^(r/100) = _
    rw [Real.rpow_natCast_mul (by norm_num)]
  have hT : 1 < T := by
    change 1 < (2*N)^(1/100:ℝ)
    apply Real.one_lt_rpow _ (by norm_num)
    bound
  have hkT : (k:ℝ)+1 ≤ T^d := by
    have hBp : 0 < B^k := pow_pos (by linarith) _
    have hrate := (div_lt_iff₀ hBp).mp (hj k hjk)
    have hsmall : (k:ℝ)+1 ≤ B^k := by
      rw [pow_one] at hrate
      linarith only [h1,hrate]
    refine hsmall.trans ?_
    rw [hTk]
    change ((2:ℝ)^(d/100))^k ≤ _
    rw [← Real.rpow_mul_natCast (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [hd]
  refine ⟨hT, hM.trans ((by linarith : (k:ℝ) ≤ (k:ℝ)+1).trans hkT),
    h4.trans ((by linarith : (k:ℝ) ≤ (k:ℝ)+1).trans hkT), hkT, ?_, ?_, ?_, ?_⟩
  · rw [hTk,hNk]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [h100,hd]
  · rw [hTk,hNk]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    ring_nf
    linarith
  · rw [hTk,hRk]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [hrk,hd]
  · rw [hTk,hRk]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [hr]

theorem shell_spatial_scale {d T N C : ℝ} (hd : 0 < d) (ht : 1 < T) (hc : 1/9 ≤ C)
    (hC : 100*C ≤ T^d) (hbig : 100 ≤ T^d)
    (hn : T^((100:ℝ)-d) ≤ N) (hn' : N ≤ T^(100:ℝ)) :
    ∃ X : ℝ, 0 < X ∧ C*T*X^2 = (81/1000)*(2*N) ∧
      T^(99/2-d) ≤ X ∧ X ≤ T^(99/2+d) := by
  have hT : 0 < T := by linarith
  have hCp : 0 < C := by linarith
  have hCT : 0 < C*T := mul_pos hCp hT
  have hN : 0 < N := (Real.rpow_pos_of_pos hT _).trans_le hn
  let B := ((81/1000:ℝ)*(2*N))/(C*T)
  have hB : 0 < B := by unfold B; positivity
  let X := Real.sqrt B
  have hX : 0 < X := Real.sqrt_pos.2 hB
  have hXsq : X^2 = B := Real.sq_sqrt hB.le
  have hnorm : C*T*X^2 = (81/1000)*(2*N) := by
    rw [hXsq]
    unfold B
    field_simp
  have hpow (a : ℝ) : T*(T^a)^2 = T^(1+2*a) := by
    calc
      _ = T^(1:ℝ)*T^(a*(2:ℕ)) := by
        rw [Real.rpow_one, Real.rpow_mul_natCast hT.le]
      _ = _ := by
        rw [← Real.rpow_add hT]
        congr 1
        norm_num
        ring
  have hl : T*(T^(99/2-d))^2 = T^(100-2*d) := by
    rw [hpow]
    congr 1
    ring
  have hu : T*(T^(99/2+d))^2 = T^(100+2*d) := by
    rw [hpow]
    congr 1
    ring
  refine ⟨X,hX,hnorm,?_,?_⟩
  · apply (sq_le_sq₀ (Real.rpow_nonneg hT.le _) hX.le).1
    apply (mul_le_mul_iff_right₀ hCT).1
    calc
      _ = C*T^(100-2*d) := by rw [mul_assoc,hl]
      _ ≤ (T^d/100)*T^(100-2*d) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ (by norm_num : (0:ℝ)<100)).2 (by simpa [mul_comm] using hC))
          (Real.rpow_nonneg hT.le _)
      _ = T^(100-d)/100 := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add hT]
        congr 2
        ring
      _ ≤ N/100 := div_le_div_of_nonneg_right hn (by norm_num)
      _ ≤ (81/1000)*(2*N) := by linarith
      _ = _ := hnorm.symm
  · apply (sq_le_sq₀ hX.le (Real.rpow_nonneg hT.le _)).1
    apply (mul_le_mul_iff_right₀ hCT).1
    calc
      _ = (81/1000)*(2*N) := hnorm
      _ ≤ (81/1000)*(2*T^(100:ℝ)) := by gcongr
      _ ≤ (1/9)*(100*T^(100:ℝ)) := by nlinarith only [Real.rpow_nonneg hT.le (100:ℝ)]
      _ ≤ (1/9)*(T^d*T^(100:ℝ)) := by gcongr
      _ = (1/9)*T^((100:ℝ)+d) := by
        rw [← Real.rpow_add hT, add_comm d]
      _ ≤ C*T^((100:ℝ)+2*d) :=
        mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith))
          (Real.rpow_nonneg hT.le _) hCp.le
      _ = _ := by rw [mul_assoc,hu]

end Kontorovich.ApollonianLocalGlobal
