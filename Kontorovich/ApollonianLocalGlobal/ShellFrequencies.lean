module

public import Kontorovich.ApollonianLocalGlobal.ShellPower
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

/-- Positive quantities in a shell interval have a logarithmic exponent in
the corresponding interval. -/
theorem shell_log_power {T : ℝ} (hT : 1 < T) {x a b : ℝ}
    (hl : ShellLo T x a) (hu : ShellUp T x b) :
    ∃ t : ℝ, a ≤ t ∧ t ≤ b ∧ x = T ^ t := by
  have hT₀ : 0 < T := zero_lt_one.trans hT
  have hx : 0 < x := (Real.rpow_pos_of_pos hT₀ a).trans_le hl.le
  let t := Real.logb T x
  have ht : T ^ t = x := Real.rpow_logb hT₀ hT.ne' hx
  refine ⟨t, (Real.rpow_le_rpow_left_iff hT).mp ?_,
    (Real.rpow_le_rpow_left_iff hT).mp ?_, ht.symm⟩
  · rw [ht]
    exact hl.le
  · rw [ht]
    exact hu.le

/-- The rounded frequency cutoffs and an integer approximation budget on
each shell in the intermediate frequency range. -/
theorem shell_frequency_cutoffs (T X r d ε q : ℝ)
    (hT : 1 < T) (hd : 0 < d) (hdr : d ≤ r / 100000)
    (hrq : 10000 * r ≤ q) (hq : q ≤ 1 / 100) (hε : ε = r / 1000)
    (hscale : 4 ≤ T ^ d)
    (hXu : ShellUp T X (99 / 2 + d)) (hXl : ShellLo T X (99 / 2 - d))
    (U Q₀ J : ℕ) (hU : ShellUp T (U : ℝ) (10 * r + d))
    (hQ₀ : ShellUp T (Q₀ : ℝ) (q + d)) (hJ : 1 ≤ J) (hJu : ShellUp T (J : ℝ) d) :
    let M : ℕ := ⌈T * X⌉₊
    let L : ℕ := ⌊X / T ^ ε⌋₊
    2 < M ∧ Q₀ ≤ L ∧ L ≤ M + 1 ∧ T * X ≤ (M : ℝ) ∧ 2 * Q₀ ≤ M ∧
    T ^ ε * (L : ℝ) ≤ X * (J : ℝ) ∧ ShellUp T (L : ℝ) (99 / 2 + d) ∧
    ShellLo T (M : ℝ) (101 / 2 - d) ∧
    ShellUp T ((M + 1 : ℕ) : ℝ) (101 / 2 + 3 * d) ∧
    (∀ Q : ℕ, L ≤ Q → Q < M + 1 → ∀ u ∈ Finset.Ico 1 U,
      ∃ t v : ℝ, 99 / 2 - ε - 3 * d ≤ t ∧ t ≤ 101 / 2 + 3 * d ∧
        (Q : ℝ) = T ^ t ∧ 0 ≤ v ∧ v ≤ 10 * r + d ∧ (u : ℝ) = T ^ v ∧
        ∃ m : ℕ, (u : ℝ) * (J : ℝ) ≤ (m : ℝ) ∧
          T ^ ε * (u : ℝ) * (2 * (Q : ℝ)) ≤ X * (m : ℝ) ∧
          ShellUp T (m : ℝ) (v + ε + max 0 (t - 99 / 2) + 5 * d)) := by
  let M : ℕ := ⌈T * X⌉₊
  let L : ℕ := ⌊X / T ^ ε⌋₊
  let a := (99 : ℝ) / 2 - ε - 3 * d
  have hT₀ : 0 < T := zero_lt_one.trans hT
  have hX₀ : 0 < X := (Real.rpow_pos_of_pos hT₀ _).trans_le hXl.le
  have hε₀ : 0 < ε := by linarith only [hε, hdr, hd]
  have hTε : 0 < T ^ ε := Real.rpow_pos_of_pos hT₀ _
  have hpow (b : ℝ) : ShellUp T (T ^ b) b := ⟨(Real.rpow_pos_of_pos hT₀ _).le, le_rfl⟩
  have hTε₁ : 1 ≤ T ^ ε := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hT.le hε₀.le
  have hfloor : (L : ℝ) ≤ X / T ^ ε := Nat.floor_le (div_nonneg hX₀.le hTε.le)
  have hfloor' : X / T ^ ε < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcutX : X / T ^ ε ≤ X := div_le_self hX₀.le hTε₁
  have ha₁ : (1 : ℝ) ≤ T ^ a := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hT.le (show 0 ≤ a by dsimp [a]; linarith)
  have hscale₂ : 4 ≤ T ^ (2 * d) :=
    hscale.trans (Real.rpow_le_rpow_of_exponent_le hT.le (by linarith))
  have hcutLower := (hXl.div (hpow ε) hTε hT.le).le
  have hstep : T ^ (99 / 2 - d - ε) = T ^ a * T ^ (2 * d) := by
    rw [← Real.rpow_add hT₀]
    congr 1
    dsimp [a]
    ring
  rw [hstep] at hcutLower
  have hLl : ShellLo T (L : ℝ) a := by
    constructor
    have hh := mul_le_mul_of_nonneg_left hscale₂ (zero_le_one.trans ha₁)
    linarith only [hh, hcutLower, hfloor', ha₁]
  have hQL : Q₀ ≤ L := by
    exact_mod_cast hQ₀.trans hLl hT.le (show q + d ≤ a by dsimp [a]; linarith)
  have hTXM : T * X ≤ (M : ℝ) := Nat.le_ceil _
  have hXTX : X ≤ T * X := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hT.le hX₀.le
  have hLM : L ≤ M := by exact_mod_cast hfloor.trans (hcutX.trans (hXTX.trans hTXM))
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hLJ : T ^ ε * (L : ℝ) ≤ X * J := by
    calc
      _ ≤ X := by simpa only [mul_comm (T ^ ε)] using (le_div_iff₀ hTε).mp hfloor
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hJ' hX₀.le
  have hLu : ShellUp T (L : ℝ) (99 / 2 + d) :=
    ⟨Nat.cast_nonneg _, (hfloor.trans hcutX).trans hXu.le⟩
  have hTp : ShellUp T T 1 := by simpa only [Real.rpow_one] using hpow 1
  have hTl : ShellLo T T 1 := ⟨by rw [Real.rpow_one]⟩
  have hMl : ShellLo T (M : ℝ) (101 / 2 - d) := by
    constructor
    rw [show (101 : ℝ) / 2 - d = 1 + (99 / 2 - d) by ring]
    exact (hTl.mul hXl hT.le).le.trans hTXM
  have hM2 : 2 < M := by
    have hM4 : (4 : ℝ) ≤ (M : ℝ) := (hMl.weaken hT.le (show d ≤ 101 / 2 - d by linarith)).le
      |> hscale.trans
    exact_mod_cast (show (2 : ℝ) < (M : ℝ) by linarith)
  have htwo : ShellUp T 2 d := ⟨by norm_num, (by norm_num : (2 : ℝ) ≤ 4).trans hscale⟩
  have hQM : 2 * Q₀ ≤ M := by
    exact_mod_cast (htwo.mul hQ₀ hT.le).trans hMl hT.le (by linarith)
  have hMu : ShellUp T (M : ℝ) (101 / 2 + 2 * d) := by
    have h := (hTp.mul hXu hT.le).ceil htwo.le hT.le (by linarith)
    exact h.weaken hT.le (by linarith)
  have hone : ShellUp T 1 0 := by simpa only [Real.rpow_zero] using hpow 0
  have hMs : ShellUp T ((M + 1 : ℕ) : ℝ) (101 / 2 + 3 * d) := by
    rw [Nat.cast_add, Nat.cast_one]
    apply (hMu.add hone htwo.le hT.le).weaken hT.le
    rw [max_eq_left (by linarith)]
    linarith
  refine ⟨hM2, hQL, hLM.trans (Nat.le_succ _), hTXM, hQM, hLJ, hLu, hMl, hMs, ?_⟩
  intro Q hLQ hQM' u hu
  have hQUp : ShellUp T (Q : ℝ) (101 / 2 + 3 * d) :=
    ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr hQM'.le).trans hMs.le⟩
  have hQLo : ShellLo T (Q : ℝ) a := ⟨hLl.le.trans (Nat.cast_le.mpr hLQ)⟩
  obtain ⟨t, ht₀, ht₁, ht⟩ := shell_log_power hT hQLo hQUp
  obtain ⟨hu₁, huU⟩ := Finset.mem_Ico.mp hu
  have huLo : ShellLo T (u : ℝ) 0 := by
    constructor
    rw [Real.rpow_zero]
    exact_mod_cast hu₁
  have huUp : ShellUp T (u : ℝ) (10 * r + d) :=
    ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr huU.le).trans hU.le⟩
  obtain ⟨v, hv₀, hv₁, hv⟩ := shell_log_power hT huLo huUp
  let w := (u : ℝ) * J
  let z := T ^ ε * (u : ℝ) * (2 * (Q : ℝ)) / X
  let e := v + ε + max 0 (t - 99 / 2) + 4 * d
  have huv : ShellUp T (u : ℝ) v := ⟨Nat.cast_nonneg _, hv.le⟩
  have hQt : ShellUp T (Q : ℝ) t := ⟨Nat.cast_nonneg _, ht.le⟩
  have hwu : ShellUp T w (v + d) := huv.mul hJu hT.le
  have hzu : ShellUp T z (ε + v + (d + t) - (99 / 2 - d)) :=
    (((hpow ε).mul huv hT.le).mul (htwo.mul hQt hT.le) hT.le).div hXl hT.le
  have hmax₀ : (0 : ℝ) ≤ max 0 (t - 99 / 2) := le_max_left _ _
  have hmax₁ : t - 99 / 2 ≤ max 0 (t - 99 / 2) := le_max_right _ _
  have he : 0 ≤ e := by dsimp [e]; linarith only [hv₀, hε₀, hmax₀, hd]
  have hy : ShellUp T (max w z) e :=
    ⟨hwu.nn.trans (le_max_left _ _), max_le
      (hwu.weaken hT.le (by dsimp [e]; linarith only [hmax₀, hε₀, hd])).le
      (hzu.weaken hT.le (by dsimp [e]; linarith only [hmax₁, hd])).le⟩
  let m : ℕ := ⌈max w z⌉₊
  have hceil : max w z ≤ (m : ℝ) := Nat.le_ceil _
  have hmu : ShellUp T (m : ℝ) (e + d) := hy.ceil htwo.le hT.le he
  refine ⟨t, v, ht₀, ht₁, ht, hv₀, hv₁, hv, m, (le_max_left w z).trans hceil, ?_, ?_⟩
  · rw [mul_comm X]
    exact (div_le_iff₀ hX₀).mp ((le_max_right w z).trans hceil)
  · exact hmu.weaken hT.le (by dsimp [e]; linarith)

end Kontorovich.ApollonianLocalGlobal
