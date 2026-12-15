module

public import Kontorovich.ApollonianLocalGlobal.ShellPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem shell_block_totals (T N R δ r d : ℝ) (k M L Q U : ℕ)
    (hT : 1 < T) (_hd : 0 < d) (hdr : d ≤ r / 100000) (hr : 0 < r)
    (hr₁ : 10000*r ≤ 1/100) (h4 : 4 ≤ T^d)
    (hNk : N = (2:ℝ)^k) (hk : (k:ℝ)+1 ≤ T^d)
    (hR₀ : 0 < R) (hR : ShellUp T R r) (hN : ShellLo T N (100-d))
    (hM : ShellUp T ((M+1:ℕ):ℝ) (101/2+3*d))
    (hQ : 0 < Q) (hQL : Q ≤ L) (hLM : L ≤ M+1)
    (hU : ShellUp T (U:ℝ) (10*r+d)) :
    let scale := T^(1-δ+3*r/2)
    let E := T^(100-2*r-(2*(1-δ+3*r/2)+2*(10*r+d)))
    let B := T^(100-2*r)
    L ≤ 2^k * Q ∧ M+1 ≤ 2^k * L ∧ (k:ℝ)*B ≤ N/(3*R) ∧
      (k:ℝ)*(scale^2*(U:ℝ)^2*E) ≤ N/(3*R) := by
  intro scale E B
  have ht := hT.le
  have hT₀ := zero_lt_one.trans hT
  have hMN := hM.trans hN ht (by linarith only [hdr, hr₁])
  rw [hNk] at hMN
  have hM₂ : M+1 ≤ 2^k := by exact_mod_cast hMN
  have h₂Q : 2^k ≤ 2^k * Q := by
    simpa only [mul_one] using Nat.mul_le_mul_left (2^k) (show 1 ≤ Q from hQ)
  have h₂L : 2^k ≤ 2^k * L := by
    simpa only [mul_one] using Nat.mul_le_mul_left (2^k) (show 1 ≤ L from hQ.trans_le hQL)
  have hKu : ShellUp T (k:ℝ) d :=
    ⟨by positivity, (by linarith only [hk] : (k:ℝ) ≤ T^d)⟩
  have h₃ : ShellUp T 3 d :=
    ⟨by norm_num, (by norm_num : (3:ℝ) ≤ 4).trans h4⟩
  have hbudget := hN.div (h₃.mul hR ht) (by positivity) ht
  have hB : ShellUp T B (100-2*r) := ⟨by dsimp [B]; positivity, le_rfl⟩
  have hS : ShellUp T scale (1-δ+3*r/2) := ⟨by dsimp [scale]; positivity, le_rfl⟩
  have hE : ShellUp T E (100-2*r-(2*(1-δ+3*r/2)+2*(10*r+d))) :=
    ⟨by dsimp [E]; positivity, le_rfl⟩
  have hSB := ((hS.pow 2 ht).mul (hU.pow 2 ht) ht).mul hE ht
  refine ⟨(hLM.trans hM₂).trans h₂Q, hM₂.trans h₂L, ?_, ?_⟩
  · exact (hKu.mul hB ht).trans hbudget ht (by linarith only [hdr, hr])
  · exact (hKu.mul hSB ht).trans hbudget ht (by linarith only [hdr, hr])

end Kontorovich.ApollonianLocalGlobal
