module

public import Kontorovich.ApollonianLocalGlobal.ShellPower
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar bounds for the small-arc portion of the shell budget. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem shell_small_scale (T d r q δ N R X C A f : ℝ) (U Q : ℕ)
    (hT : 1 < T) (hd : 0 < d) (hdr : d ≤ r/100000) (hr : 0 < r)
    (hrq : 10000*r ≤ q) (hq : q ≤ 1/100) (_hδ : 1 < δ ∧ δ < 2) (hD : 100 ≤ T^d)
    (hNu : ShellUp T N 100) (hNl : ShellLo T N (100-d))
    (hR₀ : 0 < R) (hR : ShellUp T R r)
    (_hXu : ShellUp T X (99/2+d)) (hXl : ShellLo T X (99/2-d))
    (_hC₀ : 0 < C) (hC : ShellUp T (16*C*C) d) (hA : ShellUp T A d)
    (hQu : ShellUp T (Q:ℝ) (q+d)) (hQl : ShellLo T (Q:ℝ) q)
    (hUu : ShellUp T (U:ℝ) (10*r+d)) (hUl : ShellLo T (U:ℝ) (10*r)) :
    let V := 16*(C*(T^f)^δ)*(C*(T^(1-f))^δ)
    let scale := T^(1-δ+3*r/2)
    let w := T^(2*q)/(2*(2*N))
    w ≤ 1/2 ∧ R^4 ≤ (Q:ℝ) ∧ R^4 ≤ (U:ℝ) ∧
      (U:ℝ)*(Q:ℝ)^2 ≤ X ∧ 2*w*(Q:ℝ)^2 ≤ 1 ∧
      (Q:ℝ) * (2 * Real.pi * (scale * V * U^2 * A / T)^2 / w) ≤ N/(3*R) := by
  dsimp only
  let V := 16*(C*(T^f)^δ)*(C*(T^(1-f))^δ)
  let scale := T^(1-δ+3*r/2)
  let w := T^(2*q)/(2*(2*N))
  have hT₀ : 0 < T := by linarith
  have powUp (x : ℝ) : ShellUp T (T^x) x := ⟨Real.rpow_nonneg hT₀.le _, le_rfl⟩
  have powLo (x : ℝ) : ShellLo T (T^x) x := ⟨le_rfl⟩
  have smallConst (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 100) : ShellUp T x d :=
    ⟨hx, hx'.trans hD⟩
  have hN : 0 < N := (Real.rpow_pos_of_pos hT₀ _).trans_le hNl.le
  have hDenUp : ShellUp T (2*(2*N)) (100+d) := by
    convert (smallConst 4 (by norm_num) (by norm_num)).mul hNu hT.le using 1 <;> ring
  have hDenLo : ShellLo T (2*(2*N)) (100-d) :=
    ⟨hNl.le.trans (by linarith)⟩
  have hwUp : ShellUp T w (2*q-(100-d)) := (powUp (2*q)).div hDenLo hT.le
  have hwLo : ShellLo T w (2*q-(100+d)) :=
    (powLo (2*q)).div hDenUp (by positivity) hT.le
  have hw : w ≤ 1/2 := by
    have hh := (powUp (2*q)).trans hNl hT.le (by linarith : 2*q ≤ 100-d)
    change T^(2*q)/(2*(2*N)) ≤ 1/2
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have hRQ : R^4 ≤ (Q:ℝ) := (hR.pow 4 hT.le).trans hQl hT.le (by norm_num; linarith)
  have hRU : R^4 ≤ (U:ℝ) := (hR.pow 4 hT.le).trans hUl hT.le (by norm_num; linarith only [hr])
  have hUX : (U:ℝ)*(Q:ℝ)^2 ≤ X :=
    (hUu.mul (hQu.pow 2 hT.le) hT.le).trans hXl hT.le (by norm_num; linarith)
  have hOne : ShellLo T 1 0 := ⟨by rw [Real.rpow_zero]⟩
  have hSpacing : 2*w*(Q:ℝ)^2 ≤ 1 :=
    (((smallConst 2 (by norm_num) (by norm_num)).mul hwUp hT.le).mul
      (hQu.pow 2 hT.le) hT.le).trans hOne hT.le (by norm_num; linarith)
  refine ⟨hw, hRQ, hRU, hUX, hSpacing, ?_⟩
  have hV : ShellUp T V (d+δ) := by
    have he : V = (16*C*C)*T^δ := by
      calc
        _ = (16*C*C)*((T^f)^δ*(T^(1-f))^δ) := by dsimp [V]; ring
        _ = _ := by
          rw [← Real.rpow_mul hT₀.le, ← Real.rpow_mul hT₀.le, ← Real.rpow_add hT₀,
            show f*δ+(1-f)*δ = δ by ring]
    rw [he]
    exact hC.mul (powUp δ) hT.le
  have hTime : ShellLo T T 1 := ⟨by rw [Real.rpow_one]⟩
  have hSmall : ShellUp T (scale * V * U^2 * A / T) (43*r/2+4*d) := by
    have hScale := powUp (1-δ+3*r/2)
    have hNumerator := ((hScale.mul hV hT.le).mul (hUu.pow 2 hT.le) hT.le).mul hA hT.le
    refine (hNumerator.div hTime hT.le).weaken hT.le ?_
    norm_num
    linarith
  have hPi : ShellUp T (2*Real.pi) d :=
    smallConst _ (by positivity) (by linarith [Real.pi_lt_four])
  have hThree := smallConst 3 (by norm_num) (by norm_num)
  have hUpper := hQu.mul ((hPi.mul (hSmall.pow 2 hT.le) hT.le).div hwLo hT.le) hT.le
  have hLower := hNl.div (hThree.mul hR hT.le) (by positivity) hT.le
  exact hUpper.trans hLower hT.le (by norm_num; linarith)

end Kontorovich.ApollonianLocalGlobal
