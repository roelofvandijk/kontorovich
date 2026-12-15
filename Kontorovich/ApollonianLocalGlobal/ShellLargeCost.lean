module

public import Kontorovich.ApollonianLocalGlobal.LargeBlocks
public import Kontorovich.ApollonianLocalGlobal.ShellPower
import Kontorovich.ApollonianLocalGlobal.ShellExponents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem shell_large_cost (A B C Z ε D X Y W : ℝ) (Q u H M L V I N F : ℕ)
    (T d r q δ f t v : ℝ) (hT : 1 ≤ T) (hdT : 2 ≤ T ^ d)
    (hd : 0 < d) (hdr : d ≤ r / 100000) (hr : 0 < r)
    (hrq : 10000 * r ≤ q) (hq : q ≤ 1 / 100)
    (_hδ : 1 < δ) (_hδ' : δ < 2) (_hf : 0 < f) (_hf' : f < 1 / 2)
    (hδf : 1 + δ * f + q ≤ δ) (hε : ε = r / 1000) (hN : 100 ≤ ε * N)
    (ht : 99 / 2 - ε - 3 * d ≤ t) (ht' : t ≤ 101 / 2 + 3 * d)
    (hQ : (Q : ℝ) = T ^ t) (hu : (u : ℝ) = T ^ v) (hv : 0 ≤ v) (hv' : v ≤ 10 * r + d)
    (hA : ShellUp T A d) (hB : ShellUp T B d) (hC : ShellUp T C d) (hZ : ShellUp T Z d)
    (hW : ShellUp T W d) (hL : ShellUp T (L : ℝ) d)
    (hX : ShellUp T X (99 / 2 + d)) (hXlo : ShellLo T X (99 / 2 - d))
    (hY : Y = T ^ ε) (hD : ShellUp T D (ε + 3 * d))
    (hF : ShellLo T (F : ℝ) (101 / 2 - d)) (hV : ShellUp T (V : ℝ) (δ + 2 * d))
    (hI : ShellUp T (I : ℝ) (δ * f + 2 * d)) (hH : ShellUp T (H : ℝ) (1 + 2 * d))
    (hM : ShellUp T (M : ℝ) (v + ε + max 0 (t - 99 / 2) + 5 * d)) :
    largeDivisorCost A B C Z ε D X Y W Q u H M L V I N F ≤
      T ^ (100 - 2 * r - (2 * (1 - δ + 3 * r / 2) + 2 * (10 * r + d))) := by
  let k := 100 - 2 * r - (2 * (1 - δ + 3 * r / 2) + 2 * (10 * r + d))
  let m := v + ε + max 0 (t - 99 / 2) + 5 * d
  let j := m + 2 * d
  let RR : ℝ := ((2 * M + 1 : ℕ) : ℝ)
  let P := 4 / ((Q : ℝ) * F) * (W * X ^ 2 / (u : ℝ) ^ 2) ^ 2
  let eP := 295 / 2 - t - 4 * v + 9 * d
  let x₁ := A * (2 * (Q : ℝ)) ^ ε * (u : ℝ) ^ 4 * (2 * (Q : ℝ)) *
    (H : ℝ) ^ 2 * D / (Q : ℝ) ^ (5 / 4 : ℝ)
  let x₂ := B * (u : ℝ) ^ 10 * (2 * (Q : ℝ)) * D / (Q : ℝ) ^ (9 / 8 : ℝ) *
    (18 * (H : ℝ) * (M : ℝ) ^ 2) ^ (1 / 2 : ℝ)
  let x₃ := ((I : ℝ) * L) * (C * ((H : ℝ) * RR) ^ ε * (RR ^ 2 + H * RR)) *
    (32 * (u : ℝ) ^ 2 * D)
  let x₄ := (Q : ℝ) * (4 / (F : ℝ) * ((V : ℝ) * Z * u * (2 * (Q : ℝ)) ^ 3 / (X * Y ^ N)) ^ 2)
  have heps : 0 ≤ ε := by linarith only [hε, hr]
  have hm₀ : 0 ≤ m := by dsimp [m]; positivity
  have hr' : r ≤ 1 / 1000000 := by linarith only [hrq, hq]
  have hmax : max 0 (t - 99 / 2) ≤ 11 / 10 :=
    max_le (by norm_num) (by linarith only [ht', hr', hdr])
  have hj : 1 + 2 * d + j ≤ 4 := by
    dsimp only [j, m]
    linarith only [hmax, hv', hε, hr', hdr]
  have hte : (d + t) * ε ≤ 51 * ε :=
    mul_le_mul_of_nonneg_right (by linarith only [ht', hr', hdr]) heps
  have hje : (1 + 2 * d + j) * ε ≤ 4 * ε := mul_le_mul_of_nonneg_right hj heps
  have h2 : ShellUp T 2 d := ⟨by norm_num, hdT⟩
  have hcst {c : ℝ} (n : ℕ) (hc : 0 ≤ c) (hle : c ≤ 2 ^ n) : ShellUp T c (d * n) :=
    ⟨hc, hle.trans (h2.pow n hT).le⟩
  have h4 := hcst 2 (show 0 ≤ (4 : ℝ) by norm_num) (by norm_num)
  have h18 := hcst 5 (show 0 ≤ (18 : ℝ) by norm_num) (by norm_num)
  have h32 := hcst 5 (show 0 ≤ (32 : ℝ) by norm_num) (by norm_num)
  have hQup : ShellUp T (Q : ℝ) t := ⟨Nat.cast_nonneg _, hQ.le⟩
  have hQlo : ShellLo T (Q : ℝ) t := ⟨hQ.symm.le⟩
  have huup : ShellUp T (u : ℝ) v := ⟨Nat.cast_nonneg _, hu.le⟩
  have hulo : ShellLo T (u : ℝ) v := ⟨hu.symm.le⟩
  have hYlo : ShellLo T Y ε := ⟨hY.symm.le⟩
  have h2Q := h2.mul hQup hT
  have hRR : ShellUp T RR j := by
    have hone : ShellUp T 1 0 := ⟨zero_le_one, by simp⟩
    change ShellUp T (M : ℝ) m at hM
    have h := (h2.mul hM hT).add hone hdT hT
    rw [max_eq_left (add_nonneg hd.le hm₀), show d + m + d = j by dsimp [j]; ring] at h
    simpa [RR] using h
  have hP : ShellUp T P eP := by
    refine ((h4.div (hQlo.mul hF hT) hT).mul
      (((hW.mul (hX.pow 2 hT) hT).div (hulo.pow 2 hT) hT).pow 2 hT) hT).weaken hT ?_
    dsimp only [eP]
    linarith
  let e₁ := 2 + 4 * v - t / 4 + 52 * ε + 9 * d
  have h₁ : ShellUp T x₁ e₁ := by
    have hkQ := hQlo.rpow (by norm_num : 0 ≤ (5 / 4 : ℝ)) hT
    refine ((((((hA.mul (h2Q.rpow heps hT) hT).mul (huup.pow 4 hT) hT).mul h2Q hT).mul
      (hH.pow 2 hT) hT).mul hD hT).div hkQ hT).weaken hT ?_
    dsimp only [e₁]
    linarith only [hte]
  let e₂ := 1 / 2 + 10 * v - t / 8 + ε + m + 17 * d / 2
  have h₂ : ShellUp T x₂ e₂ := by
    have hkQ := hQlo.rpow (by norm_num : 0 ≤ (9 / 8 : ℝ)) hT
    have hs := ((h18.mul hH hT).mul (hM.pow 2 hT) hT).rpow (by norm_num : 0 ≤ (1 / 2 : ℝ)) hT
    refine (((((hB.mul (huup.pow 10 hT) hT).mul h2Q hT).mul hD hT).div hkQ hT).mul hs hT).weaken hT ?_
    dsimp only [e₂, m]
    linarith
  let e₃ := δ * f + max (j * 2) (1 + 2 * d + j) + 2 * v + 5 * ε + 13 * d
  have h₃ : ShellUp T x₃ e₃ := by
    have hsum := (hRR.pow 2 hT).add (hH.mul hRR hT) hdT hT
    have hp := (hH.mul hRR hT).rpow heps hT
    refine (((hI.mul hL hT).mul ((hC.mul hp hT).mul hsum hT) hT).mul
      ((h32.mul (huup.pow 2 hT) hT).mul hD hT) hT).weaken hT ?_
    change δ * f + 2 * d + d + (d + (1 + 2 * d + j) * ε +
      (max (j * 2) (1 + 2 * d + j) + d)) + (d * 5 + v * 2 + (ε + 3 * d)) ≤ e₃
    dsimp only [e₃]
    linarith only [hje]
  have h₄ : ShellUp T x₄ (k - 2 * d) := by
    have htail := (((hV.mul hZ hT).mul huup hT).mul (h2Q.pow 3 hT) hT).div
      (hXlo.mul (hYlo.pow N hT) hT) hT
    refine (hQup.mul ((h4.div hF hT).mul (htail.pow 2 hT) hT) hT).weaken hT ?_
    dsimp only [k]
    linarith only [ht', hv', hr', hdr, hN]
  have hcommon := hP.mul (hV.mul (hV.mul (hRR.pow 4 hT) hT) hT) hT
  have hfirst := (hcommon.mul h₁ hT).weaken hT (f := k - 2 * d) (by
    dsimp only [eP, e₁, j, m, k]
    rcases le_total 0 (t - 99 / 2) with h | h
    · rw [max_eq_right h]
      linarith only [h, ht, ht', hv', hdr, hr', hε]
    · rw [max_eq_left h]
      linarith only [h, ht, ht', hv', hdr, hr', hε])
  have hsecond := (hcommon.mul h₂ hT).weaken hT (f := k - 2 * d) (by
    dsimp only [eP, e₂, j, m, k]
    rcases le_total 0 (t - 99 / 2) with h | h
    · rw [max_eq_right h]
      linarith only [h, ht, ht', hv', hdr, hr', hε]
    · rw [max_eq_left h]
      linarith only [h, ht, ht', hv', hdr, hr', hε])
  have hthird := ((hP.mul hV hT).mul h₃ hT).weaken hT (f := k - 2 * d) (by
    dsimp only [eP, e₃, k]
    rcases le_total (j * 2) (1 + 2 * d + j) with hj' | hj'
    · rw [max_eq_right hj']
      dsimp only [j, m]
      rcases le_total 0 (t - 99 / 2) with h | h
      · rw [max_eq_right h]
        linarith only [hδf, hrq, hv, hv', hdr, hε]
      · rw [max_eq_left h]
        linarith only [hδf, hrq, ht, hv, hv', hdr, hε]
    · rw [max_eq_left hj']
      dsimp only [j, m]
      rcases le_total 0 (t - 99 / 2) with h | h
      · rw [max_eq_right h]
        linarith only [hδf, hrq, ht', hv, hv', hdr, hε]
      · rw [max_eq_left h]
        linarith only [hδf, hrq, ht, hv, hv', hdr, hε])
  have hcost : largeDivisorCost A B C Z ε D X Y W Q u H M L V I N F =
      (P * ((V : ℝ) * ((V : ℝ) * RR ^ 4)) * x₁ +
       P * ((V : ℝ) * ((V : ℝ) * RR ^ 4)) * x₂) + (P * (V : ℝ) * x₃ + x₄) := by
    simp only [largeDivisorCost, largeMassCost, largeOrdinaryCost, P, RR, x₁, x₂, x₃, x₄]
    ring
  have hs := (hfirst.add hsecond hdT hT).add (hthird.add h₄ hdT hT) hdT hT
  rw [← hcost] at hs
  exact (hs.weaken hT (f := k) (by simp only [max_self]; linarith)).le

end Kontorovich.ApollonianLocalGlobal
