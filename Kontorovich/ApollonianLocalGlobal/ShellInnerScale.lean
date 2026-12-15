module

public import Kontorovich.ApollonianLocalGlobal.ShellPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Scale comparisons for the inner-arc contribution and its normalization. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem shell_inner_scale (T d r q f δ θ N R X c B m P : ℝ)
    (hT : 1 < T) (hd : 0 < d) (hdr : d ≤ r/100000) (hr : 0 < r)
    (hrq : 10000*r ≤ q) (hq : q ≤ 1/100)
    (hδ : 1 < δ) (hδ₂ : δ < 2) (hθ : 0 < θ) (hθδ : θ < δ)
    (hf : 0 < f) (hf₂ : f < 1/2) (hdf : d ≤ f)
    (hgap : 120*q ≤ (1-f)*(δ-θ)) (hlarge : 1280000 ≤ T^d)
    (hN : ShellUp T N 100) (hR₀ : 0 < R) (hR : ShellUp T R r)
    (hX : ShellLo T X (99/2-d))
    (hc₀ : 0 < c) (hc : ShellLo T c (-d))
    (hB₀ : 0 ≤ B) (hB : ShellUp T B d)
    (hm₀ : 0 < m) (hm : ShellLo T m (-d))
    (hP₀ : 1 ≤ P) (hP : ShellUp T P d) :
    let Y₁ := T^f
    let Y₂ := T^(1-f)
    let scale := T^(1-δ+3*r/2)
    let K := T^(2*q)
    let F : ℝ := 80000
    let Ω := m*Y₁^δ
    let H := P*Y₁^δ*K^6
    1 ≤ K ∧ P ≤ Y₁ ∧ P*K ≤ Y₂ ∧
      4*B*H*(2*Y₂)^θ*(F*K) ≤ c*Ω*Y₂^δ ∧
      1280000*N*R*F ≤ X^2*scale*c*Ω*Y₂^δ := by
  intro Y₁ Y₂ scale K F Ω H
  have ht := hT.le
  have hT₀ := zero_lt_one.trans hT
  have hq₀ : 0 ≤ q := by linarith only [hr, hrq]
  have h8d : 8*d ≤ q := by linarith only [hdr, hrq, hd]
  have hδ₀ : 0 ≤ δ := by linarith only [hδ]
  have hθd : θ*d ≤ 2*d :=
    mul_le_mul_of_nonneg_right (hθδ.le.trans hδ₂.le) hd.le
  have hKU : ShellUp T K (2*q) := ⟨Real.rpow_nonneg hT₀.le (2*q), le_rfl⟩
  have hY₁U : ShellUp T Y₁ f := ⟨zero_le_one.trans (Real.one_le_rpow ht hf.le), le_rfl⟩
  have hY₂U : ShellUp T Y₂ (1-f) := ⟨Real.rpow_nonneg hT₀.le (1-f), le_rfl⟩
  have hY₁L : ShellLo T Y₁ f := ⟨le_rfl⟩
  have hY₂L : ShellLo T Y₂ (1-f) := ⟨le_rfl⟩
  have hFU : ShellUp T F d :=
    ⟨by norm_num [F], (by norm_num [F] : F ≤ (1280000 : ℝ)).trans hlarge⟩
  have hCU : ShellUp T (1280000 : ℝ) d := ⟨by norm_num, hlarge⟩
  have h₂ : ShellUp T (2 : ℝ) d :=
    ⟨by norm_num, (by norm_num : (2 : ℝ) ≤ 1280000).trans hlarge⟩
  have h₄ : ShellUp T (4 : ℝ) d :=
    ⟨by norm_num, (by norm_num : (4 : ℝ) ≤ 1280000).trans hlarge⟩
  have hPU : ShellUp T P d := ⟨zero_le_one.trans hP₀, hP.le⟩
  have hBU : ShellUp T B d := ⟨hB₀, hB.le⟩
  have hRU : ShellUp T R r := ⟨hR₀.le, hR.le⟩
  have hScale : ShellLo T scale (1-δ+3*r/2) := ⟨le_rfl⟩
  have hΩ : ShellLo T Ω (-d+f*δ) := by
    refine ⟨?_⟩
    rw [Real.rpow_add hT₀]
    exact mul_le_mul hm.le (hY₁L.rpow hδ₀ ht).le (Real.rpow_nonneg hT₀.le _) hm₀.le
  have hH := (hPU.mul (hY₁U.rpow hδ₀ ht) ht).mul (hKU.pow 6 ht) ht
  have hY₂δ := hY₂L.rpow hδ₀ ht
  have hRad := (h₂.mul hY₂U ht).rpow hθ.le ht
  have hInner := (((h₄.mul hBU ht).mul hH ht).mul hRad ht).mul (hFU.mul hKU ht) ht
  have hcΩ : ShellLo T (c*Ω) (-d+(-d+f*δ)) := by
    refine ⟨?_⟩
    rw [Real.rpow_add hT₀]
    exact mul_le_mul hc.le hΩ.le (Real.rpow_nonneg hT₀.le _) hc₀.le
  have hMass := hcΩ.mul hY₂δ ht
  have hSize := (((hCU.mul hN ht).mul hRU ht).mul hFU ht)
  have hVolume := ((((hX.pow 2 ht).mul hScale ht).mul hc ht).mul hΩ ht).mul hY₂δ ht
  refine ⟨Real.one_le_rpow ht (by linarith only [hq₀]), hPU.trans hY₁L ht hdf,
    (hPU.mul hKU ht).trans hY₂L ht (by linarith only [h8d,hq,hf₂]), ?_, ?_⟩
  · exact hInner.trans hMass ht (by norm_num; nlinarith only [hgap,hθd,h8d,hq₀])
  · exact hSize.trans hVolume ht (by norm_num; linarith only [hdr,hr])

end Kontorovich.ApollonianLocalGlobal
