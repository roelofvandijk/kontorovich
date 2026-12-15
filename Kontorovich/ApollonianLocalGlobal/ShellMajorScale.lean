module

public import Kontorovich.ApollonianLocalGlobal.ShellPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

/-- Scalar bounds for the major-arc cutoff, total mass and truncation error. -/
theorem shell_major_scale
    (T d r q f α δ N R X C J E : ℝ) (Q₀ : ℕ)
    (hT : 1 < T) (hd : 0 < d) (hdr : d ≤ r/100000) (hr : 0 < r)
    (hqr : 10000*r ≤ q) (_hq : q ≤ 1/100)
    (_hf : 0 < f) (_hf₂ : f < 1/2) (_hα : 0 < α) (hα₁ : α ≤ 1)
    (hgap : 120*q ≤ (1-f)*α) (hδ : 1 < δ) (_hδ₂ : δ < 2)
    (hTd : 100 ≤ T^d)
    (hNu : ShellUp T N 100) (hNl : ShellLo T N (100-d))
    (hRu : ShellUp T R r) (hRl : ShellLo T R (r-d))
    (hXu : ShellUp T X (99/2+d)) (_hX : 0 < X)
    (_hC : 0 ≤ C) (hC₂ : ShellUp T (16*C*C) d) (hC₁ : ShellUp T (16*C) d)
    (hJ : ShellUp T J d) (hE : ShellUp T E d) (hQ₀ : ShellUp T (Q₀:ℝ) (q+d)) :
    let Y₁ := T^f
    let Y₂ := T^(1-f)
    let scale := T^(1-δ+3*r/2)
    let w := T^(2*q)/(2*(2*N))
    let K := T^(2*q+5*d)
    let A₁ := 16*(C*Y₁^δ)
    let A₂ := C*Y₂^δ
    let err := scale*(E*(Y₂^(δ-α/11)*K^((10:ℝ)/11)))
    1 ≤ K ∧
      J*(w*X^2*Y₁*Y₂) ≤ K ∧
      (⌈X⌉₊:ℝ)*⌈2*X⌉₊*(A₁*A₂*scale) ≤ N*R^2 ∧
      (⌈X⌉₊:ℝ)*⌈2*X⌉₊*((Q₀:ℝ)^6*(w*(A₁*err)))*R ≤ 1 := by
  intro Y₁ Y₂ scale w K A₁ A₂ err
  have ht := hT.le
  have ht₀ := zero_lt_one.trans hT
  have htwo : 2 ≤ T ^ d := (by norm_num : (2 : ℝ) ≤ 100).trans hTd
  have hq₀ : 0 < q := (mul_pos (by norm_num : (0 : ℝ) < 10000) hr).trans_le hqr
  have hup (a : ℝ) : ShellUp T (T ^ a) a := ⟨Real.rpow_nonneg ht₀.le _, le_rfl⟩
  have hK : 1 ≤ K := Real.one_le_rpow ht (by linarith only [hq₀, hd])
  have hY₁ : ShellUp T Y₁ f := hup _
  have hY₂ : ShellUp T Y₂ (1-f) := hup _
  have hscale : ShellUp T scale (1-δ+3*r/2) := hup _
  have hyprod : ShellUp T (Y₁*Y₂) 1 := by
    rw [show (1 : ℝ) = f+(1-f) by ring]
    exact hY₁.mul hY₂ ht
  have hden : ShellLo T (2*(2*N)) (100-d) := by
    refine ⟨hNl.le.trans ?_⟩
    linarith only [hNu.nn]
  have hw : ShellUp T w (2*q-(100-d)) := (hup (2*q)).div hden ht
  have hshort : J*(w*X^2*Y₁*Y₂) ≤ K := by
    rw [show J*(w*X^2*Y₁*Y₂) = J*((w*X^2)*(Y₁*Y₂)) by ring]
    have hprod := hJ.mul (((hw.mul (hXu.pow 2 ht) ht).mul hyprod ht)) ht
    exact hprod.trans (show ShellLo T K (2*q+5*d) from ⟨le_rfl⟩) ht
      (by nlinarith only [hd])
  have hceil₁ := hXu.ceil htwo ht (by linarith only [hd] : 0 ≤ 99/2+d)
  have h2Xu := (show ShellUp T 2 d from ⟨by norm_num, htwo⟩).mul hXu ht
  have hceil₂ := h2Xu.ceil htwo ht (by linarith only [hd] : 0 ≤ d+(99/2+d))
  have hceil := hceil₁.mul hceil₂ ht
  have hδ₀ : 0 ≤ δ := zero_le_one.trans hδ.le
  have hY₁δ := hY₁.rpow hδ₀ ht
  have hY₂δ := hY₂.rpow hδ₀ ht
  have hA₁ : ShellUp T A₁ (d+f*δ) := by
    change ShellUp T (16*(C*Y₁^δ)) _
    rw [← mul_assoc]
    exact hC₁.mul hY₁δ ht
  have hAprod : ShellUp T (A₁*A₂) (d+δ) := by
    rw [show A₁*A₂ = (16*C*C)*(Y₁^δ*Y₂^δ) by dsimp only [A₁, A₂]; ring,
      show d+δ = d+(f*δ+(1-f)*δ) by ring]
    exact hC₂.mul (hY₁δ.mul hY₂δ ht) ht
  have hcount : (⌈X⌉₊:ℝ)*⌈2*X⌉₊*(A₁*A₂*scale) ≤ N*R^2 := by
    exact (hceil.mul (hAprod.mul hscale ht) ht).trans (hNl.mul (hRl.pow 2 ht) ht) ht
      (by nlinarith only [hdr, hr])
  have hErr := hscale.mul
    (hE.mul ((hY₂.rpow (by linarith only [hδ, hα₁] : 0 ≤ δ-α/11) ht).mul
      ((hup (2*q+5*d)).rpow (by norm_num : (0 : ℝ) ≤ 10/11) ht) ht) ht) ht
  have hLast := ((hceil.mul ((hQ₀.pow 6 ht).mul (hw.mul (hA₁.mul hErr ht) ht) ht) ht).mul hRu ht)
  have hone : ShellLo T 1 0 := ⟨by rw [Real.rpow_zero]⟩
  have htrunc := hLast.trans hone ht (by nlinarith only [hgap, hqr, hdr, hr])
  exact ⟨hK, hshort, hcount, htrunc⟩

end Kontorovich.ApollonianLocalGlobal
