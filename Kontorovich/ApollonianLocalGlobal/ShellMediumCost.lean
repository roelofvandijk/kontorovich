module

public import Kontorovich.ApollonianLocalGlobal.MediumBlocks
public import Kontorovich.ApollonianLocalGlobal.ShellPower
import Kontorovich.ApollonianLocalGlobal.ShellExponents

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem shell_medium_cost (A Z X T Y ε scale a C D : ℝ)
    (U k F L N V Q H m : ℕ) {d r h q δ t : ℝ}
    (ht : 1 ≤ T) (h2 : 2 ≤ T^d) (hd : 0 < d) (hdr : d ≤ r / 100000)
    (hr : 0 < r) (hrh : 100*r ≤ h) (hhq : h ≤ q/100) (hq : q ≤ 1/100)
    (hah : a*h = 100*r) (haq : a*q = 10*h) (ha : 0 < a) (_ha' : a ≤ 1/12)
    (_hδ : 1 < δ) (_hδ' : δ < 2) (hε : ε = r/1000) (hN : 100 ≤ ε*N)
    (hA : ShellUp T A d) (hZ : ShellUp T Z d) (hk : ShellUp T (k:ℝ) d)
    (hXu : ShellUp T X (99/2+d)) (hXl : ShellLo T X (99/2-d))
    (hY : Y = T^ε) (hs : ShellUp T scale (1-δ+3*r/2))
    (hC : ShellUp T C (δ+d)) (hD : ShellUp T D (ε+3*d))
    (hU : ShellUp T (U:ℝ) (10*r+d)) (hF : ShellLo T (F:ℝ) (101/2-d))
    (hL : ShellUp T (L:ℝ) (99/2+d)) (hV : ShellUp T (V:ℝ) (δ+2*d))
    (hQ : ShellLo T (Q:ℝ) 1) (hHu : ShellUp T (H:ℝ) (h+d))
    (hHl : ShellLo T (H:ℝ) h)
    (hqt : q ≤ t) (htm : t ≤ 99/2+d) (hm : (m:ℝ) = T^t) :
    mediumBlockCost A Z X T Y ε scale a C D U k F L N V Q H m ≤ T^(100-2*r) := by
  subst Y
  have hε₀ : 0 ≤ ε := by linarith only [hε, hr]
  have hε₁ : ε ≤ 1 := by linarith only [hε, hrh, hhq, hq]
  have hed : d * ε ≤ d := mul_le_of_le_one_right hd.le hε₁
  have hTwo : ShellUp T 2 d := ⟨by norm_num, h2⟩
  have hOne : ShellUp T 1 d := ⟨by norm_num, (by norm_num : (1:ℝ) ≤ 2).trans h2⟩
  have hFour : ShellUp T 4 (d+d) := by simpa only [show (2:ℝ)*2 = 4 by norm_num] using hTwo.mul hTwo ht
  have hks : ShellUp T (2*(k:ℝ)+1) (3*d) := by
    refine ((hTwo.mul hk ht).add hOne h2 ht).weaken ht ?_
    have he : max (d+d) d ≤ 2*d := max_le (by ring_nf; exact le_rfl) (by linarith only [hd])
    linarith only [he]
  have hT : ShellLo T T 1 := ⟨by simp⟩
  have hmU : ShellUp T (m:ℝ) t := ⟨by positivity, hm.le⟩
  have hmL : ShellLo T (m:ℝ) t := ⟨hm.ge⟩
  have hmq := hmL.rpow (a := 5/4) (by norm_num) ht
  have hm2 : ShellUp T ((2*m:ℕ):ℝ) (d+t) := by
    push_cast
    exact hTwo.mul hmU ht
  have hD2 := hTwo.mul hD ht
  have hW := hm2.mul hD2 ht
  have hB := ((hm2.rpow (a := 1/4) (by norm_num) ht).mul hm2 ht).mul hD2 ht
  have hQq := hQ.weaken ht (show q ≤ 1 by linarith only [hq])
  have hH₁ : ShellLo T ((H+1:ℕ):ℝ) h :=
    ⟨hHl.le.trans (by exact_mod_cast Nat.le_succ H)⟩
  have hCQ := hC.div (hQq.rpow ha.le ht) ht
  have hCH := hC.div (hH₁.rpow ha.le ht) ht
  have hsU := (hs.pow 2 ht).mul (hU.pow 2 ht) ht
  have hA' := ((hA.mul (hks.pow 4 ht) ht).mul (hXu.pow 2 ht) ht).div hT ht
  have hc := hsU.mul ((hA'.mul (hU.pow 4 ht) ht).mul (hL.rpow hε₀ ht) ht) ht
  have h₁ := hc.mul ((hV.mul (hCQ.mul hB ht) ht).div hmq ht) ht
  have h₂ := hc.mul ((hV.mul ((hD.mul hCH ht).mul hB ht) ht).div hmq ht) ht
  have h₃ := hc.mul ((hV.mul (hV.mul ((hHu.pow 2 ht).mul hW ht) ht) ht).div hmq ht) ht
  have hYₙ : ShellLo T ((T^ε)^N) (ε*N) := (⟨le_rfl⟩ : ShellLo T (T^ε) ε).pow N ht
  have hratio := (((hV.mul hZ ht).mul hU ht).mul (hL.pow 3 ht) ht).div (hXl.mul hYₙ ht) ht
  have h₄ := hmU.mul (hsU.mul ((hFour.div hF ht).mul (hratio.pow 2 ht) ht) ht) ht
  let E := 100 - 2*r - 2*d
  have h₁' := h₁.weaken ht (f := E) (by
    dsimp [E]
    linarith only [hε, hed, hdr, hr, hrh, haq])
  have h₂' := h₂.weaken ht (f := E) (by
    dsimp [E]
    linarith only [hε, hed, hdr, hr, hah])
  have h₃' := h₃.weaken ht (f := E) (by
    dsimp [E]
    linarith only [hε, hed, hdr, hr, hrh, hhq, hqt])
  have h₄' := h₄.weaken ht (f := E) (by
    dsimp [E]
    linarith only [hN, htm, hdr, hrh, hhq, hq])
  have hsum := (h₁'.add h₂' h2 ht).add (h₃'.add h₄' h2 ht) h2 ht
  have hexp : E+d+d = 100-2*r := by dsimp [E]; ring
  have hbound := hsum.le
  simp only [max_self, hexp] at hbound
  refine le_trans ?_ hbound
  unfold mediumBlockCost mediumPartnerCost
  ring_nf
  exact le_rfl

end Kontorovich.ApollonianLocalGlobal
