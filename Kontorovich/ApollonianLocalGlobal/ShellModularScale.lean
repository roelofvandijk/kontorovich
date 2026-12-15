module

public import Kontorovich.ApollonianLocalGlobal.ShellPower
import Mathlib.Tactic.Linarith

/-! BK Lemma 5.2. The two factor scales absorb their modular counting errors. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem shell_modular_scale {T d r q a f gap δ C E : ℝ} (U Q : ℕ)
    (hT : 1 < T) (hd : 0 < d) (hdr : d ≤ r/100000) (_hr : 0 < r)
    (hrq : 10000*r ≤ q) (_hq : q ≤ 1/100) (ha : 0 < a) (ha' : a ≤ 1/12)
    (_hf : 0 < f) (_hf' : f < 1/2) (_hg : 0 < gap) (_hg' : gap ≤ 1)
    (hqg : 120*q ≤ (1-f)*gap) (hfg : 32*f ≤ (1-f)*gap)
    (hag : 6*a ≤ f*gap) (hra : r ≤ a) (_hδ : 1 < δ) (_hδ' : δ < 2)
    (h24 : 24 ≤ T^d) (hU : ShellUp T (U : ℝ) (f+d))
    (hQ : ShellUp T (Q : ℝ) (1+2*d))
    (hC₀ : 0 < C) (_hE₀ : 0 < E) (hC : ShellLo T C (-d)) (hE : ShellUp T E d) :
    let Y₁ := T^f
    let Y₂ := T^(1-f)
    (24*(2*(U : ℝ))^4)^4 * (E * Y₂^(δ-gap)) ≤ C*Y₂^δ ∧
      ∃ Z : ℝ, 5 ≤ Z ∧ (Q : ℝ)^a ≤ Z ∧
        (3*Z)^3 * (E*Y₁^(δ-gap)) ≤ 16*(C*Y₁^δ) := by
  intro Y₁ Y₂
  have ht := hT.le
  have ht₀ := zero_lt_one.trans hT
  have hUpper (b c : ℝ) : ShellUp T ((T^b)^c) (b*c) :=
    ⟨Real.rpow_nonneg (Real.rpow_nonneg ht₀.le _) _, (Real.rpow_mul ht₀.le _ _).ge⟩
  have hLower (b c : ℝ) : ShellLo T ((T^b)^c) (b*c) :=
    ⟨(Real.rpow_mul ht₀.le _ _).le⟩
  have htwo : ShellUp T 2 d := ⟨by norm_num, (by norm_num : (2:ℝ) ≤ 24).trans h24⟩
  have hthree : ShellUp T 3 d := ⟨by norm_num, (by norm_num : (3:ℝ) ≤ 24).trans h24⟩
  have htwentyFour : ShellUp T 24 d := ⟨by norm_num, h24⟩
  constructor
  · have hbudget : 16*f + 38*d ≤ (1-f)*gap := by
      have hd' : 76*d ≤ 120*q := by linarith only [hdr, hrq, hd]
      linarith only [hd'.trans hqg, hfg]
    have hprefix := (htwentyFour.mul ((htwo.mul hU ht).pow 4 ht) ht).pow 4 ht
    have hu := hprefix.mul (hE.mul (hUpper (1-f) (δ-gap)) ht) ht
    refine hu.trans (hC.mul (hLower (1-f) δ) ht) ht ?_
    norm_num
    nlinarith only [hbudget]
  · let e := (1+2*d)*a
    let Z := T^(e+d)
    have he : 0 ≤ e := mul_nonneg (by positivity) ha.le
    have hZ : ShellUp T Z (e+d) := ⟨Real.rpow_nonneg ht₀.le _, le_rfl⟩
    refine ⟨Z, ?_, ?_, ?_⟩
    · exact (by norm_num : (5:ℝ) ≤ 24).trans
        (h24.trans (Real.rpow_le_rpow_of_exponent_le ht (by linarith only [he] : d ≤ e+d)))
    · exact (hQ.rpow ha.le ht).trans (show ShellLo T Z (e+d) from ⟨le_rfl⟩) ht
        (le_add_of_nonneg_right hd.le)
    · have hda : 100000*d ≤ a := by linarith only [hdr, hra]
      have had : 6*a*d ≤ d := by
        have h : 0 ≤ 1 - 6*a := by linarith only [ha']
        nlinarith only [mul_nonneg hd.le h]
      have hbudget : 3*a + 6*a*d + 8*d ≤ f*gap := by
        linarith only [had, hda, hd, hag]
      have hu := ((hthree.mul hZ ht).pow 3 ht).mul (hE.mul (hUpper f (δ-gap)) ht) ht
      have hcost : (3*Z)^3 * (E*Y₁^(δ-gap)) ≤ C*Y₁^δ := by
        refine hu.trans (hC.mul (hLower f δ) ht) ht ?_
        dsimp [e]
        norm_num
        nlinarith only [hbudget]
      have hnonneg : 0 ≤ C*Y₁^δ :=
        mul_nonneg hC₀.le (Real.rpow_nonneg (Real.rpow_nonneg ht₀.le _) _)
      exact hcost.trans (by linarith only [hnonneg])

end Kontorovich.ApollonianLocalGlobal
