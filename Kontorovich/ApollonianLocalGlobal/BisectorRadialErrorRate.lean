module

public import Kontorovich.ApollonianLocalGlobal.BisectorRadialErrorAmbient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move the upper radial cutoff by the same width as the angular caps. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

private theorem bcr_displaced_rpow {s x : ℝ} (hs : 1 < s) (hs' : s < 2)
    (hx : 0 ≤ x) (hx' : x ≤ 2) : |x^s-1| ≤ 3*|x-1| := by
  by_cases h : x ≤ 1
  · have h₁ : x^2 ≤ x^s := by
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge' hx h (by linarith : 0 ≤ s) hs'.le
    have h₂ : x^s ≤ 1 := Real.rpow_le_one hx h (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr h₂), abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith
  · have hx₁ : 1 ≤ x := (lt_of_not_ge h).le
    have h₁ : x^s ≤ x^2 := by
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hx₁ hs'.le
    have h₂ : 1 ≤ x^s := Real.one_le_rpow hx₁ (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr h₂), abs_of_nonneg (sub_nonneg.mpr hx₁)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx₁) (sub_nonneg.mpr hx')]

theorem bcr_displaced_radius {a T h : ℝ} (hT : 5 ≤ T)
    (hε : T^(-a) ≤ 1/160) (hh : |h| = T^(-a)) :
    2 < (1+80*h)*T ∧ (1+80*h)*T ≤ 2*T := by
  have hh' : |h| ≤ 1/160 := hh.trans_le hε
  obtain ⟨hl,hu⟩ := abs_le.mp hh'
  have ht : 0 ≤ T := by linarith
  constructor
  · have h' := mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ 1+80*h by linarith) ht
    linarith
  · exact mul_le_mul_of_nonneg_right (by linarith) ht

/-- Uniform radial and angular errors after the signed displacement. -/
theorem bcr_displaced_ground_error {s q κ a T h C M N P m : ℝ} (I z : ℂ)
    (hs : 1 < s) (hs' : s < 2) (hq : 0 < 2*q) (hqs : 2*q < s-1)
    (hκ : 0 < κ) (ha : 0 < a) (hT : 5 ≤ T) (hε : T^(-a) ≤ 1/160)
    (hh : |h| = T^(-a)) (hC : 0 < C) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hm : 0 ≤ m) (hmP : m ≤ P)
    (hz : ‖z - (m : ℂ)‖ ≤ M*(T^(-a))^κ)
    (hI : ‖I - (C : ℂ) * z * ((((1+80*h)*T)^s/s : ℝ) : ℂ)‖ ≤
      C * (2*Real.exp 1+6) * ((N*(T^(-a))^(-(5:ℝ)))^2 +
        M*(T^(-a))^(-(10:ℝ)) + ‖z‖) * ((1+80*h)*T)^(s-2*q)) :
    |I.re - (C/s)*m*T^s| ≤
      (4*C*(2*Real.exp 1+6)*(N*N+2*M+P)+(C/s)*(4*M+240*P)) *
        T^(max (s-2*q+10*a) (max (s-a*κ) (s-a))) := by
  let ε := T^(-a)
  let U := (1+80*h)*T
  let β := max (s-2*q+10*a) (max (s-a*κ) (s-a))
  have ht : 0 < T := by linarith
  have ht₁ : 1 ≤ T := by linarith
  have he : 0 < ε := Real.rpow_pos_of_pos ht _
  have he₁ : ε ≤ 1 := hε.trans (by norm_num)
  have hP : 0 ≤ P := hm.trans hmP
  have h₁ : s-2*q+10*a ≤ β := le_max_left _ _
  have h₂ : s-a*κ ≤ β := le_max_of_le_right (le_max_left _ _)
  have h₃ : s-a ≤ β := le_max_of_le_right (le_max_right _ _)
  obtain ⟨hu,hu'⟩ := bcr_displaced_radius hT hε hh
  change 2 < U at hu
  change U ≤ 2*T at hu'
  have hu₄ (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2) : U^x ≤ 4*T^x := by
    refine (Real.rpow_le_rpow (by linarith) hu' hx).trans ?_
    rw [Real.mul_rpow (by norm_num) ht.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.le _)
    simpa only [Real.rpow_two, show (2:ℝ)^2 = 4 by norm_num] using
      Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hx'
  have hε₁₀ : ε^(-(10:ℝ)) = T^(10*a) := by
    dsimp only [ε]
    rw [← Real.rpow_mul ht.le, show -a * -(10:ℝ) = 10*a by ring]
  have hεₙ : 1 ≤ ε^(-(10:ℝ)) := by
    rw [hε₁₀]
    exact Real.one_le_rpow ht₁ (by positivity)
  have hεₖ : ε^κ ≤ 1 := Real.rpow_le_one he.le he₁ hκ.le
  have hR : 0 ≤ C*(2*Real.exp 1+6) := by positivity
  have hradN : ‖z‖ ≤ (M+P)*ε^(-(10:ℝ)) := by
    calc
      ‖z‖ ≤ ‖z-(m:ℂ)‖ + ‖(m:ℂ)‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z-(m:ℂ)) (m:ℂ)
      _ ≤ M+P := by
        rw [Complex.norm_real,Real.norm_of_nonneg hm]
        exact add_le_add (hz.trans (mul_le_of_le_one_right hM hεₖ)) hmP
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hεₙ
  have hN₂ : (N*ε^(-(5:ℝ)))^2 = (N*N)*ε^(-(10:ℝ)) := by
    rw [mul_pow, pow_two N, pow_two (ε^(-(5:ℝ))), ← Real.rpow_add he,
      show -(5:ℝ) + -(5:ℝ) = -(10:ℝ) by norm_num]
  have hrad : ‖I-(C:ℂ)*z*((U^s/s : ℝ) : ℂ)‖ ≤
      4*C*(2*Real.exp 1+6)*(N*N+2*M+P)*T^β := by
    refine hI.trans ?_
    change C*(2*Real.exp 1+6) * ((N*ε^(-(5:ℝ)))^2+M*ε^(-(10:ℝ))+‖z‖) * U^(s-2*q) ≤ _
    have hb : (N*ε^(-(5:ℝ)))^2+M*ε^(-(10:ℝ))+‖z‖ ≤ (N*N+2*M+P)*ε^(-(10:ℝ)) := by
      rw [hN₂]
      exact (add_le_add (le_refl ((N*N)*ε^(-(10:ℝ)) + M*ε^(-(10:ℝ)))) hradN).trans_eq (by ring)
    calc
      _ ≤ C*(2*Real.exp 1+6) * ((N*N+2*M+P)*ε^(-(10:ℝ))) * (4*T^(s-2*q)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb hR) (hu₄ _ (by linarith) (by linarith))
          (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = 4*C*(2*Real.exp 1+6)*(N*N+2*M+P)*T^(s-2*q+10*a) := by
        rw [hε₁₀, Real.rpow_add ht]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht₁ h₁) (by positivity)
  have hh' : |h| ≤ 1/160 := hh.trans_le hε
  obtain ⟨hl,hh''⟩ := abs_le.mp hh'
  have hdis : |U^s-T^s| ≤ 240*ε*T^s := by
    have hc := bcr_displaced_rpow hs hs' (show 0 ≤ 1+80*h by linarith)
      (show 1+80*h ≤ 2 by linarith)
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 80), hh] at hc
    change |((1+80*h)*T)^s-T^s| ≤ _
    rw [Real.mul_rpow (by linarith) ht.le, ← sub_one_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    exact (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ht.le _)).trans_eq (by ring)
  have hcoef : |z.re-m| ≤ M*ε^κ := by
    have hh := Complex.abs_re_le_norm (z-(m:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at hh
    exact hh.trans hz
  have hCₛ : 0 ≤ C/s := by positivity
  have hsplit : I.re - (C/s)*m*T^s =
      (I-(C:ℂ)*z*((U^s/s : ℝ) : ℂ)).re + (C/s)*(z.re-m)*U^s + (C/s)*m*(U^s-T^s) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, mul_zero, sub_zero, div_eq_mul_inv]
    ring
  have hmain₁ : |(C/s)*(z.re-m)*U^s| ≤ (C/s)*(4*M)*T^β := by
    rw [abs_mul, abs_mul, abs_of_nonneg hCₛ, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    calc
      _ ≤ (C/s)*(M*ε^κ)*(4*T^s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcoef hCₛ) (hu₄ s (by linarith) hs'.le)
          (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = (C/s)*(4*M)*T^(s-a*κ) := by
        dsimp only [ε]
        rw [← Real.rpow_mul ht.le, show s-a*κ = s+(-a*κ) by ring, Real.rpow_add ht]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht₁ h₂) (by positivity)
  have hmain₂ : |(C/s)*m*(U^s-T^s)| ≤ (C/s)*(240*P)*T^β := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hCₛ hm)]
    calc
      _ ≤ (C/s)*P*(240*ε*T^s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmP hCₛ) hdis (abs_nonneg _) (by positivity)
      _ = (C/s)*(240*P)*T^(s-a) := by
        dsimp only [ε]
        rw [sub_eq_add_neg, Real.rpow_add ht]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht₁ h₃) (by positivity)
  rw [hsplit]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) (le_refl _)).trans ?_)
  exact (add_le_add (add_le_add ((Complex.abs_re_le_norm _).trans hrad) hmain₁) hmain₂).trans_eq (by ring)

end Kontorovich.ApollonianLocalGlobal
