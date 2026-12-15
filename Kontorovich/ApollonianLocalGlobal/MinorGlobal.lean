module

public import Kontorovich.ApollonianLocalGlobal.SmallArcMultiplier

/-! BK §§8–9. The spacing of reduced fractions bounds the multiplier on the full circle. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open CircleMethod Finset

private theorem majorMultiplier_real_bounds (W : Window)
    (hspacing : 2 * W.width * (W.Q : ℝ)^2 ≤ 1) (x : AddCircle (1 : ℝ)) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ majorMultiplier W x = (r : ℂ) := by
  classical
  let T (q a : ℕ) : ℝ := max 0 (1 - ‖x - arcCenter q a‖ / W.width)
  let A (q : ℕ) := (range q).filter (Nat.Coprime · q)
  let r := ∑ q ∈ Ico 1 W.Q, ∑ a ∈ A q, T q a
  have hp (q a : ℕ) : 0 ≤ T q a := le_max_left _ _
  have hu (q a : ℕ) : T q a ≤ 1 :=
    max_le (by norm_num) (sub_le_self _ (div_nonneg (norm_nonneg _) W.width_pos.le))
  have hs {q d a b : ℕ} (hq : q ∈ Ico 1 W.Q) (hd : d ∈ Ico 1 W.Q)
      (ha : a ∈ A q) (hb : b ∈ A d) (hn : (q,a) ≠ (d,b)) (ht : T q a ≠ 0) :
      T d b = 0 := by
    obtain ⟨ha', hca⟩ := mem_filter.mp ha
    obtain ⟨hb', hcb⟩ := mem_filter.mp hb
    have hc := arc_center_separation (mem_range.mp ha') (mem_range.mp hb') hca hcb hn
    have hqd : (0 : ℝ) < (q : ℝ) * d := by
      have hq' : 0 < (q : ℝ) := by exact_mod_cast (mem_Ico.mp hq).1
      have hd' : 0 < (d : ℝ) := by exact_mod_cast (mem_Ico.mp hd).1
      positivity
    have hprod : (q : ℝ) * d ≤ (W.Q : ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul (by exact_mod_cast (mem_Ico.mp hq).2.le)
        (by exact_mod_cast (mem_Ico.mp hd).2.le) (by positivity) (by positivity)
    have hsep : 2 * W.width ≤ ‖arcCenter q a - arcCenter d b‖ :=
      ((le_div_iff₀ hqd).2 ((mul_le_mul_of_nonneg_left hprod (mul_nonneg (by norm_num) W.width_pos.le)).trans hspacing)).trans hc
    have ht' : ‖x - arcCenter q a‖ < W.width := by
      by_contra! h
      apply ht
      exact max_eq_left (sub_nonpos.mpr ((one_le_div W.width_pos).2 h))
    have htri := norm_sub_le_norm_sub_add_norm_sub (arcCenter q a) x (arcCenter d b)
    rw [norm_sub_rev (arcCenter q a) x] at htri
    exact max_eq_left (sub_nonpos.mpr ((one_le_div W.width_pos).2 (by linarith)))
  refine ⟨r, sum_nonneg (fun q _ => sum_nonneg (fun a _ => hp q a)), ?_, ?_⟩
  · by_cases h : ∃ q ∈ Ico 1 W.Q, ∃ a ∈ A q, T q a ≠ 0
    · obtain ⟨q, hq, a, ha, ht⟩ := h
      dsimp only [r]
      rw [sum_eq_single_of_mem q hq]
      · rw [sum_eq_single_of_mem a ha]
        · exact hu q a
        · intro b hb hne
          exact hs hq hq ha hb (by simp [Ne.symm hne]) ht
      · intro d hd hne
        exact sum_eq_zero fun b hb => hs hq hd ha hb (by simp [Ne.symm hne]) ht
    · have hzero : r = 0 := sum_eq_zero fun q hq => sum_eq_zero fun a ha =>
        not_ne_iff.mp fun ht => h ⟨q, hq, a, ha, ht⟩
      rw [hzero]
      norm_num
  · rw [majorMultiplier_apply]
    simp only [translatedTent_apply, tentSignal_apply, r, T, A, Complex.ofReal_sum]

theorem minorMultiplier_norm_le_one (W : Window) (hw : W.width ≤ 1)
    (hspacing : 2 * W.width * (W.Q : ℝ)^2 ≤ 1) (x : AddCircle (1 : ℝ)) :
    ‖minorMultiplier W hw x‖ ≤ 1 := by
  by_cases hQ : W.Q = 0
  · have hk (k : ℤ) : majorKernel W k = 0 := by simp [majorKernel, hQ]
    change ‖∑' k : ℤ, fourier k x • minorCoeff W k‖ ≤ 1
    rw [tsum_eq_single (0 : ℤ)]
    · simp [minorCoeff, hk]
    · intro k hn
      simp [minorCoeff, hk, hn]
  · have hq : (1 : ℝ) ≤ W.Q := by exact_mod_cast (show 1 ≤ W.Q by omega)
    have hsq : (1 : ℝ) ≤ (W.Q : ℝ)^2 := by nlinarith
    have hwidth : W.width ≤ 1/2 := by
      have hh := mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) W.width_pos.le)
      linarith
    obtain ⟨r, hr, hr', he⟩ := majorMultiplier_real_bounds W hspacing x
    rw [minorMultiplier_eq_one_sub_majorMultiplier W hwidth, ContinuousMap.sub_apply,
      ContinuousMap.one_apply, he, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr')]
    exact sub_le_self _ hr

end Kontorovich.ApollonianLocalGlobal
