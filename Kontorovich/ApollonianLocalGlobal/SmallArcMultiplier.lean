module
public import Kontorovich.ApollonianLocalGlobal.SmallArcEnergy
public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic

/-! BK (6.2) and Theorem 7.3. Farey spacing leaves only the current
tent anywhere on the small arc. Reflect the numerator to move between
the paper library's (0,1] and the orbit signal's [0,1). -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open CircleMethod Finset MeasureTheory

theorem arc_center_separation {q d a b : ℕ} (ha : a < q) (hb : b < d)
    (hca : Nat.Coprime a q) (hcb : Nat.Coprime b d) (hne : (q,a) ≠ (d,b)) :
    1 / ((q:ℝ)*d) ≤ ‖arcCenter q a - arcCenter d b‖ := by
  have hf {q a : ℕ} (h : a < q) : ((q-a:ℕ):ℝ) / q = 1 - (a:ℝ)/q := by
    have hq : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    rw [Nat.cast_sub h.le]
    field_simp
  have h := inv_mul_le_distInt_div_sub_div (a := q-a) (a' := d-b)
    (show 1 ≤ q by omega) (show 1 ≤ d by omega) (by omega) (by omega) (by omega) (by omega)
    ((Nat.coprime_self_sub_left ha.le).2 hca) ((Nat.coprime_self_sub_left hb.le).2 hcb)
    (by simp only [ne_eq, Prod.mk.injEq] at *; omega)
  rw [hf ha,hf hb,show 1-(a:ℝ)/q-(1-(b:ℝ)/d) = -(a/q-b/d) by ring,Real.distInt_neg] at h
  rw [arcCenter,arcCenter,← AddCircle.coe_sub,AddCircle.norm_eq]
  simpa only [one_mul,mul_one,inv_one,Real.distInt_def] using h

private theorem small_arc_tent_only (W : Window) {q a : ℕ} (hq : q ∈ Ico 1 W.Q)
    (ha : a ∈ (range q).filter (Nat.Coprime · q)) (t : ℝ)
    (ht : W.width + |t| ≤ 1 / ((q:ℝ)*W.Q)) :
    majorMultiplier W (arcCenter q a + (t : AddCircle (1:ℝ))) =
      tentSignal W (t : AddCircle (1:ℝ)) := by
  let x := arcCenter q a + (t : AddCircle (1:ℝ))
  have hz (d : ℕ) (hd : d ∈ Ico 1 W.Q) (b : ℕ)
      (hb : b ∈ (range d).filter (Nat.Coprime · d)) (hn : (q,a) ≠ (d,b)) :
      translatedTent W (arcCenter d b) x = 0 := by
    obtain ⟨ha',hc⟩ := mem_filter.mp ha
    obtain ⟨hb',hc'⟩ := mem_filter.mp hb
    have hd' : (0:ℝ) < d := by exact_mod_cast (mem_Ico.mp hd).1
    have hq' : (0:ℝ) < q := by exact_mod_cast (mem_Ico.mp hq).1
    have he := arc_center_separation (mem_range.mp ha') (mem_range.mp hb') hc hc' hn
    have hbound : W.width + |t| ≤ ‖arcCenter q a - arcCenter d b‖ :=
      ht.trans ((one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Ico.mp hd).2.le) hq'.le)).trans he)
    have htri := norm_sub_le_norm_sub_add_norm_sub (arcCenter q a) x (arcCenter d b)
    have htx : ‖arcCenter q a - x‖ ≤ |t| := by
      simp only [x,sub_add_cancel_left,norm_neg,AddCircle.norm_eq,inv_one,one_mul,mul_one]
      simpa [← Real.distInt_def] using Real.distInt_le_abs_sub_int t 0
    rw [translatedTent_apply,tentSignal_apply,max_eq_left
      (sub_nonpos.mpr ((one_le_div W.width_pos).mpr (by linarith)))]
    simp
  rw [majorMultiplier_apply, sum_eq_single_of_mem q hq]
  · rw [sum_eq_single_of_mem a ha]
    · simp
    · exact fun b hb hn => hz q hq b hb (by simp [Ne.symm hn])
  · intro d hd hn
    exact sum_eq_zero fun b hb => hz d hd b hb (by simp [Ne.symm hn])

private theorem small_arc_multiplier (W : Window) (hw : W.width ≤ 1/2)
    {q a : ℕ} (hq : q ∈ Ico 1 W.Q) (ha : a ∈ (range q).filter (Nat.Coprime · q))
    (t : ℝ) (ht : W.width + |t| ≤ 1 / ((q:ℝ)*W.Q)) :
    let m := minorMultiplier W (hw.trans (by norm_num)) (arcCenter q a + (t : AddCircle (1:ℝ)))
    ‖m‖ ≤ 1 ∧ ‖m‖ * W.width ≤ |t| := by
  dsimp only
  rw [minorMultiplier_eq_one_sub_majorMultiplier W hw,ContinuousMap.sub_apply,
    ContinuousMap.one_apply,small_arc_tent_only W hq ha t ht,tentSignal_apply,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hw' := W.width_pos
  have ht' : ‖(t : AddCircle (1:ℝ))‖ ≤ |t| := by
    rw [AddCircle.norm_eq]
    simpa [Real.distInt_def] using Real.distInt_le_abs_sub_int t 0
  let b := ‖(t : AddCircle (1:ℝ))‖ / W.width
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b * W.width ≤ |t| := by rw [show b = _ from rfl, div_mul_cancel₀ _ hw'.ne']; exact ht'
  change |1-max 0 (1-b)| ≤ 1 ∧ |1-max 0 (1-b)| * W.width ≤ |t|
  rcases le_total b 1 with h|h
  · rw [max_eq_right (by linarith : 0 ≤ 1-b), sub_sub_cancel,abs_of_nonneg hb]
    exact ⟨h,hb'⟩
  · rw [max_eq_left (by linarith : 1-b ≤ 0),sub_zero,abs_one,one_mul]
    exact ⟨le_rfl, (le_mul_of_one_le_left hw'.le h).trans hb'⟩

/-- Both integrals in Theorem 7.3, on arbitrary measurable small arcs
where the pointwise estimate and the spacing inequality hold. -/
theorem small_arc_energy (W : Window) (hw : W.width ≤ 1/2)
    (A : ℕ → ℕ → Set ℝ) (hA : ∀ q a, MeasurableSet (A q a))
    (Z : AddCircle (1:ℝ) → ℂ) (D : ℝ) (hd : 0 ≤ D)
    (harc : ∀ q ∈ Ico 1 W.Q, ∀ a ∈ (range q).filter (Nat.Coprime · q),
      ∀ t ∈ A q a, W.width + |t| ≤ 1 / ((q:ℝ)*W.Q))
    (hz : ∀ q ∈ Ico 1 W.Q, ∀ a ∈ (range q).filter (Nat.Coprime · q),
      ∀ t ∈ A q a, t ≠ 0 →
      ‖Z (arcCenter q a + (t : AddCircle (1:ℝ)))‖ ≤ D / (Real.sqrt q * |t|)) :
    let m := minorMultiplier W (hw.trans (by norm_num))
    (∑ q ∈ Ico 1 W.Q, ∑ a ∈ (range q).filter (Nat.Coprime · q),
      ∫ t in A q a, ‖m (arcCenter q a + (t : AddCircle (1:ℝ))) *
        Z (arcCenter q a + (t : AddCircle (1:ℝ)))‖^2) ≤
      W.Q * (2 * Real.pi * D^2 / W.width) := by
  intro m
  let B := 2 * Real.pi * D^2 / W.width
  have hw' := W.width_pos
  have hB : 0 ≤ B := by unfold B; positivity
  have hcount {s : Finset ℕ} {n : ℕ} (h : s.card ≤ n) :
      ∑ _i ∈ s, B ≤ (n:ℝ)*B := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hB
  refine le_trans (b := ∑ _q ∈ Ico 1 W.Q, B) (sum_le_sum ?_) (hcount (by simp))
  intro q hq
  have hq' : (0:ℝ) < q := by exact_mod_cast (mem_Ico.mp hq).1
  let I := (range q).filter (Nat.Coprime · q)
  refine le_trans (b := ∑ _a ∈ I, B/q) (sum_le_sum ?_) ?_
  · intro a ha
    have ht (t : ℝ) (h : t ∈ A q a) := small_arc_multiplier W hw hq ha t (harc q hq a ha t h)
    refine (minor_arc_integral (A q a) (hA q a) W.width (D / Real.sqrt q) hw' (by positivity)
      (fun t => m (arcCenter q a + (t : AddCircle (1:ℝ))))
      (fun t => Z (arcCenter q a + (t : AddCircle (1:ℝ))))
      (fun t h => (ht t h).1) (fun t h => (ht t h).2) ?_).trans_eq ?_
    · intro t h hn
      simpa only [div_eq_mul_inv,mul_inv,mul_assoc] using hz q hq a ha t h hn
    · unfold B
      rw [div_pow, Real.sq_sqrt hq'.le]
      ring
  · rw [← sum_div, div_le_iff₀ hq', mul_comm B]
    exact hcount ((card_filter_le _ _).trans_eq (card_range q))

end Kontorovich.ApollonianLocalGlobal
