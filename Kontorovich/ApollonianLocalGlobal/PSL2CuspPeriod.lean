module

public import Kontorovich.ApollonianLocalGlobal.PSL2CuspSlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rank-one cusp estimate for any real translation period at least one. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set

theorem ps_l2_rank_one_from_period_slice {δ : ℝ} (hδ : 1 / 2 < δ) (d : ℝ) (hd : 1 ≤ d)
    (ν : Measure BisectorSphere) (hν : ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1)
    (σ : Measure (ℝ × ℝ)) [IsFiniteMeasure σ]
    (hsplit : psL2CuspMeasure δ ν =
      Measure.sum (fun n : ℤ => Measure.map (fun x => x + ((n : ℝ) * d, 0)) σ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : BKH3Coordinates, 1 ≤ z.2 →
      psPoissonIntegral δ ν z ≤ (σ.real univ * B) * z.2 ^ (1 - δ) := by
  obtain ⟨B, hB, hseries⟩ := ps_l2_rank_one_poisson_series hδ
  refine ⟨B, hB, fun z hy => ?_⟩
  have hy' : 0 < z.2 := zero_lt_one.trans_le hy
  have hd' : 0 < d := zero_lt_one.trans_le hd
  rw [mul_assoc]
  refine ps_l2_poisson_of_translation_slice δ ν hν σ (fun n : ℤ => ((n : ℝ) * d, 0))
    hsplit hy' (by positivity) ?_
  filter_upwards with x
  let a := (x.1 - z.1.re) / d
  let t := z.1.im - x.2
  let e : ℤ ≃ ℤ :=
    ⟨fun n => n + ⌊a⌋, fun n => n - ⌊a⌋, fun n => add_sub_cancel_right n _, fun n => sub_add_cancel n _⟩
  let F (n : ℤ) := psL2CuspTerm δ z.2 (((n : ℝ) + a) ^ 2 + t ^ 2)
  let G (n : ℤ) := psL2CuspAt δ z (x + ((n : ℝ) * d, 0))
  let g (n : ℤ) := psL2CuspTerm δ z.2 (((n : ℝ) + Int.fract a) ^ 2 + t ^ 2)
  have hfrac : Int.fract a ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have h := hseries (d := t) hy hfrac
  have he : F = g ∘ e := by
    funext n
    simp only [F, g, e, Function.comp_apply, Equiv.coe_fn_mk, Int.cast_add, Int.fract]
    congr 1
    ring
  have hF : Summable F := by
    rw [he, e.summable_iff]
    exact h.1
  have hFsum : (∑' n, F n) ≤ B * z.2 ^ (1 - δ) := by
    rw [he]
    simpa only [Function.comp_def, e.tsum_eq] using h.2
  have halign : d * a = x.1 - z.1.re := by
    dsimp [a]
    field_simp [hd'.ne']
  have hdom (n : ℤ) : G n ≤ F n := by
    have hshift : z.1.re - (x.1 + (n : ℝ) * d) = -(d * ((n : ℝ) + a)) := by
      linear_combination halign
    have hd2 : 1 ≤ d ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hd 2
    have hsquare : ((n : ℝ) + a) ^ 2 ≤ (z.1.re - (x.1 + (n : ℝ) * d)) ^ 2 := by
      rw [hshift, neg_sq, mul_pow]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hd2
        (sq_nonneg ((n : ℝ) + a))
    simp only [G, psL2CuspAt, Prod.fst_add, Prod.snd_add, add_zero]
    change psL2CuspTerm δ z.2 ((z.1.re - (x.1 + (n : ℝ) * d)) ^ 2 + t ^ 2) ≤ F n
    unfold F psL2CuspTerm
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    exact div_le_div_of_nonneg_left hy'.le (by positivity)
      (add_le_add (add_le_add hsquare le_rfl) le_rfl)
  have hG := Summable.of_nonneg_of_le (fun n => by unfold G psL2CuspAt psL2CuspTerm; positivity)
    hdom hF
  exact ⟨hG, (hG.tsum_le_tsum hdom hF).trans hFsum⟩

end Kontorovich.ApollonianLocalGlobal
