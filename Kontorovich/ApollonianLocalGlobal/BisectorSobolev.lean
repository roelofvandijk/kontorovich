module

public import Kontorovich.ApollonianLocalGlobal.MixingRepSpherical
import all Kontorovich.ApollonianLocalGlobal.MixingRepSpherical
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace Kontorovich.ApollonianLocalGlobal

open scoped InnerProductSpace

/-- Order-two Sobolev control of the weighted isotypic sum for every exponent below
`3 / 2`, with a constant depending only on the exponent. -/
theorem bkIsotypic_rpow_summable_and_tsum_le_sobolevTwo (r : ℝ) (hr : r < 3 / 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
        (ρ : BKUnitaryAction V) (v : V) (comp : ℕ → V),
        Pairwise (fun m n => ⟪comp m, comp n⟫_ℂ = 0) →
        (∀ m, ⟪comp m, v - bkCasimir ρ v⟫_ℂ =
          (((m : ℝ) + 1) ^ 2 : ℂ) * ⟪comp m, comp m⟫_ℂ) →
        Summable (fun m : ℕ => ((m : ℝ) + 1) ^ r * ‖comp m‖) ∧
          (∑' m : ℕ, ((m : ℝ) + 1) ^ r * ‖comp m‖) ≤ C * bkSobolevTwo ρ v := by
  let a : ℕ → ℝ := fun m => ((m : ℝ) + 1) ^ (r - 2)
  have hseries : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ ((r - 2) * 2)) := by
    have h := Real.summable_nat_rpow.mpr (show (r - 2) * 2 < -1 by linarith)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h
  have ha_sq (m : ℕ) : a m ^ 2 = ((m : ℝ) + 1) ^ ((r - 2) * 2) := by
    dsimp only [a]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have ha : Summable (fun m => a m ^ 2) := by
    simpa only [ha_sq] using hseries
  let A := ∑' m, a m ^ 2
  have hA : 0 ≤ A := tsum_nonneg fun _ => sq_nonneg _
  have hA1 : 0 < A + 1 := by linarith
  refine ⟨Real.sqrt (A + 1), Real.sqrt_pos.2 hA1, ?_⟩
  intro V _ _ ρ v comp horth hcas
  let b : ℕ → ℝ := fun m => ((m : ℝ) + 1) ^ 2 * ‖comp m‖
  have hsplit (m : ℕ) : ((m : ℝ) + 1) ^ r * ‖comp m‖ = a m * b m := by
    dsimp only [a, b]
    rw [← mul_assoc, ← Real.rpow_natCast _ 2, ← Real.rpow_add (by positivity)]
    norm_num
  have hsob := norm_sub_bkCasimir_le_sobolevTwo ρ v
  have hsob0 := (norm_nonneg _).trans hsob
  have hbound (s : Finset ℕ) :
      ∑ m ∈ s, ((m : ℝ) + 1) ^ r * ‖comp m‖ ≤ Real.sqrt (A + 1) * bkSobolevTwo ρ v := by
    have hb : ∑ m ∈ s, b m ^ 2 ≤ ‖v - bkCasimir ρ v‖ ^ 2 := by
      convert bkIsotypic_bessel ρ v comp horth hcas s using 1
      exact Finset.sum_congr rfl fun m _ => by dsimp [b]; ring
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq s a b
    have ha_bound : ∑ m ∈ s, a m ^ 2 ≤ A + 1 :=
      (ha.sum_le_tsum s (fun m _ => sq_nonneg (a m))).trans (by linarith)
    have h_fin_nonneg : 0 ≤ ∑ m ∈ s, ((m : ℝ) + 1) ^ r * ‖comp m‖ :=
      Finset.sum_nonneg fun _ _ => by positivity
    apply (sq_le_sq₀ h_fin_nonneg (mul_nonneg (Real.sqrt_nonneg _) hsob0)).1
    calc
      (∑ m ∈ s, ((m : ℝ) + 1) ^ r * ‖comp m‖) ^ 2
          ≤ (∑ m ∈ s, a m ^ 2) * (∑ m ∈ s, b m ^ 2) := by simpa only [hsplit] using hsq
      _ ≤ (A + 1) * bkSobolevTwo ρ v ^ 2 :=
        mul_le_mul ha_bound (hb.trans ((sq_le_sq₀ (norm_nonneg _) hsob0).2 hsob))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) hA1.le
      _ = (Real.sqrt (A + 1) * bkSobolevTwo ρ v) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hA1.le]
  have hsum := summable_of_sum_le (fun _ => by positivity) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩

end Kontorovich.ApollonianLocalGlobal
