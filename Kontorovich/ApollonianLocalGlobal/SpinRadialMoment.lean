module

public import Kontorovich.ApollonianLocalGlobal.SpinTest
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! BK §5.1. Integrate the matrix-coefficient decay over a Frobenius annulus. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory
open scoped Classical

theorem continuous_bisectorFrobeniusSq : Continuous (bisectorFrobeniusSq : BKSpinGroup → ℝ) := by
  change Continuous (fun g : BKSpinGroup => ∑ i, ∑ j, Complex.normSq (g i j))
  simp only [← Complex.sq_norm]
  fun_prop

private theorem spin_entry_normSq_le (g : BKSpinGroup) (i j : Fin 2) :
    ‖g i j‖^2 ≤ bisectorFrobeniusSq g := by
  rw [Complex.sq_norm]
  exact (Finset.single_le_sum (f := fun k => Complex.normSq (g i k))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun l => ∑ k, Complex.normSq (g l k))
      (fun l _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i))

theorem bisectorFrobeniusSq_pos (g : BKSpinGroup) : 0 < bisectorFrobeniusSq g := by
  by_contra! h
  have he (i j : Fin 2) : g i j = 0 := by
    apply norm_eq_zero.mp
    have hh := (spin_entry_normSq_le g i j).trans h
    nlinarith only [hh, norm_nonneg (g i j)]
  have hd := g.det_coe
  rw [Matrix.det_fin_two] at hd
  change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at hd
  simp [he] at hd

theorem isCompact_spin_radial_le (R : ℝ) :
    IsCompact {g : BKSpinGroup | bisectorFrobeniusSq g ≤ R} := by
  let B : Set BisectorMatrix := {X | ∀ i j, X i j ∈ Metric.closedBall (0 : ℂ) (Real.sqrt R)}
  have hB : IsCompact B := isCompact_pi_infinite (fun _ : Fin 2 =>
    isCompact_pi_infinite (fun _ : Fin 2 => isCompact_closedBall (0 : ℂ) (Real.sqrt R)))
  have hpre := (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isCompact_preimage hB
  refine hpre.of_isClosed_subset (isClosed_le continuous_bisectorFrobeniusSq continuous_const) ?_
  intro g hg i j
  change dist (g.val i j) 0 ≤ Real.sqrt R
  rw [dist_zero_right]
  exact Real.le_sqrt_of_sq_le ((spin_entry_normSq_le (g : BKSpinGroup) i j).trans hg)

private theorem bkMixingDecay_eq_radial (Θ : ℝ) (g : BKSpinGroup) :
    bkMixingDecay Θ g = bisectorFrobeniusSq g ^ (Θ-2) := by
  have hsum : (∑ i, ∑ j, ‖g i j‖^2) = bisectorFrobeniusSq g := by
    simp [bisectorFrobeniusSq, Complex.sq_norm]
  rw [bkMixingDecay, bkFrobenius, hsum, ← Real.rpow_div_two_eq_sqrt _ (bisectorFrobeniusSq_pos g).le]
  rw [show -2*(2-Θ)/2 = Θ-2 by ring]

private theorem spinAnnulus_mixing_moment (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {Θ Y M : ℝ} (hΘ : Θ ≤ 2) (hY : 0 < Y)
    (hvol : μ.real {g | bisectorFrobeniusSq g < 2 * Y} ≤ M * Y^2) :
    Integrable (fun g => spinAnnulus Y g * bkMixingDecay Θ g) μ ∧
      (∫ g, spinAnnulus Y g * bkMixingDecay Θ g ∂μ) ≤ M * Y^Θ := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let S : Set BKSpinGroup := {g | Y ≤ bisectorFrobeniusSq g ∧ bisectorFrobeniusSq g < 2*Y}
  let B : Set BKSpinGroup := {g | bisectorFrobeniusSq g < 2*Y}
  let C := Y^(Θ-2)
  let F (g : BKSpinGroup) := spinAnnulus Y g * bkMixingDecay Θ g
  let G := S.indicator (fun _ => C)
  have hc : 0 ≤ C := Real.rpow_nonneg hY.le _
  have hs : MeasurableSet S := (measurableSet_le measurable_const
    continuous_bisectorFrobeniusSq.measurable).inter (measurableSet_lt
      continuous_bisectorFrobeniusSq.measurable measurable_const)
  have hSB : S ⊆ B := fun _ h => h.2
  have hBC : B ⊆ {g | bisectorFrobeniusSq g ≤ 2*Y} := by
    intro g hg
    exact (show bisectorFrobeniusSq g < 2*Y from hg).le
  have hB : μ B < ⊤ := (measure_mono hBC).trans_lt
    (isCompact_spin_radial_le (2*Y)).measure_lt_top
  have hG : Integrable G μ := by
    change Integrable (S.indicator (fun _ => C)) μ
    rw [integrable_indicator_iff hs]
    let _ : IsFiniteMeasure (μ.restrict S) :=
      isFiniteMeasure_restrict.mpr ((measure_mono hSB).trans_lt hB).ne
    exact integrable_const C
  have hd : Measurable (bkMixingDecay Θ) := by
    rw [show bkMixingDecay Θ = (fun g : BKSpinGroup => bisectorFrobeniusSq g ^ (Θ-2)) from
      funext (bkMixingDecay_eq_radial Θ)]
    exact (continuous_bisectorFrobeniusSq.rpow_const
      (fun g => Or.inl (bisectorFrobeniusSq_pos g).ne')).measurable
  have hFdef : F = S.indicator (bkMixingDecay Θ) := by
    funext g
    simp only [F, spinAnnulus, Set.indicator, S, Set.mem_ofPred_eq]
    split <;> simp
  have hbounds (g : BKSpinGroup) : 0 ≤ F g ∧ F g ≤ G g := by
    rw [hFdef]
    by_cases h : g ∈ S
    · simp only [G, Set.indicator_of_mem h, bkMixingDecay_eq_radial]
      exact ⟨Real.rpow_nonneg (bisectorFrobeniusSq_pos g).le _,
        Real.rpow_le_rpow_of_nonpos hY h.1 (sub_nonpos.mpr hΘ)⟩
    · simp [G, Set.indicator_of_notMem h]
  have hF : Integrable F μ := hG.mono' (by rw [hFdef]; exact (hd.indicator hs).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbounds g).1]
      exact (hbounds g).2)
  refine ⟨hF, (integral_mono hF hG (fun g => (hbounds g).2)).trans ?_⟩
  calc
    (∫ g, G g ∂μ) = μ.real S * C := integral_indicator_const C hs
    _ ≤ (M * Y^2) * C := mul_le_mul_of_nonneg_right
      ((measureReal_mono hSB hB.ne).trans hvol) hc
    _ = M * Y^Θ := by
      dsimp [C]
      rw [mul_assoc, ← Real.rpow_two, ← Real.rpow_add hY, show 2+(Θ-2) = Θ by ring]

theorem spinAnnulus_mixing_moment_le (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {Θ Y M δ α : ℝ} (hΘ : Θ ≤ 2) (hY : 1 ≤ Y) (hm : 0 ≤ M) (he : Θ ≤ δ-α)
    (hvol : μ.real {g | bisectorFrobeniusSq g < 2 * Y} ≤ M * Y^2) :
    Integrable (fun g => spinAnnulus Y g * bkMixingDecay Θ g) μ ∧
      (∫ g, spinAnnulus Y g * bkMixingDecay Θ g ∂μ) ≤ M * Y^(δ-α) := by
  obtain ⟨hi, hI⟩ := spinAnnulus_mixing_moment μ hΘ (zero_lt_one.trans_le hY) hvol
  exact ⟨hi, hI.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY he) hm)⟩

end Kontorovich.ApollonianLocalGlobal
