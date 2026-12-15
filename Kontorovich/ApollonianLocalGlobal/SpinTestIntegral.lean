module
public import Kontorovich.ApollonianLocalGlobal.SpinBumpMass
public import Kontorovich.ApollonianLocalGlobal.SpinTest

/-! Compact radial support makes all three coefficient integrals in
the two applications of (5.10) absolutely convergent. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory CircleMethod
open scoped InnerProductSpace Classical

local instance spinTestBorel : BorelSpace BKSpinGroup := ⟨rfl⟩

private theorem spinQuad_continuous (v : Quad) (i : Fin 4) :
    Continuous (fun g : BKSpinGroup => spinQuad v g i) := by
  let X (g : BKSpinGroup) := bisectorHyperbolicAction g (GaussianInt.toComplex.mapMatrix (spinForm v))
  have hc (j k) : Continuous (fun g => X g j k) := by
    unfold X bisectorHyperbolicAction
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two]
    fun_prop
  have he (g) : bisectorHyperbolicAction g (GaussianInt.toComplex.mapMatrix (spinForm v)) = X g := rfl
  simp only [spinQuad,he]
  fin_cases i <;> simp <;> fun_prop

theorem spinAnnulus_measurable (Y : ℝ) : Measurable (spinAnnulus Y) := by
  have hm := continuous_bisectorFrobeniusSq.measurable
  exact Measurable.ite ((measurableSet_le measurable_const hm).inter
    (measurableSet_lt hm measurable_const)) measurable_const measurable_const

theorem spinTest_measurable (s : Seed) (σ : Equiv.Perm (Fin 4)) (T Y : ℝ)
    (p : ℕ × ℕ) (β : ℝ) (a : bkAppendixGroup) : Measurable (spinTest s σ T Y p β a) := by
  let m (g : BKSpinGroup) := bkAppendixSpinEmbedding a.val*g
  have hc (i) : Continuous (fun g => spinQuad s.bend (m g) i) :=
    (spinQuad_continuous _ _).comp (continuous_const.mul continuous_id)
  have he : Continuous (fun g => spinCellValue s σ p (m g)) := by
    simp only [spinCellValue,linearValue,Function.comp_apply]
    fun_prop
  have hm : Measurable (fun g => stdExp (-(spinCellValue s σ p (m g)*β))) := by
    apply Continuous.measurable
    simp only [stdExp_def]
    fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const (hc (σ 0)).measurable)
    ((Complex.continuous_ofReal.measurable.comp (spinAnnulus_measurable Y)).mul hm) measurable_const

theorem spin_annular_integrable (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (Y : ℝ) (f w : BKSpinGroup → ℂ) (hf : Measurable f)
    (hn : ∀ g, ‖f g‖ ≤ spinAnnulus Y g) (hw : Continuous w) :
    Integrable (fun g => f g * w g) μ := by
  let S := {g : BKSpinGroup | bisectorFrobeniusSq g ≤ 2*Y}
  have hs : IsCompact S := isCompact_spin_radial_le _
  have hi := (hw.norm.continuousOn.integrableOn_compact (μ := μ) hs).integrable_indicator hs.measurableSet
  apply hi.mono' (hf.mul hw.measurable).aestronglyMeasurable
  filter_upwards with g
  ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); rw [norm_mul])
  refine (mul_le_mul_of_nonneg_right (hn g) (norm_nonneg _)).trans ?_
  unfold spinAnnulus
  split
  · next h => rw [Set.indicator_of_mem (show g ∈ S from h.2.le),one_mul]
  · rw [zero_mul]
    exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _

theorem SpinSmoothPair.coefficient_continuous {μ : Measure BKSpinGroup} [μ.IsHaarMeasure]
    {q : ℕ} (P : SpinSmoothPair q μ) : Continuous P.coefficient := by
  exact ((spinRegular q μ).strong_continuous P.x.v).inner continuous_const

theorem SpinSmoothPair.ground_continuous {μ : Measure BKSpinGroup} [μ.IsHaarMeasure]
    {q : ℕ} (P : SpinSmoothPair q μ) (φ : BKH3Coordinates → ℝ) : Continuous (P.ground φ) := by
  unfold SpinSmoothPair.ground
  dsimp only
  exact ((spinRegular q μ).strong_continuous _).inner continuous_const

theorem spin_kernel_scaled (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ r₀ →
      ∃ Z : SpinKernel μ, Z.B = spinSmallBall (ξ/128) ∧ Z.base.size ≤ C*ξ^(-(5:ℝ)) := by
  obtain ⟨C,r₀,hC,hr,hr',h⟩ := spin_bump_order_five μ
  refine ⟨C*128^5,r₀,by positivity,hr,hr',?_⟩
  intro ξ hξ hξ'
  obtain ⟨K,hK,hs,_⟩ := h (ξ/128) (by positivity) (by linarith)
  refine ⟨K,hK,hs.trans_eq ?_⟩
  rw [Real.rpow_neg (by positivity),Real.rpow_neg hξ.le,
    show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_natCast]
  field_simp

theorem spinAnnulus_norm (Y : ℝ) (g : BKSpinGroup) :
    ‖(spinAnnulus Y g : ℂ)‖ ≤ spinAnnulus Y g := by
  unfold spinAnnulus
  split <;> simp

end Kontorovich.ApollonianLocalGlobal
