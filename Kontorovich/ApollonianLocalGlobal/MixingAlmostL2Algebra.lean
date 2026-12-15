module

public import Kontorovich.ApollonianLocalGlobal.MixingRepCHH
import all Kontorovich.ApollonianLocalGlobal.MixingRepCHH
import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
import TauCeti.MeasureTheory.Group.Convolution.Pointwise
import TauCeti.MeasureTheory.Group.Convolution.Support
import TauCeti.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Compactly supported convolution in the norm proof of CHH Theorem 1. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set Function
open scoped InnerProductSpace Pointwise ComplexConjugate ENNReal

universe u

local instance : BorelSpace BKSpinGroup := ⟨rfl⟩
local instance : LocallyCompactSpace BKSpinGroup := by
  let _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace
local instance : SecondCountableTopology BKSpinGroup := by
  let _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology

/-- Left convolution with the fixed Haar measure. -/
def BKTestFun.almostL2Conv (f g : BKTestFun) : BKTestFun where
  toFun x := ∫ y, f y * g (y⁻¹*x) ∂bkCHHHaar
  continuous' := by
    refine TauCeti.continuous_integral_of_compact_support bkCHHHaar f.compact' ?_ ?_
    · exact (f.continuous'.comp continuous_snd).mul (g.continuous'.comp (continuous_snd.inv.mul continuous_fst))
    · intro x y h
      exact subset_tsupport _ (left_ne_zero_of_mul h)
  compact' := TauCeti.hasCompactSupport_integral_of_inv_mul_mem bkCHHHaar f.compact' g.compact'
      fun x y h => ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩

theorem BKTestFun.almostL2Conv_support (f g : BKTestFun) :
    support (f.almostL2Conv g) ⊆ support f * support g :=
  TauCeti.support_integral_subset_mul bkCHHHaar
    fun _ _ h => ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

/-- The involution for unimodular Haar measure. -/
def BKTestFun.almostL2Star (f : BKTestFun) : BKTestFun where
  toFun x := conj (f x⁻¹)
  continuous' := Complex.continuous_conj.comp (f.continuous'.comp continuous_inv)
  compact' := (f.compact'.comp_homeomorph (Homeomorph.inv BKSpinGroup)).comp_left (map_zero _)

theorem bkIntRep_almostL2Conv {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (f g : BKTestFun) :
    bkIntRep ρ (f.almostL2Conv g) = bkIntRep ρ f * bkIntRep ρ g := by
  ext v : 1
  let H (x y : BKSpinGroup) := (f y * g (y⁻¹*x)) • ρ.operator x v
  have hc : Continuous (Function.uncurry H) :=
    ((f.continuous'.comp continuous_snd).mul
      (g.continuous'.comp (continuous_snd.inv.mul continuous_fst))).smul
      ((ρ.strong_continuous v).comp continuous_fst)
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  have hs : HasCompactSupport (Function.uncurry H) :=
    TauCeti.hasCompactSupport_uncurry_of_inv_mul_mem f.compact' g.compact'
      fun x y h => ⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_smul h)),
        subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_smul h))⟩
  change (∫ x, (∫ y, f y * g (y⁻¹*x) ∂bkCHHHaar) • ρ.operator x v ∂bkCHHHaar) =
    ∫ y, f y • ρ.operator y (∫ z, g z • ρ.operator z v ∂bkCHHHaar) ∂bkCHHHaar
  simp_rw [← integral_smul_const]
  change (∫ x, ∫ y, H x y ∂bkCHHHaar ∂bkCHHHaar) = _
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport hs)]
  apply integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change _ = f y • (ρ.operator y).toLinearIsometry.toContinuousLinearMap _
  rw [← (ρ.operator y).toLinearIsometry.toContinuousLinearMap.integral_comp_comm
    (bkIntRep_integrable ρ g v), ← integral_smul]
  conv_lhs => rw [← integral_mul_left_eq_self _ y]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp [H, ρ.map_mul, mul_smul]

theorem bkIntRep_almostL2Star {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (f : BKTestFun) :
    bkIntRep ρ f.almostL2Star = (bkIntRep ρ f).adjoint := by
  let μ := bkCHHHaar
  let c : NNReal := Measure.haarScalarFactor μ.inv μ
  have hc : μ.inv = c • μ := Measure.isMulLeftInvariant_eq_smul μ.inv μ
  have hi : bkCHHHaar.IsInvInvariant := by
    constructor
    change μ.inv = μ
    have heq : μ = c ^ 2 • μ := by
      have hh : Measure.map Inv.inv (Measure.map Inv.inv μ) = c ^ 2 • μ := by
        rw [← Measure.inv_def μ, hc, Measure.map_smul _ continuous_inv.measurable.aemeasurable,
          ← Measure.inv_def μ, hc, smul_smul, pow_two]
      rw [Measure.map_map continuous_inv.measurable continuous_inv.measurable] at hh
      simpa only [inv_involutive, Involutive.comp_self, Measure.map_id] using hh
    let K : TopologicalSpace.PositiveCompacts BKSpinGroup := Classical.arbitrary _
    have hK0 := (Measure.measure_pos_of_nonempty_interior μ K.interior_nonempty).ne'
    have hKtop := (K.isCompact.measure_lt_top (μ := μ)).ne
    have hc' : ((c : ℝ≥0∞) ^ 2) * μ K = 1 ^ 2 * μ K := by
      conv_rhs => rw [heq]
      simp
    have hd : (c : ℝ≥0∞) = 1 :=
      (ENNReal.pow_right_strictMono two_ne_zero).injective
        ((ENNReal.mul_left_inj hK0 hKtop).1 hc')
    rw [hc, show c = 1 by exact_mod_cast hd, one_smul]
  let _ : bkCHHHaar.IsInvInvariant := hi
  ext v : 1
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪w, ∫ x, f.almostL2Star x • ρ.operator x v ∂bkCHHHaar⟫_ℂ =
    ⟪∫ x, f x • ρ.operator x w ∂bkCHHHaar, v⟫_ℂ
  rw [← integral_inner (bkIntRep_integrable ρ f.almostL2Star v) w,
    ← inner_conj_symm, ← integral_inner (bkIntRep_integrable ρ f w) v, ← integral_conj]
  conv_lhs => rw [← integral_inv_eq_self _ bkCHHHaar]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hu : ⟪w, ρ.operator x⁻¹ v⟫_ℂ = ⟪ρ.operator x w, v⟫_ℂ := by
    rw [← (ρ.operator x).inner_map_map, ← ρ.map_mul, mul_inv_cancel, ρ.map_one]
  simp only [inner_smul_right, BKTestFun.almostL2Star, inv_inv, hu,
    map_mul, inner_conj_symm]

/-- Realization of a compact test function in the regular Hilbert space. -/
def BKTestFun.almostL2Vector (f : BKTestFun) : Lp ℂ 2 bkCHHHaar :=
  (f.continuous'.memLp_of_hasCompactSupport f.compact').toLp f

theorem bkIntRep_leftReg_almostL2Conv (f g : BKTestFun) :
    (f.almostL2Conv g).almostL2Vector = bkIntRep bkLeftReg f g.almostL2Vector := by
  let hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hg : MemLp g 2 bkCHHHaar := g.continuous'.memLp_of_hasCompactSupport g.compact'
  have hc : MemLp (f.almostL2Conv g) 2 bkCHHHaar :=
    (f.almostL2Conv g).continuous'.memLp_of_hasCompactSupport (f.almostL2Conv g).compact'
  have hact (y : BKSpinGroup) (w : Lp ℂ 2 bkCHHHaar) :
      bkLeftReg.operator y w = Lp.leftTranslation bkCHHHaar 2 ℂ y w := by
    apply Lp.ext
    exact (bkCHHHaar.coeFn_leftRegular 2 y w).trans (Lp.coeFn_leftTranslation y w).symm
  have he := Lp.coeFn_convolutionL_toL1_toLp (hp := hp) f.integrable hg
  rw [Lp.convolutionL_toL1 f.integrable] at he
  apply Lp.ext
  change (hc.toLp _ : BKSpinGroup → ℂ) =ᵐ[bkCHHHaar]
    ((∫ y, f y • bkLeftReg.operator y (hg.toLp g) ∂bkCHHHaar : Lp ℂ 2 bkCHHHaar) : BKSpinGroup → ℂ)
  simp_rw [hact]
  exact hc.coeFn_toLp.trans (by ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true }) [Kontorovich.ApollonianLocalGlobal.BKTestFun.almostL2Conv]); simpa only [smul_eq_mul] using he.symm))

end Kontorovich.ApollonianLocalGlobal
