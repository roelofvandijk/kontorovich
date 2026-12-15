module

public import Kontorovich.ApollonianLocalGlobal.MixingRepCHH
import all Kontorovich.ApollonianLocalGlobal.MixingRepCHH
import Kontorovich.ApollonianLocalGlobal.MixingRepSpherical
import TauCeti.RepresentationTheory.SU2.Exhaustion
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! BK (4.7). The diagonal generator on the compact type of degree n has weights bounded by n. -/
noncomputable section
namespace Kontorovich.ApollonianLocalGlobal

open Finset MeasureTheory
open scoped InnerProductSpace Matrix TensorProduct

local instance : BorelSpace BKSpinGroup := ⟨rfl⟩

local instance : BorelSpace bkRayleighCompactSubgroup := Subtype.borelSpace _

private def bkWeightTorus (t : ℝ) : bkRayleighCompactSubgroup :=
  ⟨bkKCurve 0 t, bkKCurve_mem_compact 0 t⟩

private def bkWeightFrequency (n : ℕ) (i : Fin (n + 1)) : ℂ :=
  -(TauCeti.SU2.weight n i : ℂ) * Complex.I

private def bkWeightCoefficient (n : ℕ) (i : Fin (n + 1))
    (k : bkRayleighCompactSubgroup) : ℂ :=
  TauCeti.SU2.symPowerModel n (bkCHHSU2Equiv k) (EuclideanSpace.single i 1) i

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private def bkWeightVector (ρ : BKUnitaryAction V) (n : ℕ) (v : V) (i : Fin (n + 1)) : V :=
  ((n : ℂ) + 1) • ∫ k, bkWeightCoefficient n i k • ρ.operator k.val v ∂bkCHHKHaar

local instance : CompactSpace bkRayleighCompactSubgroup :=
  isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup

local instance (priority := low) {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] : NormedSpace ℝ W :=
  NormedSpace.restrictScalars ℝ ℂ W

private theorem bkWeightTorus_identify (t : ℝ) :
    bkCHHSU2Equiv (bkWeightTorus t) = TauCeti.SU2.torusExp t := by
  apply Subtype.ext
  change ((bkKCurve 0 t : BKSpinGroup) : BisectorMatrix) = _
  rw [TauCeti.SU2.coe_torusExp]
  have hneg : Complex.exp (-((t : ℂ) * Complex.I)) =
      (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  apply Matrix.ext
  intro i j
  (fin_cases i <;> fin_cases j <;>
    simp [bkKCurve, bkKMatrix, hneg, Complex.exp_mul_I, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring_nf; (· simp; ring))

private theorem bkWeightEquiv_apply (n : ℕ) (i : Fin (n + 1)) :
    ∀ x, TauCeti.SU2.weightEquiv n x i = (TauCeti.SU2.weightBasis n).repr x i := by
  intro x
  have h : (EuclideanSpace.projₗ i).comp (TauCeti.SU2.weightEquiv n).toLinearMap =
      (TauCeti.SU2.weightBasis n).coord i := by
    apply (TauCeti.SU2.weightBasis n).ext
    intro j
    change TauCeti.SU2.weightEquiv n (TauCeti.SU2.weightBasis n j) i =
      (TauCeti.SU2.weightBasis n).repr (TauCeti.SU2.weightBasis n j) i
    rw [TauCeti.SU2.weightEquiv_weightBasis, Module.Basis.repr_self_apply]
    simp [PiLp.single_apply, eq_comm]
  exact DFunLike.congr_fun h x

private theorem bkWeightCoefficient_sum (n : ℕ) (k : bkRayleighCompactSubgroup) :
    ∑ i, bkWeightCoefficient n i k = (bkSU2Char n k : ℂ) := by
  rw [bkCHHSU2Char_eq_symPower, ← TauCeti.SU2.character_symPowerModel,
    ContRepresentation.character_apply_eq_sum_inner _ _ (EuclideanSpace.basisFun _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [bkWeightCoefficient, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

private theorem bkWeightCoefficient_translate (n : ℕ) (i : Fin (n + 1)) (t : ℝ)
    (k : bkRayleighCompactSubgroup) :
    bkWeightCoefficient n i (bkWeightTorus (-t) * k) =
      Complex.exp ((t : ℂ) * bkWeightFrequency n i) * bkWeightCoefficient n i k := by
  simp only [bkWeightCoefficient, map_mul, bkWeightTorus_identify,
    mul_apply_eq_comp, TauCeti.SU2.symPowerModel_apply, TauCeti.SU2.weightEquiv_symm_single,
    bkWeightEquiv_apply, LinearEquiv.symm_apply_apply]
  rw [TauCeti.SU2.torusExp_def, TauCeti.SU2.weightBasis_repr_symPower_torusHom,
    Circle.coe_exp, ← Complex.exp_int_mul]
  congr 2
  push_cast
  unfold bkWeightFrequency
  ring

private theorem bkWeightVector_sum {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) (n : ℕ) (v : V) :
    ∑ i, bkWeightVector ρ n v i = bkKTypeProj ρ n v := by
  have : BorelSpace BKSpinGroup := ⟨rfl⟩
  have : BorelSpace bkRayleighCompactSubgroup := Subtype.borelSpace _
  have : CompactSpace bkRayleighCompactSubgroup :=
    isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup
  have hc (i : Fin (n + 1)) : Continuous (bkWeightCoefficient n i) :=
    (EuclideanSpace.proj i).continuous.comp
      (((TauCeti.SU2.continuous_symPowerModel n).comp bkCHHSU2Equiv.continuous).clm_apply continuous_const)
  have hi (i : Fin (n + 1)) :
      MeasureTheory.Integrable (fun k : bkRayleighCompactSubgroup =>
        bkWeightCoefficient n i k • ρ.operator k.val v) bkCHHKHaar :=
    ((hc i).smul ((ρ.strong_continuous v).comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [bkWeightVector, ← Finset.smul_sum]
  change ((n : ℂ) + 1) • (∑ i, ∫ k, bkWeightCoefficient n i k • ρ.operator k.val v ∂bkCHHKHaar) =
    ((n : ℂ) + 1) • (∫ k, (bkSU2Char n k : ℂ) • ρ.operator k.val v ∂bkCHHKHaar)
  rw [← MeasureTheory.integral_finsetSum _ (fun i _ => hi i)]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with k
  rw [← Finset.sum_smul, bkWeightCoefficient_sum]

private theorem bkWeightVector_orbit {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) (n : ℕ) (v : V)
    (i : Fin (n + 1)) (t : ℝ) :
    ρ.operator (bkKCurve 0 t) (bkWeightVector ρ n v i) =
      Complex.exp ((t : ℂ) * bkWeightFrequency n i) • bkWeightVector ρ n v i := by
  have : BorelSpace BKSpinGroup := ⟨rfl⟩
  have : BorelSpace bkRayleighCompactSubgroup := Subtype.borelSpace _
  have : SecondCountableTopology BKSpinGroup := by
    let _ : SecondCountableTopology BisectorMatrix :=
      inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
    exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology
  have : SecondCountableTopology bkRayleighCompactSubgroup :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let L := (ρ.operator (bkKCurve 0 t)).toLinearIsometry
  unfold bkWeightVector
  rw [map_smul]
  change ((n : ℂ) + 1) • L (∫ k, bkWeightCoefficient n i k • ρ.operator k.val v ∂bkCHHKHaar) =
    Complex.exp ((t : ℂ) * bkWeightFrequency n i) •
      (((n : ℂ) + 1) • ∫ k, bkWeightCoefficient n i k • ρ.operator k.val v ∂bkCHHKHaar)
  rw [smul_comm (Complex.exp _) ((n : ℂ) + 1), ← L.integral_comp_comm]
  congr 1
  rw [← MeasureTheory.integral_mul_left_eq_self _ (bkWeightTorus (-t)),
    ← MeasureTheory.integral_smul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with k
  rw [bkWeightCoefficient_translate, Subgroup.coe_mul, map_smul, mul_smul]
  simp only [L, LinearIsometryEquiv.coe_toLinearIsometry, bkWeightTorus]
  rw [← ρ.map_mul, ← mul_assoc, ← bkKCurve_add, add_neg_cancel, bkKCurve_zero, one_mul]

private theorem bkWeight_norm_sum_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι] (a : ι → V)
    (ha : Pairwise fun i j => inner ℂ (a i) (a j) = 0) :
    ‖∑ i, a i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
  classical
  have hi (x : V) : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rw [← Complex.ofReal_inj, ← hi]
  simp only [Complex.ofReal_sum, ← hi, sum_inner]
  refine Finset.sum_congr rfl fun i hi' => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · intro j _ hj
    exact ha hj.symm
  · intro h
    exact (h hi').elim

/-- The diagonal infinitesimal generator on the compact type of degree `n` has norm at most `n`. -/
public theorem bkKDerivative_zero_norm_le_of_type
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (n : ℕ) (v : V) (hproj : bkKTypeProj ρ n v = v) :
    ‖bkKDerivative ρ 0 v‖ ≤ (n : ℝ) * ‖v‖ := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  let u := bkWeightVector ρ n v
  let ω := bkWeightFrequency n
  have hsum : ∑ i, u i = v := (bkWeightVector_sum ρ n v).trans hproj
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 :=
    Complex.ofRealCLM.hasDerivAt
  have hdu (i : Fin (n + 1)) :
      HasDerivAt (fun t : ℝ => ρ.operator (bkKCurve 0 t) (u i)) (ω i • u i) 0 := by
    simp only [u, bkWeightVector_orbit]
    simpa only [one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, u, ω] using
      ((hc.mul_const (ω i)).cexp.smul_const (u i))
  have horbit : (fun t : ℝ => ρ.operator (bkKCurve 0 t) v) =
      fun t => ∑ i, ρ.operator (bkKCurve 0 t) (u i) := by
    funext t
    rw [← hsum, map_sum]
  have hd : bkKDerivative ρ 0 v = ∑ i, ω i • u i := by
    rw [bkKDerivative, horbit]
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hdu i)).deriv
  have hu : Pairwise fun i j => inner ℂ (u i) (u j) = 0 := by
    intro i j hij
    have hs := bkKDerivative_skew_adjoint ρ 0 (hdu i).differentiableAt (hdu j).differentiableAt
    unfold bkKDerivative at hs
    rw [(hdu i).deriv, (hdu j).deriv, inner_smul_left, inner_smul_right] at hs
    have hc' : starRingEnd ℂ (ω i) = -ω i := by simp [ω, bkWeightFrequency, Complex.conj_I]
    rw [hc'] at hs
    have he : (ω i - ω j) * inner ℂ (u i) (u j) = 0 := by linear_combination -hs
    have hne : ω i ≠ ω j := by
      intro hh
      apply hij
      apply TauCeti.SU2.weight_injective n
      change bkWeightFrequency n i = bkWeightFrequency n j at hh
      unfold bkWeightFrequency at hh
      have hh' := neg_injective (mul_right_cancel₀ Complex.I_ne_zero hh)
      exact_mod_cast hh'
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)
  have hω : Pairwise fun i j => inner ℂ (ω i • u i) (ω j • u j) = 0 :=
    fun i j hij => by simp [inner_smul_left, inner_smul_right, hu hij]
  have hw (i : Fin (n + 1)) : ‖ω i‖ ≤ (n : ℝ) := by
    change ‖bkWeightFrequency n i‖ ≤ _
    rw [bkWeightFrequency, norm_mul, Complex.norm_I, norm_neg, mul_one, Complex.norm_intCast,
      TauCeti.SU2.weight_def]
    have hi : (i.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hi₀ : 0 ≤ (i.val : ℝ) := by positivity
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [hd, bkWeight_norm_sum_sq _ hω, mul_pow, ← hsum, bkWeight_norm_sum_sq _ hu, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw i) 2) (sq_nonneg _)

end Kontorovich.ApollonianLocalGlobal
