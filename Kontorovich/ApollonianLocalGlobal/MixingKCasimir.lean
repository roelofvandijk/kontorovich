module

public import Kontorovich.ApollonianLocalGlobal.MixingKCasimirBasic
import all Kontorovich.ApollonianLocalGlobal.MixingKCasimirBasic
import all Kontorovich.ApollonianLocalGlobal.MixingRepSphericalLift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped InnerProductSpace

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

private theorem kCasimirSmooth_add (ρ : BKUnitaryAction V) {v w : V}
    (hv : bkSmoothVector ρ v) (hw : bkSmoothVector ρ w) : bkSmoothVector ρ (v + w) := by
  intro g
  obtain ⟨U, F, hU, hgU, hF, hFeq⟩ := hv g
  obtain ⟨W, G, hW, hgW, hG, hGeq⟩ := hw g
  refine ⟨U ∩ W, F + G, hU.inter hW, ⟨hgU, hgW⟩,
    (hF.mono Set.inter_subset_left).add (hG.mono Set.inter_subset_right), ?_⟩
  intro k hk
  simp only [Pi.add_apply, map_add, hFeq k hk.1, hGeq k hk.2]

private theorem kCasimirSmooth_smul (ρ : BKUnitaryAction V) (c : ℂ) {v : V}
    (hv : bkSmoothVector ρ v) : bkSmoothVector ρ (c • v) := by
  intro g
  obtain ⟨U, F, hU, hgU, hF, hFeq⟩ := hv g
  refine ⟨U, c • F, hU, hgU, contDiffOn_const.smul hF, ?_⟩
  intro k hk
  simp only [Pi.smul_apply, map_smul, hFeq k hk]

private theorem kCasimir_add (ρ : BKUnitaryAction V) {v w : V}
    (hv : bkSmoothVector ρ v) (hw : bkSmoothVector ρ w) :
    bkCasimir ρ (v + w) = bkCasimir ρ v + bkCasimir ρ w := by
  have hadd (i : Fin 3) {x y : V}
      (hx : bkSmoothVector ρ x) (hy : bkSmoothVector ρ y) :
      bkKDerivative ρ i (x + y) = bkKDerivative ρ i x + bkKDerivative ρ i y := by
    unfold bkKDerivative
    simp_rw [map_add]
    exact
      ((bkSmoothVector_kOrbit_differentiableAt ρ hx i).hasDerivAt.add
        (bkSmoothVector_kOrbit_differentiableAt ρ hy i).hasDerivAt).deriv
  unfold bkCasimir
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hadd i hv hw, hadd i (bkKDerivative_smooth ρ i hv) (bkKDerivative_smooth ρ i hw)]

private theorem kCasimir_smul (ρ : BKUnitaryAction V) (c : ℂ) {v : V}
    (hv : bkSmoothVector ρ v) : bkCasimir ρ (c • v) = c • bkCasimir ρ v := by
  have hsmul (i : Fin 3) {x : V} (hx : bkSmoothVector ρ x) :
      bkKDerivative ρ i (c • x) = c • bkKDerivative ρ i x := by
    unfold bkKDerivative
    simp_rw [map_smul]
    exact
      ((bkSmoothVector_kOrbit_differentiableAt ρ hx i).hasDerivAt.const_smul c).deriv
  unfold bkCasimir
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsmul i hv, hsmul i (bkKDerivative_smooth ρ i hv)]

theorem bkCasimir_smooth (ρ : BKUnitaryAction V) {v : V}
    (hv : bkSmoothVector ρ v) : bkSmoothVector ρ (bkCasimir ρ v) := by
  have hs (i : Fin 3) : bkSmoothVector ρ (bkKDerivative ρ i (bkKDerivative ρ i v)) :=
    bkKDerivative_smooth ρ i (bkKDerivative_smooth ρ i hv)
  unfold bkCasimir
  rw [Fin.sum_univ_three]
  exact kCasimirSmooth_add ρ (kCasimirSmooth_add ρ (hs 0) (hs 1)) (hs 2)

theorem bkKTypeProj_casimir [CompleteSpace V] (ρ : BKUnitaryAction V)
    (n : ℕ) {v : V} (hv : bkSmoothVector ρ v) :
    bkKTypeProj ρ n (bkCasimir ρ v) = -((n : ℂ) * ((n : ℂ) + 2)) • bkKTypeProj ρ n v := by
  let P := bkKTypeProj ρ n
  let eigenvalue : ℂ := -((n : ℂ) * ((n : ℂ) + 2))
  let q (x : V) := bkCasimir ρ x - eigenvalue • x
  have hq_add {x y : V} (hx : bkSmoothVector ρ x) (hy : bkSmoothVector ρ y) :
      q (x + y) = q x + q y := by
    dsimp only [q]
    rw [kCasimir_add ρ hx hy, smul_add, add_sub_add_comm]
  have hq_smul (c : ℂ) {x : V} (hx : bkSmoothVector ρ x) :
      q (c • x) = c • q x := by
    dsimp only [q]
    rw [kCasimir_smul ρ c hx, smul_sub, smul_comm eigenvalue c x]
  have hscalar : (((n : ℝ) : ℂ) + 1) ^ 2 = 1 - eigenvalue := by
    dsimp only [eigenvalue]
    push_cast
    ring
  have hidem (x : V) : ⟪P x, x⟫_ℂ = ⟪P x, P x⟫_ℂ := by
    change ⟪bkKTypeProj ρ n x, x⟫_ℂ = _
    rw [← bkKTypeProj_selfAdjoint, bkKTypeProj_comp, ite_eq_left rfl]
  have hdiag {x : V} (hx : bkSmoothVector ρ x) : ⟪P x, q x⟫_ℂ = 0 := by
    have h := sphProj_casimir_eq ρ hx n
    rw [← bkKTypeProj_eq_sphProj] at h
    change ⟪P x, x - bkCasimir ρ x⟫_ℂ = _ at h
    rw [inner_sub_right, hidem x, hscalar] at h
    rw [show q x = bkCasimir ρ x - eigenvalue • x from rfl, inner_sub_right, inner_smul_right, hidem x]
    linear_combination -h
  have hcross {x y : V} (hx : bkSmoothVector ρ x) (hy : bkSmoothVector ρ y) :
      ⟪P x, q y⟫_ℂ = 0 := by
    have h1 := hdiag (kCasimirSmooth_add ρ hx hy)
    simp only [hq_add hx hy, map_add, inner_add_left, inner_add_right, hdiag hx, hdiag hy,
      zero_add, add_zero] at h1
    have hi := kCasimirSmooth_smul ρ Complex.I hy
    have h2 := hdiag (kCasimirSmooth_add ρ hx hi)
    simp only [hq_add hx hi, hq_smul Complex.I hy, map_add, map_smul, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I, hdiag hx,
      hdiag hy, mul_zero, zero_add, add_zero] at h2
    have h3 : Complex.I * (⟪P x, q y⟫_ℂ - ⟪P y, q x⟫_ℂ) = 0 := by
      linear_combination h2
    have h4 := (mul_eq_zero.mp h3).resolve_left Complex.I_ne_zero
    linear_combination (h1 + h4) / 2
  have hq_smooth : bkSmoothVector ρ (q v) := by
    simpa only [q, neg_smul, ← sub_eq_add_neg] using
      kCasimirSmooth_add ρ (bkCasimir_smooth ρ hv) (kCasimirSmooth_smul ρ (-eigenvalue) hv)
  have hz : P (q v) = 0 := by
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp ((hidem (q v)).symm.trans (hcross hq_smooth hv))
  change P (bkCasimir ρ v) = eigenvalue • P v
  exact sub_eq_zero.mp (by simpa only [q, map_sub, map_smul] using hz)

theorem bkCasimir_of_kType [CompleteSpace V] (ρ : BKUnitaryAction V) (n : ℕ)
    {v : V} (hv : bkSmoothVector ρ v) (hproj : bkKTypeProj ρ n v = v) :
    bkCasimir ρ v = -((n : ℂ) * ((n : ℂ) + 2)) • v := by
  have hstable : bkKTypeProj ρ n (bkCasimir ρ v) = bkCasimir ρ v := by
    unfold bkCasimir
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact bkKTypeProj_kDerivative_of_eq ρ n i (bkKDerivative_smooth ρ i hv)
      (bkKTypeProj_kDerivative_of_eq ρ n i hv hproj)
  simpa only [hstable, hproj] using bkKTypeProj_casimir ρ n hv

theorem bkKTypeProj_eq_of_casimir_eigen [CompleteSpace V] (ρ : BKUnitaryAction V)
    (n : ℕ) {v : V} (hv : bkSmoothVector ρ v)
    (heig : bkCasimir ρ v = -((n : ℂ) * ((n : ℂ) + 2)) • v) :
    bkKTypeProj ρ n v = v := by
  apply bkKTypeProj_ext ρ
  intro m
  rw [bkKTypeProj_comp]
  by_cases hm : m = n
  · rw [ite_eq_left hm]
  rw [ite_eq_right hm]
  have he := bkKTypeProj_casimir ρ m hv
  rw [heig, map_smul, ← sub_eq_zero, ← sub_smul] at he
  have hne : -((n : ℂ) * ((n : ℂ) + 2)) - -((m : ℂ) * ((m : ℂ) + 2)) ≠ 0 := by
    rw [show -((n : ℂ) * ((n : ℂ) + 2)) - -((m : ℂ) * ((m : ℂ) + 2)) =
      ((m : ℂ) - (n : ℂ)) * ((m : ℂ) + (n : ℂ) + 2) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hm))
      (by exact_mod_cast (show m + n + 2 ≠ 0 by omega))
  exact ((smul_eq_zero.mp he).resolve_left hne).symm

end Kontorovich.ApollonianLocalGlobal
