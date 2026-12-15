module

public import Kontorovich.ApollonianLocalGlobal.MixingRepCHH
public import Kontorovich.ApollonianLocalGlobal.MixingRepSphericalLift
import all Kontorovich.ApollonianLocalGlobal.MixingRepSphericalLift
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped InnerProductSpace

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

theorem bkKDerivative_smooth (ρ : BKUnitaryAction V) (i : Fin 3)
    {v : V} (hv : bkSmoothVector ρ v) :
    bkSmoothVector ρ (bkKDerivative ρ i v) := by
  exact liftKDerivative_smooth ρ hv i

private theorem bkKTypeProj_eq_sphProj [CompleteSpace V] (ρ : BKUnitaryAction V)
    (n : ℕ) : bkKTypeProj ρ n = sphProj ρ n := by
  let : BorelSpace BKSpinGroup := ⟨rfl⟩
  let : CompactSpace bkRayleighCompactSubgroup := isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup
  let : BorelSpace bkRayleighCompactSubgroup := Subtype.borelSpace _
  have hhaar : bkCHHKHaar = liftKHaar :=
    MeasureTheory.Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  ext v : 1
  apply ext_inner_right ℂ
  intro w
  rw [bkKTypeProj_inner, sphProj_inner, hhaar]

theorem bkKTypeProj_ext [CompleteSpace V] (ρ : BKUnitaryAction V) {v w : V}
    (h : ∀ n : ℕ, bkKTypeProj ρ n v = bkKTypeProj ρ n w) : v = w := by
  simp only [bkKTypeProj_eq_sphProj] at h
  exact (sphProj_hasSum ρ v).unique ((sphProj_hasSum ρ w).congr_fun h)

theorem bkKTypeProj_comm_k [CompleteSpace V] (ρ : BKUnitaryAction V)
    (n : ℕ) (k : bkRayleighCompactSubgroup) (v : V) :
    bkKTypeProj ρ n (ρ.operator k.val v) = ρ.operator k.val (bkKTypeProj ρ n v) := by
  simpa only [bkKTypeProj_eq_sphProj] using (sphProj_comm_k ρ n k v).symm

theorem bkKTypeProj_kDerivative [CompleteSpace V] (ρ : BKUnitaryAction V)
    (n : ℕ) (i : Fin 3) {v : V} (hv : bkSmoothVector ρ v) :
    bkKTypeProj ρ n (bkKDerivative ρ i v) = bkKDerivative ρ i (bkKTypeProj ρ n v) := by
  let P := (bkKTypeProj ρ n).restrictScalars ℝ
  have hd := P.hasFDerivAt.comp_hasDerivAt 0
    (bkSmoothVector_kOrbit_differentiableAt ρ hv i).hasDerivAt
  have hf : (⇑P ∘ fun t : ℝ => ρ.operator (bkKCurve i t) v) =
      fun t => ρ.operator (bkKCurve i t) (bkKTypeProj ρ n v) :=
    funext fun t => bkKTypeProj_comm_k ρ n ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩ v
  rw [hf] at hd
  exact hd.deriv.symm

theorem bkKTypeProj_operator_of_eq [CompleteSpace V] (ρ : BKUnitaryAction V)
    (n : ℕ) (k : bkRayleighCompactSubgroup) {v : V} (hproj : bkKTypeProj ρ n v = v) :
    bkKTypeProj ρ n (ρ.operator k.val v) = ρ.operator k.val v := by
  rw [bkKTypeProj_comm_k, hproj]

theorem bkKTypeProj_kDerivative_of_eq [CompleteSpace V] (ρ : BKUnitaryAction V)
    (n : ℕ) (i : Fin 3) {v : V} (hv : bkSmoothVector ρ v)
    (hproj : bkKTypeProj ρ n v = v) :
    bkKTypeProj ρ n (bkKDerivative ρ i v) = bkKDerivative ρ i v := by
  rw [bkKTypeProj_kDerivative ρ n i hv, hproj]

end Kontorovich.ApollonianLocalGlobal
