module

import all Kontorovich.ApollonianLocalGlobal.MixingRepTempered
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Compact–boost and compact–compact commutators on smooth vectors for BK (4.7). -/

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal

open Set Filter
open scoped ContDiff InnerProductSpace Matrix Topology

universe u

local instance (priority := low) {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

private abbrev BracketMatrix := Fin 2 → Fin 2 → ℂ

private def bracketMulRight (Y : BracketMatrix) : BracketMatrix →L[ℝ] BracketMatrix :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => bkMatMul X Y
      map_add' := fun X Z => by ext a b; simp [bkMatMul, Fin.sum_univ_two]; ring
      map_smul' := fun c X => by ext a b; simp [bkMatMul, Fin.sum_univ_two, Complex.real_smul]; ring }

private def bracketMulLeft (X : BracketMatrix) : BracketMatrix →L[ℝ] BracketMatrix :=
  LinearMap.toContinuousLinearMap
    { toFun := bkMatMul X
      map_add' := fun Y Z => by ext a b; simp [bkMatMul, Fin.sum_univ_two]; ring
      map_smul' := fun c Y => by ext a b; simp [bkMatMul, Fin.sum_univ_two, Complex.real_smul]; ring }

private def bracketOrbitDeriv {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (γ : ℝ → BKSpinGroup) (v : V) : V :=
  deriv (fun t => ρ.operator (γ t) v) 0

private theorem bracket_orbit_chart {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : BKUnitaryAction V) {v : V}
    {γ : ℝ → BKSpinGroup} {Y : BracketMatrix} (hγ0 : γ 0 = 1)
    (hγ : HasDerivAt (fun t => bkSpinEntries (γ t)) Y 0)
    {U : Set BracketMatrix} {F : BracketMatrix → V} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U)
    (heq : ∀ g : BKSpinGroup, bkSpinEntries g ∈ U → F (bkSpinEntries g) = ρ.operator g v)
    {g : BKSpinGroup} (hg : bkSpinEntries g ∈ U) :
    ρ.operator g (bracketOrbitDeriv ρ γ v) = fderiv ℝ F (bkSpinEntries g) (bkMatMul (bkSpinEntries g) Y) := by
  have hm (t : ℝ) : bracketMulLeft (bkSpinEntries g) (bkSpinEntries (γ t)) =
      bkSpinEntries (g * γ t) := by
    ext a b
    simp [bracketMulLeft, bkMatMul, bkSpinEntries, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  have hcurve : HasDerivAt (fun t => bkSpinEntries (g * γ t))
      (bkMatMul (bkSpinEntries g) Y) 0 := by
    have hc := (bracketMulLeft (bkSpinEntries g)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    have hcomp : ((bracketMulLeft (bkSpinEntries g)) ∘ fun t => bkSpinEntries (γ t)) =
        fun t => bkSpinEntries (g * γ t) := funext hm
    rwa [hcomp] at hc
  have hcd : HasFDerivAt F (fderiv ℝ F (bkSpinEntries g)) (bkSpinEntries (g * γ 0)) := by
    rw [hγ0, mul_one]
    exact ((hF.differentiableOn (by simp) _ hg).differentiableAt (hU.mem_nhds hg)).hasFDerivAt
  have hnear : (fun t => ρ.operator (g * γ t) v) =ᶠ[𝓝 0]
      (fun t => F (bkSpinEntries (g * γ t))) := by
    have hg0 : bkSpinEntries (g * γ 0) ∈ U := by simpa only [hγ0, mul_one] using hg
    filter_upwards [hcurve.continuousAt.preimage_mem_nhds (hU.mem_nhds hg0)] with t ht
    exact (heq _ ht).symm
  have hd := (hcd.comp_hasDerivAt (0 : ℝ) hcurve).congr_of_eventuallyEq hnear
  let T : V →L[ℝ] V := (ρ.operator g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hi := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have ht : (⇑T ∘ fun t => ρ.operator (g * γ t) v) = fun t => ρ.operator (γ t) v := by
    funext t
    change ρ.operator g⁻¹ (ρ.operator (g * γ t) v) = _
    rw [← ρ.map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [ht] at hi
  rw [bracketOrbitDeriv, hi.deriv]
  change ρ.operator g (ρ.operator g⁻¹ _) = _
  rw [← ρ.map_mul, mul_inv_cancel, ρ.map_one]

private theorem bracket_orbit_generic {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : BKUnitaryAction V) {v : V} (hv : bkSmoothVector ρ v)
    {α β γ : ℝ → BKSpinGroup} {X Y Z : BracketMatrix} {c : ℝ}
    (hα0 : α 0 = 1) (hβ0 : β 0 = 1) (hγ0 : γ 0 = 1)
    (hα : HasDerivAt (fun t => bkSpinEntries (α t)) X 0)
    (hβ : HasDerivAt (fun t => bkSpinEntries (β t)) Y 0)
    (hγ : HasDerivAt (fun t => bkSpinEntries (γ t)) Z 0)
    (hm : bkMatMul X Y - bkMatMul Y X = c • Z) :
    bracketOrbitDeriv ρ α (bracketOrbitDeriv ρ β v) -
      bracketOrbitDeriv ρ β (bracketOrbitDeriv ρ α v) = c • bracketOrbitDeriv ρ γ v := by
  obtain ⟨U, F, hU, hI, hF, heq⟩ := hv 1
  let M := bkSpinEntries (1 : BKSpinGroup)
  have hunit (A : BracketMatrix) : bkMatMul M A = A := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [M, bkSpinEntries, bkMatMul, Fin.sum_univ_two]
  have hF' : ContDiffAt ℝ ∞ F M := hF.contDiffAt (hU.mem_nhds hI)
  have hD : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) M) M :=
    ((hF'.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have htwice {a b : ℝ → BKSpinGroup} {A B : BracketMatrix}
      (ha0 : a 0 = 1) (hb0 : b 0 = 1)
      (ha : HasDerivAt (fun t => bkSpinEntries (a t)) A 0)
      (hb : HasDerivAt (fun t => bkSpinEntries (b t)) B 0) :
      bracketOrbitDeriv ρ a (bracketOrbitDeriv ρ b v) =
        fderiv ℝ (fderiv ℝ F) M A B + fderiv ℝ F M (bkMatMul A B) := by
    let R := bracketMulRight B
    have hD' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) M) (bkSpinEntries (a 0)) := by
      simpa only [ha0] using hD
    have hA := hD'.comp_hasDerivAt (0 : ℝ) ha
    have hB := R.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ha
    have hab := hA.clm_apply hB
    have hnear : (fun t => ρ.operator (a t) (bracketOrbitDeriv ρ b v)) =ᶠ[𝓝 0]
        (fun t => fderiv ℝ F (bkSpinEntries (a t)) (R (bkSpinEntries (a t)))) := by
      have haI : bkSpinEntries (a 0) ∈ U := by simpa only [ha0] using hI
      filter_upwards [ha.continuousAt.preimage_mem_nhds (hU.mem_nhds haI)] with t ht
      exact bracket_orbit_chart ρ hb0 hb hU hF heq ht
    have hd := (hab.congr_of_eventuallyEq hnear).deriv
    change bracketOrbitDeriv ρ a (bracketOrbitDeriv ρ b v) =
      fderiv ℝ (fderiv ℝ F) M A (bkMatMul (bkSpinEntries (a 0)) B) +
        fderiv ℝ F (bkSpinEntries (a 0)) (bkMatMul A B) at hd
    simpa only [ha0, ← show M = bkSpinEntries (1 : BKSpinGroup) by rfl, hunit] using hd
  have hs : fderiv ℝ (fderiv ℝ F) M X Y = fderiv ℝ (fderiv ℝ F) M Y X :=
    (hF'.isSymmSndFDerivAt (by simp)).eq X Y
  have hz : bracketOrbitDeriv ρ γ v = fderiv ℝ F M Z := by
    simpa only [ρ.map_one, ← show M = bkSpinEntries (1 : BKSpinGroup) by rfl, hunit] using
      bracket_orbit_chart ρ hγ0 hγ hU hF heq hI
  rw [htwice hα0 hβ0 hα hβ, htwice hβ0 hα0 hβ hα, hs, add_sub_add_left_eq_sub,
    ← map_sub, hm, map_smul, hz]

end Kontorovich.ApollonianLocalGlobal
