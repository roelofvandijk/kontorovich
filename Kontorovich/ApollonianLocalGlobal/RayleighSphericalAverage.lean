module

public import Kontorovich.ApollonianLocalGlobal.RayleighAverage
public import Kontorovich.ApollonianLocalGlobal.RayleighCompact
public import Kontorovich.ApollonianLocalGlobal.SpinGround
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Compact averaging for the spin stabilizer in BK §4.3. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped InnerProductSpace Matrix
open MeasureTheory TopologicalSpace

theorem bk_rayleigh_compact_iff_foot_one (g : BKSpinGroup) :
    g ∈ bkRayleighCompactSubgroup ↔ spinFoot g = (0,1) := by
  have ho : ((0,1) : BKH3Coordinates) ∈ bkH3 := show (0 : ℝ) < 1 from zero_lt_one
  have hbase : h3Chart (0,1) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [h3Chart, Matrix.one_apply]
  have hf : h3Chart (spinFoot g) = (g : BisectorMatrix) * (g : BisectorMatrix)ᴴ := by
    change h3Chart (bkH3Act g (0,1)) = _
    rw [h3Chart_action g ho, hbase, bisectorHyperbolicAction, mul_one]
  constructor
  · intro hg
    apply h3Chart_inj (spinFoot_mem g) ho
    rw [hf, hbase]
    exact bk_rayleigh_compact_mul_adjoint ⟨g,hg⟩
  · intro hg
    rw [hg, hbase] at hf
    have hl : ((g⁻¹ : BKSpinGroup) : BisectorMatrix) * (g : BisectorMatrix) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hs : (g : BisectorMatrix)ᴴ = ((g⁻¹ : BKSpinGroup) : BisectorMatrix) := by
      calc
        _ = (((g⁻¹ : BKSpinGroup) : BisectorMatrix) * (g : BisectorMatrix)) * (g : BisectorMatrix)ᴴ := by
          rw [hl, one_mul]
        _ = _ := by rw [mul_assoc, ← hf, mul_one]
    change (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = 1
    rw [hs, hl]

theorem bk_rayleigh_fell_spherical_vectors {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (s : ℝ) (hweak : bkWeaklyContainsSpherical ρ s)
    (K : Set BKSpinGroup) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (u : Fin m → V),
      (∀ j (k : bkRayleighCompactSubgroup), ρ.operator k.val (u j) = u j) ∧
      ∀ g ∈ K, ‖bkSphericalCoefficient s g - ∑ j, ⟪ρ.operator g (u j), u j⟫_ℂ‖ < ε := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : BorelSpace bkRayleighCompactSubgroup := inferInstance
  let _ : CompactSpace bkRayleighCompactSubgroup := isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup
  let P : PositiveCompacts bkRayleighCompactSubgroup := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure P
  let _ : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let _ : μ.IsMulLeftInvariant := inferInstanceAs ((Measure.haarMeasure P).IsMulLeftInvariant)
  exact bk_rayleigh_fell_compact_fixed ρ bkRayleighCompactSubgroup.subtype continuous_subtype_val μ s
    (fun a b g => bk_rayleigh_spherical_biinvariant s g b a) hweak K hK ε hε

/-- Compact-fixed quotient vectors lift to right-invariant representatives
in the sense of the regular model. -/
theorem bk_rayleigh_model_rep_right_fixed
    (q : ℕ) (D : Set BKH3Coordinates) (φ : BKH3Coordinates → ℝ)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (model : BKQuotientGroundComplement q D φ ρ)
    (v : V) (hv : ∀ k : bkRayleighCompactSubgroup, ρ.operator k.val v = v)
    (k : bkRayleighCompactSubgroup) :
    model.rep (model.embed v) =ᵐ[model.μ] fun a => model.rep (model.embed v) (a * k.val) := by
  have h := model.right_translation k.val (model.embed v)
  rw [← model.intertwine, hv k] at h
  exact h

end Kontorovich.ApollonianLocalGlobal
