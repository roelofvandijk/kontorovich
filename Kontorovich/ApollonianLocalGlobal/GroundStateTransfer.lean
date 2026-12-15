module
import Kontorovich.ApollonianLocalGlobal.GapBaseMain
public import Kontorovich.ApollonianLocalGlobal.H3ChamberL2
public import Kontorovich.ApollonianLocalGlobal.H3LowerExterior
public import Kontorovich.ApollonianLocalGlobal.PSDivergence
import Kontorovich.ApollonianLocalGlobal.SpinBoundaryData
import Kontorovich.ApollonianLocalGlobal.SpinPoleCusp
import Kontorovich.ApollonianLocalGlobal.SpinCapMass
public import Kontorovich.ApollonianLocalGlobal.CoverGapDefinitions
public import Kontorovich.ApollonianLocalGlobal.BisectorCoordinates
public import Kontorovich.ApollonianLocalGlobal.VarjuGap
public import Kontorovich.ApollonianLocalGlobal.VarjuProduct

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ContDiff

/-- Sullivan §5 specialized to the signed group in BK (4.5). The
orbital probability and cap bound are the inputs from (4.3). The six
small-pair regions reduce to the north cusp by signed group normalizers.
The separated part is integrable by the positive Poisson height exponent. -/
theorem patterson_sullivan_square_integrable (A : BisectorCartan) (δ : ℝ)
    (hδ : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A)
    (hδ₁ : 1 < δ) (hδ₂ : δ < 2)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hν : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    {C κ : ℝ} (hk : 0 < κ)
    (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ)
    (D : Set BKH3Coordinates) (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3) D := by
  refine ps_l2_of_chamber_box A hδ hδ₁ ν hν hk hcap ?_ hD
  exact (h3_doubled_l2 A hδ hδ₁ hδ₂ ν hν hk hcap).mono_set fun _ hz => ⟨hz.1,hz.2.2.2⟩

/-- BK (4.3)–(4.5) for the orbital probability with the cap bound already
used by the shell estimate. Its identity term proves critical divergence. -/
theorem patterson_sullivan_ground_state 
    (A : BisectorCartan) (δ : ℝ)
    (hδ : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hδ₁ : 1 < δ) (hδ₂ : δ < 2)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hν : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    {C κ : ℝ} (hk : 0 < κ)
    (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ)
    (D : Set BKH3Coordinates) (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D) :
    ∃ φ : BKH3Coordinates → ℝ, ContDiffOn ℝ ∞ φ bkH3 ∧ bkH3Invariant (bkAppendixH3Subgroup 1) φ ∧
      (∀ z ∈ bkH3, 0 < φ z) ∧ bkH3ScalarProduct D φ φ = 1 ∧
      ∀ z ∈ bkH3, bkH3Laplace φ z = δ*(2-δ)*φ z := by
  have hp := zero_lt_one.trans hδ₁
  have hd := ps_divergence_of_cap (bkAppendixH3Subgroup 1) A hδ hp hν hk hcap
  exact ps_ground_of_orbital_limit (bkAppendixH3Subgroup 1) A (spin_height_finite 1) hδ hp hd le_rfl hν
    (IsProbabilityMeasure.ne_zero ν) hD
    (patterson_sullivan_square_integrable A δ hδ hδ₁ hδ₂ ν hν hk hcap D hD)

/-- BK (4.6) as a uniform Rayleigh bound, conditional on the combinatorial
gap in Theorem A.1 and the geometric data for the base. -/
theorem geometric_gap_of_appendix
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ) [NeZero q],
      HasDirichletGap (bkAppendixGeneratorsAt q) ε)
    (A : BisectorCartan) (_hΓ : bisectorFiniteSideDomain (bkAppendixH3Subgroup 1))
    (_hfinite : ∀ T : ℝ, {g : BisectorSL2 | g ∈ bkAppendixH3Subgroup 1 ∧
      bisectorFrobeniusSq g < T}.Finite)
    (δ : ℝ) (hδ : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A)
    (hδ₁ : 1 < δ) (hδ₂ : δ < 2)
    (D₁ : Set BKH3Coordinates) (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁) :
    ∃ φ : BKH3Coordinates → ℝ, ContDiffOn ℝ ∞ φ bkH3 ∧
      bkH3Invariant (bkAppendixH3Subgroup 1) φ ∧
      (∀ z ∈ bkH3, 0 < φ z) ∧ bkH3ScalarProduct D₁ φ φ = 1 ∧
      (∀ z ∈ bkH3, bkH3Laplace φ z = δ*(2-δ)*φ z) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ (q : ℕ) [NeZero q] (D : Set BKH3Coordinates),
      bkH3FundamentalDomain (bkAppendixH3Subgroup q) D →
      ∀ f : BKH3Coordinates → ℝ, ContDiffOn ℝ ∞ f bkH3 →
        bkH3Invariant (bkAppendixH3Subgroup q) f →
        IntegrableOn (fun z => f z * f z / z.2^3) D →
        IntegrableOn (bkH3EnergyDensity f) D →
        bkH3ScalarProduct D f φ = 0 →
        (δ*(2-δ)+η) * bkH3ScalarProduct D f f ≤ ∫ z in D, bkH3EnergyDensity f z := by
  obtain ⟨M,ν,hprob,hν,hM,hglobal,_⟩ :=
    spin_boundary_probability_and_cap_bound A δ hδ hδ₁ hδ₂
  obtain ⟨C,κ,hκ,_,hcap⟩ := spin_cap_of_global_measure ν δ M hδ₁ hδ₂ hM hglobal
  obtain ⟨φ,hφ,hi,hp,hn,he⟩ :=
    patterson_sullivan_ground_state A δ hδ hδ₁ hδ₂ ν hν hκ hcap D₁ hD₁
  exact ⟨φ,hφ,hi,hp,hn,he,bk_scalar_gap_of_expansion hgap δ hδ₁ hδ₂
    D₁ hD₁ φ hφ hi hp hn he⟩

end Kontorovich.ApollonianLocalGlobal
