module
public import Kontorovich.ApollonianLocalGlobal.SpinGround
public import Kontorovich.ApollonianLocalGlobal.SpinStrong
public import Kontorovich.ApollonianLocalGlobal.SpinLpMeasurable
public import Kontorovich.ApollonianLocalGlobal.SpinComplement

/-! BK (4.7) and (5.5). Construct the principal quotient representation
on L² equivalence classes using the Borel lift. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ENNReal Classical InnerProductSpace

theorem spin_regular_action (q : ℕ) (μ : Measure BKSpinGroup)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    ∃ ρ : BKUnitaryAction (SpinLp q μ), ∀ g, ρ.operator g = spinLpEquiv q μ g := by
  let _ : MeasurableSpace (SpinLp q μ) := borel _
  let _ : BorelSpace (SpinLp q μ) := ⟨rfl⟩
  let _ := spinLp_secondCountable μ q
  have he (g : BKSpinGroup) : ⇑(spinLpEquiv q μ g) = spinLpMap q μ g :=
    LinearIsometryEquiv.coe_ofSurjective _ _
  have hone (v : SpinLp q μ) : spinLpEquiv q μ 1 v = v := by
    rw [he,spinLp_one]
  have hmul (g h : BKSpinGroup) (v : SpinLp q μ) :
      spinLpEquiv q μ (g*h) v = spinLpEquiv q μ g (spinLpEquiv q μ h v) := by
    simp only [he,spinLp_mul]
  refine ⟨⟨spinLpEquiv q μ,hone,hmul,?_⟩,fun _ => rfl⟩
  intro v
  apply spin_orbit_continuous _ hmul
  exact spinLp_measurable μ q _ _ (spinLp_joint q μ v) (spinLp_restricted q μ v)

private theorem spin_regular_complement (q : ℕ) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (φ : BKH3Coordinates → ℝ)
    (hi : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (hp : ∀ z ∈ bkH3, 0 < φ z)
    (hl : MemLp (fun g => (φ (spinFoot g) : ℂ)) 2 (μ.restrict (spinDomain q)))
    (hs : ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧
      Measure.map spinFoot (μ.restrict (spinDomain q)) =
        c • (volume.restrict (h3BaseDomain q)).withDensity (fun z => ENNReal.ofReal (1/z.2^3))) :
    ∃ (W : Submodule ℂ (SpinLp q μ)) (_ : CompleteSpace W) (τ : BKUnitaryAction W),
      Nonempty (BKQuotientGroundComplement q (h3BaseDomain q) φ τ) := by
  let _ := spin_right_invariant μ
  obtain ⟨ρ,hρ⟩ := spin_regular_action q μ
  obtain ⟨v,hv,he⟩ := spinGround_rep q μ φ hi hp hl
  obtain ⟨W,hW,τ,ht,hc⟩ := spin_complement ρ v
  refine ⟨W,hW,τ,⟨{
    scalar_fundamental := h3BaseDomain_fundamental q
    μ := μ
    haar := inferInstance
    F := spinDomain q
    measurable_F := spinDomain_measurable q
    fundamental := spinDomain_frame q μ
    scalar_measure := hs
    regular := ρ
    rep := spinLpRep q μ
    rep_ae := spinLpRep_fixed q μ
    rep_invariant := spinLpRep_invariant q μ
    right_translation := ?_
    ground := v
    ground_ne_zero := hv
    ground_lift := he
    embed := W.subtypeₗᵢ
    intertwine := ht
    complement := hc }⟩⟩
  intro g w
  rw [hρ]
  exact spinLpRep_right q μ g w

end Kontorovich.ApollonianLocalGlobal
