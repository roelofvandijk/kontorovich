module
public import Kontorovich.ApollonianLocalGlobal.SpinRegular
/-! BK (4.7). Retain the ambient inclusion and the ground
translate test when passing vectors to the spectral estimate. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ENNReal Classical InnerProductSpace

theorem spin_regular_subspace (q : ℕ) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (φ : BKH3Coordinates → ℝ)
    (hi : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (hp : ∀ z ∈ bkH3, 0 < φ z)
    (hl : MemLp (fun g => (φ (spinFoot g) : ℂ)) 2 (μ.restrict (spinDomain q)))
    (hs : ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧
      Measure.map spinFoot (μ.restrict (spinDomain q)) =
        c • (volume.restrict (h3BaseDomain q)).withDensity (fun z => ENNReal.ofReal (1/z.2^3))) :
    let _ := spin_right_invariant μ
    let ρ := (spin_regular_action q μ).choose
    ∃ (v : SpinLp q μ) (W : Submodule ℂ (SpinLp q μ)) (_ : CompleteSpace W)
      (τ : BKUnitaryAction W), spinLpRep q μ v =ᵐ[μ] (fun g => (φ (spinFoot g) : ℂ)) ∧
      (∀ g w, W.subtypeₗᵢ (τ.operator g w) = ρ.operator g (W.subtypeₗᵢ w)) ∧
      (∀ w : SpinLp q μ, (∀ g, ⟪ρ.operator g v, w⟫_ℂ = 0) → w ∈ W) ∧
      Nonempty (BKQuotientGroundComplement q (h3BaseDomain q) φ τ) := by
  let _ := spin_right_invariant μ
  let ρ := (spin_regular_action q μ).choose
  have hρ := (spin_regular_action q μ).choose_spec
  obtain ⟨v,hv,he⟩ := spinGround_rep q μ φ hi hp hl
  obtain ⟨W,hW,τ,ht,hc⟩ := spin_complement ρ v
  have hw (w : SpinLp q μ) (h : ∀ g, ⟪ρ.operator g v, w⟫_ℂ = 0) : w ∈ W := by
    have hh : w ∈ Set.range W.subtypeₗᵢ := by rw [hc]; exact h
    obtain ⟨u,rfl⟩ := hh
    exact u.property
  refine ⟨v,W,hW,τ,he,ht,hw,⟨{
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
