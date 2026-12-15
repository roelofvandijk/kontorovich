module
public import Kontorovich.ApollonianLocalGlobal.SpinProjection
public import Kontorovich.ApollonianLocalGlobal.SpinCover
public import Kontorovich.ApollonianLocalGlobal.SpinScalar

/-! BK (5.10). Separate the ground coefficient of two smooth vectors.
The input derivatives refer to the unprojected bumps. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped InnerProductSpace ContDiff

variable {q : ℕ} {μ : Measure BKSpinGroup} [μ.IsHaarMeasure]

structure SpinSmoothBump (q : ℕ) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] where
  v : SpinLp q μ
  smooth : bkSmoothVector (spinRegular q μ) v
  first : ∀ i, DifferentiableAt ℝ (fun t => (spinRegular q μ).operator (bkKCurve i t) v) 0
  second : ∀ i j, DifferentiableAt ℝ (fun t => (spinRegular q μ).operator (bkKCurve i t)
    (bkKDerivative (spinRegular q μ) j v)) 0

structure SpinSmoothPair (q : ℕ) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] where
  x : SpinSmoothBump q μ
  y : SpinSmoothBump q μ

def SpinSmoothPair.size (P : SpinSmoothPair q μ) : ℝ :=
  max (bkSobolevTwo (spinRegular q μ) P.x.v) (bkSobolevTwo (spinRegular q μ) P.y.v)

def SpinSmoothPair.coefficient (P : SpinSmoothPair q μ) (g : BKSpinGroup) : ℂ :=
  ⟪(spinRegular q μ).operator g P.x.v,P.y.v⟫_ℂ

def spinGroundLifts (q : ℕ) (μ : Measure BKSpinGroup) (φ : BKH3Coordinates → ℝ) :=
  {v : SpinLp q μ | spinLpRep q μ v =ᵐ[μ] (fun g => (φ (spinFoot g) : ℂ))}

def SpinSmoothPair.ground (P : SpinSmoothPair q μ) (φ : BKH3Coordinates → ℝ)
    (g : BKSpinGroup) : ℂ :=
  let H := spin_translate_orthogonal (spinRegular q μ) (spinGroundLifts q μ φ)
  let W := H.choose
  let _ : CompleteSpace W := H.choose_spec.choose
  ⟪(spinRegular q μ).operator g (P.x.v - W.starProjection P.x.v),
    P.y.v - W.starProjection P.y.v⟫_ℂ

private theorem SpinSmoothPair.split (P : SpinSmoothPair q μ) (φ : BKH3Coordinates → ℝ) :
    ∃ B : SpinBumpPair q μ φ, B.size ≤ P.size ∧
      ∀ g, P.coefficient g = P.ground φ g + B.coefficient g := by
  let ρ := spinRegular q μ
  let H := spin_translate_orthogonal ρ (spinGroundLifts q μ φ)
  let W := H.choose
  let _ : CompleteSpace W := H.choose_spec.choose
  have hs := H.choose_spec.choose_spec.1
  have hm := H.choose_spec.choose_spec.2
  let B : SpinBumpPair q μ φ := {
    left := W.starProjection P.x.v
    right := W.starProjection P.y.v
    sl := spin_project_smooth ρ W hs _ P.x.smooth
    sr := spin_project_smooth ρ W hs _ P.y.smooth
    vanish := fun v hv g =>
      ⟨(hm _).mp (W.starProjection_apply_mem _) v hv g,
       (hm _).mp (W.starProjection_apply_mem _) v hv g⟩ }
  exact ⟨B,max_le_max (spin_project_sobolev ρ W hs _ P.x.first P.x.second)
    (spin_project_sobolev ρ W hs _ P.y.first P.y.second),
    spin_project_split ρ W hs P.x.v P.y.v⟩

theorem SpinSmoothPair.project [NeZero q] (P : SpinSmoothPair q μ)
    (φ : BKH3Coordinates → ℝ) (hφ : ContinuousOn φ bkH3)
    (hi : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (hp : ∀ z ∈ bkH3, 0 < φ z) (hn : bkH3ScalarProduct (h3BaseDomain 1) φ φ = 1) :
    ∃ B : ProjectedBumps q φ, B.size ≤ P.size ∧
      ∀ g, P.coefficient g = P.ground φ g + B.coefficient g := by
  obtain ⟨U,hu,he⟩ := P.split φ
  have hl := spinGround_memLp q μ φ hφ hi hn (spin_scalar_measure 1 μ)
  obtain ⟨B,hb,hc⟩ := U.project hi hp hl (spin_scalar_measure q μ)
  exact ⟨B,hb.trans_le hu,by rw [hc]; exact he⟩

end Kontorovich.ApollonianLocalGlobal
