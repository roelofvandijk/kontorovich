module
public import Kontorovich.ApollonianLocalGlobal.DualityModel
public import Kontorovich.ApollonianLocalGlobal.SpinGeometry
public import Kontorovich.ApollonianLocalGlobal.CosetSmoothing

/-! BK (5.5)–(5.11). A pair of projected bump vectors in the
principal-level regular complement. For intermediate subgroups the
vectors have to be lifted isometrically from the corresponding cover.
No assumption on their matrix coefficients is part of these data. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped InnerProductSpace ContDiff

structure ProjectedBumps (q : ℕ) (φ : BKH3Coordinates → ℝ) where
  domain : Set BKH3Coordinates
  V : Type
  [normed : NormedAddCommGroup V]
  [ip : InnerProductSpace ℂ V]
  [complete : CompleteSpace V]
  action : BKUnitaryAction V
  model : BKQuotientGroundComplement q domain φ action
  left : V
  right : V
  smooth_left : bkSmoothVector action left
  smooth_right : bkSmoothVector action right

attribute [local instance] ProjectedBumps.normed ProjectedBumps.ip ProjectedBumps.complete

variable {q : ℕ} {φ : BKH3Coordinates → ℝ}

def ProjectedBumps.coefficient (P : ProjectedBumps q φ) (g : BKSpinGroup) : ℂ :=
  ⟪P.action.operator g P.left, P.right⟫_ℂ

def ProjectedBumps.size (P : ProjectedBumps q φ) :=
  max (bkSobolevTwo P.action P.left) (bkSobolevTwo P.action P.right)

theorem projected_coset_smoothing (Θ C : ℝ) (hC : 0 < C)
    (decay : ∀ (k : ℕ) [NeZero k] (P : ProjectedBumps k φ) (L η : ℝ), 0 < η →
      P.size ≤ L*η^(-(5:ℝ)) → ∀ g,
      ‖P.coefficient g‖ ≤ (C*L*L)*η^(-(10:ℝ))*bkMixingDecay Θ g)
    (q : ℕ) [NeZero q] (Nq N₁ : ℂ) (d Y K r δ ε CS M L : ℝ)
    (hd : 1 ≤ d) (hy : 1 ≤ Y) (hk : 1 ≤ K) (hr : 0 < r) (he : 0 ≤ ε)
    (hs : 0 ≤ CS) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (data : ∀ η : ℝ, 0 < η → η ≤ r →
      ∃ (P : ProjectedBumps q φ) (Q : ProjectedBumps 1 φ) (μ : Measure BKSpinGroup)
        (f ground : BKSpinGroup → ℂ) (w : BKSpinGroup → ℝ),
        P.size ≤ L*η^(-(5:ℝ)) ∧ Q.size ≤ L*η^(-(5:ℝ)) ∧
        (∀ᵐ g ∂μ, ‖f g‖ ≤ w g) ∧ Integrable (fun g => w g * bkMixingDecay Θ g) μ ∧
        (∫ g, w g * bkMixingDecay Θ g ∂μ) ≤ M * Y^(δ-ε) ∧
        Integrable (fun g => f g * ground g) μ ∧
        let F g := f g * (d⁻¹ • ground g + P.coefficient g)
        let F₁ g := f g * (ground g + Q.coefficient g)
        Integrable F μ ∧ Integrable F₁ μ ∧
        ‖Nq - ∫ g, F g ∂μ‖ + ‖N₁ - ∫ g, F₁ g ∂μ‖ ≤
          CS*(η*K*Y^δ + Y^(δ-ε))) :
    ‖Nq - d⁻¹ • N₁‖ ≤ (CS + 2*C*L^2*M)*(r+1+r^(-(10:ℝ))) *
      (Y^(δ-ε/11)*K^((10:ℝ)/11)) := by
  let D (_ : Unit) := ‖Nq - d⁻¹ • N₁‖
  refine smoothing_uniform_power D Y K r δ ε (CS + 2*C*L^2*M)
    hy hk hr he (by positivity) ?_ ()
  intro η hη hη' _
  obtain ⟨P,Q,μ,f,ground,w,hp,hq,hfw,hw,hvol,hg,hf,hf₁,hsharp⟩ := data η hη hη'
  let A := ∫ g, f g * (d⁻¹ • ground g + P.coefficient g) ∂μ
  let B := ∫ g, f g * (ground g + Q.coefficient g) ∂μ
  let Z := ∫ g, f g * ground g ∂μ
  have hb := bk_integrated_mixing_moment μ d Θ η (C*L*L) (C*L*L)
    f (fun g => d⁻¹ • ground g + P.coefficient g) (fun g => ground g + Q.coefficient g)
    (fun g => d⁻¹ • ground g) ground w (fun _ => rfl) hf hf₁ hg hw hfw
    (Filter.Eventually.of_forall fun g => by simpa using decay q P L η hη hp g)
    (Filter.Eventually.of_forall fun g => by simpa using decay 1 Q L η hη hq g)
  have hc := smoothing_cover_compare Nq N₁ A B Z d _ _ _ _ hd le_rfl le_rfl le_rfl le_rfl
  have hmix : ‖A - d⁻¹ • Z‖ + ‖B-Z‖ ≤ 2*C*L^2*M*(Y^(δ-ε)*η^(-(10:ℝ))) := by
    refine hb.trans ((mul_le_mul_of_nonneg_left hvol (by positivity)).trans_eq ?_)
    ring
  change ‖Nq-A‖ + ‖N₁-B‖ ≤ _ at hsharp
  unfold D
  have hy' := zero_lt_one.trans_le hy
  linarith only [hc,hsharp,hmix,
    show 0 ≤ CS*(Y^(δ-ε)*η^(-(10:ℝ))) by positivity,
    show 0 ≤ 2*C*L^2*M*(η*K*Y^δ + Y^(δ-ε)) by positivity]

end Kontorovich.ApollonianLocalGlobal
