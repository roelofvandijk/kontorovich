module
public import Kontorovich.ApollonianLocalGlobal.SpinSubspace
public import Kontorovich.ApollonianLocalGlobal.SpinRestrict

/-! BK (5.10). The two vectors live in the regular L² space.
Vanishing against all translates allows restriction to the complement
without changing either the coefficient or the Sobolev norm. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ENNReal InnerProductSpace

variable {q : ℕ} {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] {φ : BKH3Coordinates → ℝ}

def spinRegular (q : ℕ) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    BKUnitaryAction (SpinLp q μ) :=
  let _ := spin_right_invariant μ
  (spin_regular_action q μ).choose

structure SpinBumpPair (q : ℕ) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (φ : BKH3Coordinates → ℝ) where
  left : SpinLp q μ
  right : SpinLp q μ
  sl : bkSmoothVector (spinRegular q μ) left
  sr : bkSmoothVector (spinRegular q μ) right
  vanish : ∀ v : SpinLp q μ, spinLpRep q μ v =ᵐ[μ] (fun g => (φ (spinFoot g) : ℂ)) →
    ∀ g, ⟪(spinRegular q μ).operator g v, left⟫_ℂ = 0 ∧
      ⟪(spinRegular q μ).operator g v, right⟫_ℂ = 0

def SpinBumpPair.coefficient (P : SpinBumpPair q μ φ) (g : BKSpinGroup) : ℂ :=
  ⟪(spinRegular q μ).operator g P.left, P.right⟫_ℂ

def SpinBumpPair.size (P : SpinBumpPair q μ φ) :=
  max (bkSobolevTwo (spinRegular q μ) P.left) (bkSobolevTwo (spinRegular q μ) P.right)

theorem SpinBumpPair.project (P : SpinBumpPair q μ φ)
    (hi : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (hp : ∀ z ∈ bkH3, 0 < φ z)
    (hl : MemLp (fun g => (φ (spinFoot g) : ℂ)) 2 (μ.restrict (spinDomain q)))
    (hs : ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧
      Measure.map spinFoot (μ.restrict (spinDomain q)) =
        c • (volume.restrict (h3BaseDomain q)).withDensity (fun z => ENNReal.ofReal (1/z.2^3))) :
    ∃ B : ProjectedBumps q φ, B.size = P.size ∧ B.coefficient = P.coefficient := by
  obtain ⟨v,W,hW,τ,he,ht,hw,⟨D⟩⟩ := spin_regular_subspace q μ φ hi hp hl hs
  let ρ := spinRegular q μ
  let x : W := ⟨P.left,hw P.left (fun g => (P.vanish v he g).1)⟩
  let y : W := ⟨P.right,hw P.right (fun g => (P.vanish v he g).2)⟩
  have hx := bkSmoothVector_restrict ρ W τ ht (v := x) P.sl
  have hy := bkSmoothVector_restrict ρ W τ ht (v := y) P.sr
  let B : ProjectedBumps q φ := {
    domain := h3BaseDomain q
    V := W
    action := τ
    model := D
    left := x
    right := y
    smooth_left := hx
    smooth_right := hy }
  refine ⟨B,?_,?_⟩
  · change max (bkSobolevTwo τ x) (bkSobolevTwo τ y) = _
    rw [bkSobolevTwo_restrict ρ W τ ht,bkSobolevTwo_restrict ρ W τ ht]
    rfl
  · funext g
    change ⟪W.subtypeₗᵢ (τ.operator g x), W.subtypeₗᵢ y⟫_ℂ = _
    rw [ht]
    rfl

end Kontorovich.ApollonianLocalGlobal
