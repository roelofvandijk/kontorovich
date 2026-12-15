module
public import Kontorovich.ApollonianLocalGlobal.SpinOuterCount

/-! BK (5.22). Separate phase variation from jumps of the two sharp tests. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical Matrix.Norms.Frobenius


def spinBendBand (s : Seed) (σ : Equiv.Perm (Fin 4)) (a : bkAppendixGroup) (T Y ξ : ℝ) :=
  (spinOuter Y).filter (fun u => |spinCutBend s σ a u - T/100| ≤ spinBendWidth s a Y ξ)

private theorem spinPhaseCost_mono (p : ℕ × ℕ) {β w : ℝ} (hb : |β| ≤ w) :
    spinPhaseCost p β ≤ spinPhaseCost p w := by
  unfold spinPhaseCost
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb.trans (le_abs_self _)) (by positivity)) (by positivity)

private theorem spinTestBudget_count (s : Seed) (σ : Equiv.Perm (Fin 4)) (a : bkAppendixGroup)
    (T Y ξ δ θ α K C B J : ℝ) (p : ℕ × ℕ) (β : ℝ)
    (hy : 1 ≤ Y) (hξ : 0 < ξ) (hk : 1 ≤ K) (hθ : θ ≤ δ-α)
    (hc : 0 ≤ C) (hb : 0 ≤ B)
    (houter : ((spinOuter Y).card:ℝ) ≤ C*Y^δ)
    (hrad : spinBoundary Y ξ ≤ B*(ξ*Y^δ + Y^θ))
    (hphase : spinPhaseCost p β * spinBendWidth s a Y 1 ≤ K)
    (hband : ((spinBendBand s σ a T Y ξ).card:ℝ) ≤ J*(ξ*K*Y^δ + Y^(δ-α))) :
    2*spinTestBudget s σ T Y ξ p β a ≤ (2*C + 4*(J+B))*(ξ*K*Y^δ + Y^(δ-α)) := by
  have hy' := zero_lt_one.trans_le hy
  have hk' := zero_lt_one.trans_le hk
  have hn : 0 ≤ bisectorFrobeniusSq (spinEmbed a) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hp : spinPhaseCost p β * spinBendWidth s a Y ξ ≤ ξ*K := by
    refine le_trans (b := ξ*(spinPhaseCost p β * spinBendWidth s a Y 1)) ?_
      (mul_le_mul_of_nonneg_left hphase hξ.le)
    unfold spinBendWidth
    exact le_of_eq (by ring)
  have he := mul_le_mul houter hp
    (by unfold spinPhaseCost spinBendWidth; positivity) (by positivity)
  have hr := hrad.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hξ.le hk) (by positivity))
    (Real.rpow_le_rpow_of_exponent_le hy hθ)) hb)
  change 2*(((spinOuter Y).card:ℝ)*(spinPhaseCost p β * spinBendWidth s a Y ξ) +
    2*(((spinBendBand s σ a T Y ξ).card:ℝ) + spinBoundary Y ξ)) ≤ _
  linarith only [he,hr,hband,show 0 ≤ C*Y^(δ-α) by positivity]

theorem spin_weighted_count (A : BisectorCartan) (δ : ℝ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hδ₁ : 1 < δ) (hδ₂ : δ < 2)
    (cap : CapRate A δ 8 (1/2) ν) :
    ∃ C B θ Y₀ : ℝ, 0 < C ∧ 0 < B ∧ 0 < θ ∧ θ < δ ∧ 2 < Y₀ ∧ θ = cap.θ ∧
    ∀ (s : Seed) (σ : Equiv.Perm (Fin 4)) (a : bkAppendixGroup)
      (T Y ξ α K J : ℝ) (p : ℕ × ℕ) (β w : ℝ),
      Y₀ ≤ Y → 0 < ξ → ξ ≤ 1/32 → 1 ≤ K → θ ≤ δ-α → |β| ≤ w →
      spinPhaseCost p w * spinBendWidth s a Y 1 ≤ K →
      ((spinBendBand s σ a T Y ξ).card:ℝ) ≤ J*(ξ*K*Y^δ + Y^(δ-α)) →
      2*spinTestBudget s σ T Y ξ p β a ≤ (2*C + 4*(J+B))*(ξ*K*Y^δ + Y^(δ-α)) := by
  obtain ⟨C,R,hc,hr,ho⟩ := spinOuter_count A δ ν cap
  obtain ⟨B,θ,S,hb,hθ,hθ',hs,heq,hbdy⟩ := spin_boundary_count A δ ν hδ₁ hδ₂ cap
  refine ⟨C,B,θ,max R S,hc,hb,hθ,hθ',hr.trans_le (le_max_left _ _),heq,?_⟩
  intro s σ a T Y ξ α K J p β w hy hξ hξ' hk ha hw hp hd
  obtain ⟨hR,hS⟩ := max_le_iff.mp hy
  have hy' : 1 ≤ Y := by linarith
  have hy₀ : 0 < Y := by linarith
  have hn : 0 ≤ bisectorFrobeniusSq (spinEmbed a) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  exact spinTestBudget_count s σ a T Y ξ δ θ α K C B J p β hy' hξ hk ha hc.le hb.le
    (ho Y hR) (hbdy Y ξ hS hξ hξ') ((mul_le_mul_of_nonneg_right
      (spinPhaseCost_mono p hw) (by unfold spinBendWidth; positivity)).trans hp) hd

end Kontorovich.ApollonianLocalGlobal
