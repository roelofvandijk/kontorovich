module
public import Kontorovich.ApollonianLocalGlobal.SpinSharpAnnulus

/-! BK (5.22). Separate phase variation from jumps of the two sharp tests. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical

variable {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] (K : SpinKernel μ)

def spinCutBend (s : Seed) (σ : Equiv.Perm (Fin 4)) (a : bkAppendixGroup) (g : BKSpinGroup) :=
  spinQuad s.bend (spinEmbed a * g) (σ 0)

def spinPhase (s : Seed) (σ : Equiv.Perm (Fin 4)) (p : ℕ × ℕ) (β : ℝ)
    (a : bkAppendixGroup) (g : BKSpinGroup) :=
  stdExp (-(spinCellValue s σ p (spinEmbed a * g) * β))

theorem spinTest_even (s : Seed) (σ : Equiv.Perm (Fin 4)) (T Y : ℝ)
    (p : ℕ × ℕ) (β : ℝ) (a : bkAppendixGroup) (g : BKSpinGroup) :
    spinTest s σ T Y p β a (-g) = spinTest s σ T Y p β a g := by
  simp [spinTest,spinCellValue,spinAnnulus,bisectorFrobeniusSq,spinQuad_neg]

private theorem spinTest_osc (s : Seed) (σ : Equiv.Perm (Fin 4)) (T Y : ℝ)
    (p : ℕ × ℕ) (β : ℝ) (a : bkAppendixGroup) (g h : BKSpinGroup) {D E : ℝ}
    (hr : spinAnnulus Y h = spinAnnulus Y g)
    (hd : |spinCutBend s σ a g - spinCutBend s σ a h| ≤ D)
    (hb : ¬ |spinCutBend s σ a g - T/100| ≤ D)
    (he : ‖spinPhase s σ p β a g - spinPhase s σ p β a h‖ ≤ E) :
    ‖spinTest s σ T Y p β a g - spinTest s σ T Y p β a h‖ ≤ E := by
  have hc : T/100 < spinCutBend s σ a g ↔ T/100 < spinCutBend s σ a h := by
    rw [abs_le] at hd hb
    constructor <;> intro H <;> by_contra H' <;> apply hb <;> constructor <;> linarith
  change ‖(if T/100 < spinCutBend s σ a g then (spinAnnulus Y g : ℂ)*spinPhase s σ p β a g else 0) -
    (if T/100 < spinCutBend s σ a h then (spinAnnulus Y h : ℂ)*spinPhase s σ p β a h else 0)‖ ≤ E
  simp only [hc,hr]
  have hE := (norm_nonneg _).trans he
  split
  · rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by unfold spinAnnulus; split <;> norm_num)).trans he
  · simpa using hE

theorem SpinKernel.test_error {Y ξ : ℝ} (hY : 0 < Y) (hξ : 0 < ξ) (hξ' : ξ ≤ 1/32)
    (hK : K.B = spinSmallBall (ξ/128)) {u : BKSpinGroup} (hu : u ∈ bkAppendixH3Subgroup 1)
    (s : Seed) (σ : Equiv.Perm (Fin 4)) (T : ℝ) (p : ℕ × ℕ) (β : ℝ) (a : bkAppendixGroup)
    {D E : ℝ} (hv : ∀ l ∈ spinSmallBall (ξ/128), ∀ r ∈ spinSmallBall (ξ/128),
      |spinCutBend s σ a u - spinCutBend s σ a (l*u*r)| ≤ D ∧
      ‖spinPhase s σ p β a u - spinPhase s σ p β a (l*u*r)‖ ≤ E) :
    let f := spinTest s σ T Y p β a
    ‖f u - K.average f u‖ ≤ E + 2*((if |spinCutBend s σ a u - T/100| ≤ D then (1:ℝ) else 0) +
      (if u ∈ spinLayer (Y-4*ξ*Y) (Y+4*ξ*Y) then (1:ℝ) else 0) +
      (if u ∈ spinLayer (2*Y-4*ξ*Y) (2*Y+4*ξ*Y) then (1:ℝ) else 0)) := by
  intro f
  apply K.average_error f (spinTest_measurable ..)
  intro y hy x hx
  rw [hK] at hx hy
  have hi := spinSmallBall_inv (by positivity) hy
  obtain ⟨hd,he⟩ := hv _ hi _ hx
  have hE := (norm_nonneg _).trans he
  have hn (g) : ‖f g‖ ≤ 1 := (spinTest_le ..).trans (by unfold spinAnnulus; split <;> norm_num)
  have ht := (norm_sub_le (f u) (f (y⁻¹*u*x))).trans (add_le_add (hn _) (hn _))
  split_ifs with b c d
  all_goals first | linarith only [ht,hE] | skip
  rename_i h₁ h₂
  simpa using spinTest_osc s σ T Y p β a u _ (spin_annulus_stable hY hξ hξ' hi hx hu h₁ h₂) hd b he

end Kontorovich.ApollonianLocalGlobal
