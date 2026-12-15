module

public import Kontorovich.ApollonianLocalGlobal.ShiftedForms
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! BK §§3, 6. A list retains repeated products. The label permutation and scale
may be selected separately on each dyadic shell and each admissible class.
Weights include division by the expected main term on the chosen shell. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Classical ArithmeticFunction.Moebius
open CircleMethod

structure Sample where
  leftWord : List (Fin 4)
  rightWord : List (Fin 4)
  x : ℕ
  y : ℕ
  weight : ℝ
  nonneg : 0 ≤ weight

structure Window where
  labels : Equiv.Perm (Fin 4)
  rows : List Sample
  U : ℕ
  Q : ℕ
  width : ℝ
  width_pos : 0 < width

def value (s : Seed) (W : Window) (r : Sample) : ℤ :=
  shifted (frame s (r.rightWord ++ r.leftWord) W.labels) r.x r.y

def exactWeight (r : Sample) : ℝ :=
  if IsCoprime (2 * (r.x : ℤ)) (r.y : ℤ) then r.weight else 0

def truncatedWeight (W : Window) (r : Sample) : ℝ :=
  r.weight * ∑ d ∈ (Nat.gcd (2*r.x) r.y).divisors.filter (· < W.U), (μ d : ℝ)

def count (s : Seed) (W : Window) (w : Sample → ℝ) (n : ℕ) : ℝ :=
  (W.rows.map fun r => if value s W r = (n : ℤ) then w r else 0).sum

theorem count_zero (s : Seed) (W : Window) (n : ℕ) (hn : (n : ℤ) ∉ bends s) :
    count s W exactWeight n = 0 := by
  have hz (r : Sample) : (if value s W r = (n : ℤ) then exactWeight r else 0) = 0 := by
    unfold exactWeight
    split
    · rename_i h
      split
      · rename_i hc
        have hm : value s W r ∈ bends s :=
          shifted_mem s (r.rightWord ++ r.leftWord) W.labels r.x r.y hc
        rw [h] at hm
        exact (hn hm).elim
      · rfl
    · rfl
  unfold count
  simp_rw [hz]
  simp

/-- Fourier transform of the periodized triangular major-arc cutoff.
The zero frequency uses the removable value of sinc. -/
def majorKernel (W : Window) (m : ℤ) : ℝ :=
  let t := Real.pi * W.width * (m : ℝ)
  let sinc := if m = 0 then (1 : ℝ) else Real.sin t / t
  W.width * sinc ^ 2 *
    ∑ q ∈ Finset.Ico 1 W.Q, ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
      (stdExp ((a : ℝ) * m / q)).re

def major (s : Seed) (W : Window) (w : Sample → ℝ) (n : ℕ) : ℝ :=
  (W.rows.map fun r => w r * majorKernel W (value s W r - n)).sum

def minor (s : Seed) (W : Window) (n : ℕ) : ℝ :=
  count s W (truncatedWeight W) n - major s W (truncatedWeight W) n

end Kontorovich.ApollonianLocalGlobal
