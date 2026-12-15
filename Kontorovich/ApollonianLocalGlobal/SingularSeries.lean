module

public import Kontorovich.ApollonianLocalGlobal.LocalDensity
public import Kontorovich.ApollonianLocalGlobal.MajorComparison
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! BK (6.6)–(6.8). Use the finite orbit at every level. The
denominator q runs from 1 to Q-1, implemented as d+1 to retain positivity. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

def localRamanujan (q : ℕ) [NeZero q] (n : ℕ) (b : ZMod q) : ℝ :=
  ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
    (ZMod.stdAddChar ((a : ZMod q) * (b - (n : ZMod q))) : ℂ).re

def localOrbit (s : Seed) (σ : Equiv.Perm (Fin 4)) (q : ℕ) [NeZero q] :=
  evenRingOrbit (fun i => (s.bend (σ i) : ZMod q))

def pairSeries (s : Seed) (W : Window) (p : ℕ × ℕ) (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (W.Q - 1),
    (∑ v ∈ localOrbit s W.labels (d+1),
      localRamanujan (d+1) n (linearValue (2 * (p.1 : ZMod (d+1))) p.2 v)) /
        (localOrbit s W.labels (d+1)).card

def coordinateSeries (s : Seed) (W : Window) (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (W.Q - 1),
    (∑ v ∈ localOrbit s W.labels (d+1), localRamanujan (d+1) n (v 3)) /
      (localOrbit s W.labels (d+1)).card

private theorem pairSeries_eq_coordinateSeries (s : Seed) (W : Window) (p : ℕ × ℕ)
    (hp : IsCoprime (2 * (p.1 : ℤ)) (p.2 : ℤ)) (n : ℕ) :
    pairSeries s W p n = coordinateSeries s W n := by
  apply Finset.sum_congr rfl
  intro d _
  apply congrArg (· / ((localOrbit s W.labels (d+1)).card : ℝ))
  simpa only [Int.cast_natCast, localOrbit] using
    sum_evenRingOrbit_primitive (fun i => (s.bend (W.labels i) : ZMod (d+1)))
      (localRamanujan (d+1) n) p.1 p.2 hp

/-- Only the primitive part admits the common coordinate singular series.
The all-pair estimate must still use pairSeries. -/
theorem BoxEnsemble.separate_main (E : BoxEnsemble) (s : Seed) (K : ℤ → ℝ) (n : ℕ) :
    (∑ p ∈ E.primitive, pairSeries s E.window p n * realAtPair s E.window K p n) =
      coordinateSeries s E.window n * ∑ p ∈ E.primitive, realAtPair s E.window K p n := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp => congrArg (· * realAtPair s E.window K p n)
    (pairSeries_eq_coordinateSeries s E.window p (Finset.mem_filter.mp hp).2 n)

end Kontorovich.ApollonianLocalGlobal
