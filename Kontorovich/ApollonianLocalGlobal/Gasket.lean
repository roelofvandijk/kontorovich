module

public import Kontorovich.ApollonianLocalGlobal.GeometryFill
import Kontorovich.ApollonianLocalGlobal.GeometryDisjoint
import Kontorovich.ApollonianLocalGlobal.Mod24

/-! Initial circles, recursive filling, and the missing-curvature count. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal.PrimitiveIntegralPacking
open scoped Classical

/-- Initial disks and all finite generations of recursive gap filling. -/
def gasket (P : PrimitiveIntegralPacking) : Set CircleCoordinates :=
  {c | (∃ i, P.initial.circle i = c) ∨ ∃ i, CircleFrame.Fills P.initial i c}

theorem gasket_eq_packing (P : PrimitiveIntegralPacking) : P.gasket = P.initial.packing :=
  Set.ext fun c => (P.initial.mem_packing_iff c).symm

theorem gasket_disjoint (P : PrimitiveIntegralPacking) :
    P.gasket.Pairwise fun c d => Disjoint (circleInterior c) (circleInterior d) := by
  rw [gasket_eq_packing]
  exact P.initial.packing_disjoint

theorem gasket_integral (P : PrimitiveIntegralPacking) {c : CircleCoordinates}
    (hc : c ∈ P.gasket) : ∃ n : ℤ, c 0 = (n : ℝ) :=
  P.initial.integral_of_frame P.initialBends (fun i => (P.initialBends_cast i).symm)
    (P.gasket_eq_packing ▸ hc : c ∈ P.initial.packing)

def gasketBends (P : PrimitiveIntegralPacking) : Set ℤ :=
  {n | ∃ c ∈ P.gasket, c 0 = (n : ℝ)}

theorem gasketBends_eq (P : PrimitiveIntegralPacking) : P.gasketBends = bends P.seed := by
  unfold gasketBends
  rw [gasket_eq_packing]
  exact P.curvatures_eq_bends

theorem gasket_admissible (P : PrimitiveIntegralPacking) (n : ℕ) :
    n ∈ admissible P.gasketBends ↔ ∃ b ∈ P.gasketBends, b ≡ (n : ℤ) [ZMOD 24] := by
  rw [gasketBends_eq]
  exact admissible_iff_mod24 P.seed n

/-- The positive integers through N represented modulo every positive modulus
but absent from the packing. Theorem `gasket_admissible` reduces this test to 24. -/
def missing (P : PrimitiveIntegralPacking) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n =>
    n ∈ admissible P.gasketBends ∧ (n : ℤ) ∉ P.gasketBends

theorem missing_eq (P : PrimitiveIntegralPacking) (N : ℕ) :
    P.missing N = exceptions (bends P.seed) N := by
  rw [← P.gasketBends_eq]
  ext n
  simp only [missing, exceptions, candidates, Finset.mem_filter, and_assoc]


end Kontorovich.ApollonianLocalGlobal.PrimitiveIntegralPacking
