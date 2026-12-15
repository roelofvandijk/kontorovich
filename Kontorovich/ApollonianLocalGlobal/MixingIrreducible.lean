module

public import Kontorovich.ApollonianLocalGlobal.MixingRepSpherical

/-! Closed invariant subspaces of the unitary actions in BK (4.7). -/

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

/-- A unitary action is topologically irreducible when its Hilbert space is
nonzero and its only closed invariant subspaces are zero and the whole space. -/
def BKTopologicallyIrreducible {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V, IsClosed (W : Set V) →
    (∀ g v, v ∈ W → ρ.operator g v ∈ W) → W = ⊥ ∨ W = ⊤

end Kontorovich.ApollonianLocalGlobal
