module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! BK Appendix A, Lemma A.3. Assemble the prime-power products in their
original order using the CRT maps of the two generating subgroups. -/
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

variable {I G : Type*} [Group G] {K : I → Type*} [∀ i, Group (K i)]

/-- The product of the reductions of a subgroup, valued in its local images. -/
def subgroupCRTMap (ρ : ∀ i, G →* K i) (H : Subgroup G) :
    H →* (∀ i, H.map (ρ i)) where
  toFun x i := (ρ i).subgroupMap H x
  map_one' := funext fun i => map_one ((ρ i).subgroupMap H)
  map_mul' x y := funext fun i => map_mul ((ρ i).subgroupMap H) x y

/-- The reduction of a fixed ordered product set is the product of its local
ordered product sets, provided each subgroup maps onto its local image product. -/
theorem orderedSubgroupProduct_crt_iff {k : ℕ} (ρ : ∀ i, G →* K i)
    (H : Fin k → Subgroup G) (hsurj : ∀ j, Function.Surjective (subgroupCRTMap ρ (H j)))
    (x : ∀ i, K i) :
    (∃ a : Fin k → G, (∀ j, a j ∈ H j) ∧ ∀ i, ρ i (List.ofFn a).prod = x i) ↔
      ∀ i, ∃ a : Fin k → K i, (∀ j, a j ∈ (H j).map (ρ i)) ∧ (List.ofFn a).prod = x i := by
  constructor
  · rintro ⟨a, ha, hp⟩ i
    refine ⟨fun j => ρ i (a j), fun j => ⟨a j, ha j, rfl⟩, ?_⟩
    rw [List.ofFn_comp', ← map_list_prod]
    exact hp i
  · intro hlocal
    choose b hb hprod using hlocal
    let y (j : Fin k) (i : I) : (H j).map (ρ i) := ⟨b i j, hb i j⟩
    choose a ha using fun j => hsurj j (y j)
    refine ⟨fun j => (a j : G), fun j => (a j).property, ?_⟩
    intro i
    have hc (j : Fin k) : ρ i (a j : G) = b i j :=
      congrArg (fun v : ∀ i, (H j).map (ρ i) => (v i : K i)) (ha j)
    rw [map_list_prod, ← List.ofFn_comp']
    simp_rw [hc]
    exact hprod i

/-- The factor list starts with `H₁`, then alternates through `k` pairs. -/
def alternatingSubgroups (k : ℕ) (H₁ H₂ : Subgroup G) : Fin (2 * k) → Subgroup G :=
  fun j => if j.val % 2 = 0 then H₁ else H₂

end Kontorovich.ApollonianLocalGlobal
