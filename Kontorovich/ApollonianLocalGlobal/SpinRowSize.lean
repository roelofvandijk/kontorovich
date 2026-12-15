module

public import Kontorovich.ApollonianLocalGlobal.SpinRow
public import Kontorovich.ApollonianLocalGlobal.SpinRowSizePrimal

/-! BK Lemma 5.2. Conjugate the transpose action to the ordinary
reflection action, with the word read in reverse. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open Finset
open scoped Classical

def spinRowConjugate {R : Type*} [CommRing R] (x : Fin 4 → R) : Fin 4 → R :=
  fun i => 2*x i - (x 0 + x 1 + x 2 + x 3)

private theorem spinRowConjugate_reflect (i : Fin 4) (x : Quad) :
    spinRowConjugate (dualReflect i x) = reflect i (spinRowConjugate x) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinRowConjugate, dualReflect, reflect, total] <;> ring

private theorem spinRowConjugate_word (x : Quad) (w : List (Fin 4)) :
    spinRowConjugate (dualWord x w) = orbit (spinRowConjugate x) w.reverse := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change spinRowConjugate (dualReflect i (dualWord x w)) =
      orbit (spinRowConjugate x) ((i::w).reverse)
    rw [spinRowConjugate_reflect, ih, List.reverse_cons]
    simp only [orbit, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem spinRow_primal_card {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (j : Fin 4) :
    p^3 ≤ 16 * (evenRingOrbit (reduceQuad p (spinRowConjugate (Pi.single j (1 : ℤ))))).card := by
  let v := reduceQuad p (spinRowConjugate (Pi.single j (1 : ℤ)))
  let x : Fin 4 → ZMod p := ![1,-1,-1,-1]
  let e : Equiv.Perm (Fin 4) := Equiv.swap 0 j
  have hsum : total (Pi.single j (1 : ℤ)) = 1 := by
    fin_cases j <;> norm_num [total, Pi.single_apply]
  have hv (i : Fin 4) : v i = if i = j then 1 else -1 := by
    change ((2*(Pi.single j (1 : ℤ) : Quad) i - total (Pi.single j (1 : ℤ)) : ℤ) : ZMod p) = _
    rw [hsum]
    by_cases h : i = j
    · subst i
      norm_num [Pi.single_apply]
    · norm_num [Pi.single_apply, h]
  have hcomp : v ∘ e = x := by
    funext i
    have he : e i = j ↔ i = 0 := by
      rw [← show e 0 = j from Equiv.swap_apply_left 0 j, e.injective.eq_iff]
    change v (e i) = x i
    simp only [hv, he]
    fin_cases i <;> simp [x]
  let f (z : Fin 4 → ZMod p) := z ∘ e
  have hsub : (evenRingOrbit x).image f ⊆ evenRingOrbit v := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    have he : f y ∘ e = y := by
      funext i
      change y (Equiv.swap 0 j (Equiv.swap 0 j i)) = y i
      rw [Equiv.swap_apply_self]
    apply orbit_perm v (f y) e
    simpa only [he, hcomp] using hy
  have hinj : Function.Injective f := by
    intro y z he
    funext i
    have hh := congrFun he (e i)
    change y (Equiv.swap 0 j (Equiv.swap 0 j i)) = z (Equiv.swap 0 j (Equiv.swap 0 j i)) at hh
    simpa only [Equiv.swap_apply_self] using hh
  have hc := card_le_card hsub
  rw [card_image_of_injective _ hinj] at hc
  exact (spinRow_primal_card_zero hp).trans (Nat.mul_le_mul_left _ hc)

theorem spinRowOrbit_card_lower {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (j : Fin 4) :
    p^3 ≤ 16 * (spinRowOrbit p j).card := by
  let v := reduceQuad p (spinRowConjugate (Pi.single j (1 : ℤ)))
  have hsub : evenRingOrbit v ⊆ (spinRowOrbit p j).image spinRowConjugate := by
    intro z hz
    simp only [evenRingOrbit, mem_filter, mem_univ, true_and] at hz
    obtain ⟨w, hw, he⟩ := hz
    obtain ⟨g, hg, hgw⟩ := spin_lift_even w.reverse (by simpa using hw)
    let G : bkAppendixGroup := ⟨g, hg⟩
    have hword (x : Quad) : orbit x (spinWord G) = orbit x w.reverse :=
      spinForm_injective (((spinWord_spec G).2 x).symm.trans (hgw x))
    have hr : outputRow j (spinWord G) = outputRow j w.reverse := by
      funext i
      let x : Quad := Pi.single i 1
      have hh := (outputRow_pair j (spinWord G) x).trans
        ((congrFun (hword x) j).trans (outputRow_pair j w.reverse x).symm)
      simpa [x, dotProduct_single] using hh
    refine mem_image.mpr ⟨reduceQuad p (outputRow j (spinWord G)),
      (mem_spinRowOrbit p j _).mpr ⟨G, rfl⟩, ?_⟩
    have hcomm (r : Quad) : spinRowConjugate (reduceQuad p r) = reduceQuad p (spinRowConjugate r) := by
      funext i
      simp [spinRowConjugate, reduceQuad]
    rw [hr, hcomm, outputRow, spinRowConjugate_word, List.reverse_reverse]
    exact (ringOrbit_intCast _ _).symm.trans he
  have hc := (card_le_card hsub).trans card_image_le
  exact (spinRow_primal_card hp j).trans (Nat.mul_le_mul_left _ hc)

end Kontorovich.ApollonianLocalGlobal
