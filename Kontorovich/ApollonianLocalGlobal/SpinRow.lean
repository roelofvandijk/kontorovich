module

public import Kontorovich.ApollonianLocalGlobal.SpinCoset

/-! BK Lemma 5.2. The reduction of an output row is a right-coset
coordinate. Its stabilizer contains the spin center and principal kernel. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open Finset
open scoped Classical

def spinRow (q : ℕ) (j : Fin 4) (g : BKAppendixQuotient (4*q)) : Fin 4 → ZMod q :=
  reduceQuad q (outputRow j (spinWord (spinRep q g)))

def spinRowOrbit (q : ℕ) [NeZero q] (j : Fin 4) : Finset (Fin 4 → ZMod q) :=
  univ.image (spinRow q j)

private theorem spinRow_project (q : ℕ) (j : Fin 4) (g : bkAppendixGroup) :
    spinRow q j (spinProject q g) = reduceQuad q (outputRow j (spinWord g)) := by
  exact spin_row_congruence q _ _ _ _ (spinWord_spec (spinRep q (spinProject q g))).2
    (spinWord_spec g).2 (spinProject q g).property.choose_spec.2 j

theorem mem_spinRowOrbit (q : ℕ) [NeZero q] (j : Fin 4) (x : Fin 4 → ZMod q) :
    x ∈ spinRowOrbit q j ↔ ∃ b : bkAppendixGroup, reduceQuad q (outputRow j (spinWord b)) = x := by
  unfold spinRowOrbit
  rw [mem_image]
  constructor
  · rintro ⟨g, _, h⟩
    exact ⟨spinRep q g, h⟩
  · rintro ⟨b, hb⟩
    exact ⟨spinProject q b, mem_univ _, (spinRow_project q j b).trans hb⟩

private theorem spinRow_mul_apply (q : ℕ) (j i : Fin 4) (g k : bkAppendixGroup) :
    reduceQuad q (outputRow j (spinWord (g*k))) i =
      reduceQuad q (outputRow j (spinWord g)) ⬝ᵥ
        reduceQuad q (orbit (Pi.single i 1) (spinWord k)) := by
  let v : Quad := Pi.single i 1
  calc
    _ = ((orbit v (spinWord (g*k)) j : ℤ) : ZMod q) := by
      rw [← outputRow_pair, dotProduct_single, mul_one]
      rfl
    _ = ((orbit (orbit v (spinWord k)) (spinWord g) j : ℤ) : ZMod q) := by
      rw [spinWord_mul]
      simp only [orbit, List.foldl_append]
    _ = _ := by rw [reduce_dot, outputRow_pair]

private theorem spinRow_translate (q : ℕ) (j : Fin 4) (a b k : BKAppendixQuotient (4*q))
    (h : spinRow q j a = spinRow q j b) :
    spinRow q j (a*k) = spinRow q j (b*k) := by
  let A := spinRep q a
  let B := spinRep q b
  let K := spinRep q k
  have ha : spinProject q A = a := Subtype.ext a.property.choose_spec.2
  have hb : spinProject q B = b := Subtype.ext b.property.choose_spec.2
  have hk : spinProject q K = k := Subtype.ext k.property.choose_spec.2
  rw [← ha, ← hb, spinRow_project, spinRow_project] at h
  rw [← ha, ← hb, ← hk, ← map_mul, ← map_mul, spinRow_project, spinRow_project]
  funext i
  rw [spinRow_mul_apply, spinRow_mul_apply, h]

private theorem spinRow_fibre (q : ℕ) [NeZero q] (j : Fin 4)
    (x : Fin 4 → ZMod q) (hx : x ∈ spinRowOrbit q j) :
    (univ.filter fun g => spinRow q j g = x).card =
      (univ.filter fun g => spinRow q j g = spinRow q j 1).card := by
  unfold spinRowOrbit at hx
  obtain ⟨g, _, rfl⟩ := mem_image.mp hx
  refine card_bij' (fun a _ => a*g⁻¹) (fun b _ => b*g) ?_ ?_
    (fun _ _ => by simp [mul_assoc]) (fun _ _ => by simp [mul_assoc])
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, by
      simpa using spinRow_translate q j a g g⁻¹ (mem_filter.mp ha).2⟩
  · intro b hb
    exact mem_filter.mpr ⟨mem_univ _, by
      simpa using spinRow_translate q j b 1 g (mem_filter.mp hb).2⟩

private theorem spinRow_index (q : ℕ) [NeZero q] (j : Fin 4) :
    Fintype.card (BKAppendixQuotient (4*q)) =
      (spinRowOrbit q j).card * (univ.filter fun g => spinRow q j g = spinRow q j 1).card := by
  have hm : ∀ g ∈ univ, spinRow q j g ∈ spinRowOrbit q j :=
    fun g hg => mem_image_of_mem _ hg
  rw [← card_univ, card_eq_sum_card_fiberwise hm]
  exact sum_const_nat fun y hy => spinRow_fibre q j y hy

theorem spinRow_cosets (q : ℕ) [NeZero q] (j : Fin 4) :
    ∃ H : Subgroup bkAppendixGroup, (spinProject q).ker ≤ H ∧ spinMinus ∈ H ∧
      H.index = (spinRowOrbit q j).card ∧
      ∀ a b : bkAppendixGroup, b*a⁻¹ ∈ H ↔
        reduceQuad q (outputRow j (spinWord b)) = reduceQuad q (outputRow j (spinWord a)) := by
  let G := BKAppendixQuotient (4*q)
  let f := spinRow q j
  let S : Subgroup G := {
    carrier := {a | f a = f 1}
    one_mem' := rfl
    mul_mem' := by
      intro a b ha hb
      change f b = f 1 at hb
      exact (show f (a*b) = f b by
        simpa only [one_mul] using spinRow_translate q j a 1 b ha).trans hb
    inv_mem' := by
      intro a ha
      change f a⁻¹ = f 1
      simpa only [mul_inv_cancel, one_mul] using (spinRow_translate q j a 1 a⁻¹ ha).symm }
  refine ⟨S.comap (spinProject q), ?_, ?_, ?_, ?_⟩
  · intro a ha
    change spinProject q a = 1 at ha
    exact Subgroup.mem_comap.mpr (ha.symm ▸ S.one_mem)
  · rw [Subgroup.mem_comap]
    change f (spinProject q spinMinus) = f 1
    dsimp only [f]
    rw [← map_one (spinProject q), spinRow_project, spinRow_project]
    funext i
    have hv (v : Quad) : orbit v (spinWord spinMinus) = orbit v (spinWord 1) := by
      apply spinForm_injective
      rw [← (spinWord_spec spinMinus).2, ← (spinWord_spec 1).2]
      exact spinAct_neg 1 _
    have hi := congrArg (fun v : Quad => (v j : ZMod q)) (hv (Pi.single i 1))
    simpa only [reduceQuad, ← outputRow_pair, dotProduct_single, mul_one] using hi
  · have hs : Function.Surjective (spinProject q) :=
      fun x => ⟨spinRep q x, Subtype.ext x.property.choose_spec.2⟩
    rw [Subgroup.index_comap_of_surjective _ hs]
    have hc : Nat.card S = (univ.filter fun g => spinRow q j g = f 1).card := by
      rw [Nat.card_eq_fintype_card]
      apply Fintype.card_of_subtype
      intro x
      rw [mem_filter, and_iff_right (mem_univ _)]
      rfl
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := S))
    rw [S.index_mul_card, hc, Nat.card_eq_fintype_card]
    exact spinRow_index q j
  · intro a b
    rw [Subgroup.mem_comap, map_mul, map_inv, ← spinRow_project, ← spinRow_project]
    change f (spinProject q b * (spinProject q a)⁻¹) = f 1 ↔ _
    constructor
    · intro he
      simpa [f, mul_assoc] using spinRow_translate q j _ _ (spinProject q a) he
    · intro he
      simpa [f] using spinRow_translate q j _ _ (spinProject q a)⁻¹ he

end Kontorovich.ApollonianLocalGlobal
