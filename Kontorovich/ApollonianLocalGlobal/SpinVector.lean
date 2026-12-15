module
public import Kontorovich.ApollonianLocalGlobal.SpinReduction

/-! BK (5.14), (6.6). The pushforward of the uniform distribution
on the spin quotient is uniform on the even vector orbit. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Classical

def spinWord (g : bkAppendixGroup) : List (Fin 4) :=
  (spin_even_word g.val g.property).choose

theorem spinWord_spec (g : bkAppendixGroup) : Even (spinWord g).length ∧
    ∀ v, spinAct g.val (spinForm v) = spinForm (orbit v (spinWord g)) :=
  (spin_even_word g.val g.property).choose_spec

def spinProject (q : ℕ) : bkAppendixGroup →* BKAppendixQuotient (4*q) :=
  (bkAppendixReduction (4*q)).subgroupMap bkAppendixGroup

def spinRep (q : ℕ) (g : BKAppendixQuotient (4*q)) : bkAppendixGroup :=
  ⟨g.property.choose,g.property.choose_spec.1⟩

def spinVector (q : ℕ) (v : Quad) (g : BKAppendixQuotient (4*q)) :=
  reduceQuad q (orbit v (spinWord (spinRep q g)))

theorem spinVector_project (q : ℕ) (v : Quad) (g : bkAppendixGroup) :
    spinVector q v (spinProject q g) = reduceQuad q (orbit v (spinWord g)) := by
  exact spin_vector_congruence q _ _ _ _ (spinWord_spec (spinRep q (spinProject q g))).2
    (spinWord_spec g).2 (spinProject q g).property.choose_spec.2 v

private theorem spinVector_left (q : ℕ) (v : Quad) (g : bkAppendixGroup)
    (x : BKAppendixQuotient (4*q)) :
    spinVector q v (spinProject q g*x) = ringOrbit (spinVector q v x) (spinWord g) := by
  let h := spinRep q x
  have he : spinProject q h = x := Subtype.ext x.property.choose_spec.2
  rw [← he,← map_mul,spinVector_project,spinVector_project]
  have hv : orbit v (spinWord (g*h)) = orbit (orbit v (spinWord h)) (spinWord g) := by
    apply spinForm_injective
    rw [← (spinWord_spec (g*h)).2,Subgroup.coe_mul,spinAct_mul,
      (spinWord_spec h).2,(spinWord_spec g).2]
  rw [hv]
  exact (ringOrbit_intCast _ _).symm

theorem spinVector_image (q : ℕ) [NeZero q] (v : Quad) :
    univ.image (spinVector q v) = evenRingOrbit (reduceQuad q v) := by
  ext x
  simp only [evenRingOrbit,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨_,(spinWord_spec (spinRep q g)).1,ringOrbit_intCast _ _⟩
  rintro ⟨w,hw,rfl⟩
  obtain ⟨g,hg,h⟩ := spin_lift_even w hw
  let G : bkAppendixGroup := ⟨g,hg⟩
  refine ⟨spinProject q G,?_⟩
  have he := spinForm_injective (((spinWord_spec G).2 v).symm.trans (h v))
  rw [spinVector_project,he]
  exact (ringOrbit_intCast _ _).symm

private theorem spinVector_one (q : ℕ) (v : Quad) : spinVector q v 1 = reduceQuad q v := by
  have he : orbit v (spinWord 1) = v :=
    spinForm_injective (((spinWord_spec 1).2 v).symm.trans (spinAct_one _))
  rw [← map_one (spinProject q),spinVector_project,he]

private theorem spinVector_fibre (q : ℕ) [NeZero q] (v : Quad)
    (x : Fin 4 → ZMod q) (hx : x ∈ evenRingOrbit (reduceQuad q v)) :
    (univ.filter fun g => spinVector q v g = x).card =
      (univ.filter fun g => spinVector q v g = reduceQuad q v).card := by
  rw [← spinVector_image] at hx
  obtain ⟨g,_,rfl⟩ := mem_image.mp hx
  have hh (a b : BKAppendixQuotient (4*q)) (h : spinVector q v a = spinVector q v b)
      (k : BKAppendixQuotient (4*q)) : spinVector q v (k*a) = spinVector q v (k*b) := by
    have hk : spinProject q (spinRep q k) = k := Subtype.ext k.property.choose_spec.2
    rw [← hk,spinVector_left,spinVector_left,h]
  rw [← spinVector_one q v]
  refine card_bij' (fun a _ => g⁻¹*a) (fun b _ => g*b) ?_ ?_ (fun _ _ => by simp) (fun _ _ => by simp)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,by simpa using hh a g (mem_filter.mp ha).2 g⁻¹⟩
  · intro b hb
    exact mem_filter.mpr ⟨mem_univ _,by simpa using hh b 1 (mem_filter.mp hb).2 g⟩

private theorem spinVector_index (q : ℕ) [NeZero q] (v : Quad)
    (x : Fin 4 → ZMod q) (hx : x ∈ evenRingOrbit (reduceQuad q v)) :
    Fintype.card (BKAppendixQuotient (4*q)) =
      (evenRingOrbit (reduceQuad q v)).card *
        (univ.filter fun g => spinVector q v g = x).card := by
  have hm : ∀ g ∈ univ, spinVector q v g ∈ evenRingOrbit (reduceQuad q v) := by
    intro g hg
    rw [← spinVector_image]
    exact mem_image_of_mem _ hg
  rw [← card_univ,card_eq_sum_card_fiberwise hm]
  exact sum_const_nat fun y hy => (spinVector_fibre q v y hy).trans (spinVector_fibre q v x hx).symm

private theorem spinVector_translate (q : ℕ) (v : Quad) (k a b : BKAppendixQuotient (4*q))
    (h : spinVector q v a = spinVector q v b) :
    spinVector q v (k*a) = spinVector q v (k*b) := by
  have hk : spinProject q (spinRep q k) = k := Subtype.ext k.property.choose_spec.2
  rw [← hk,spinVector_left,spinVector_left,h]

theorem spinVector_cosets (q : ℕ) [NeZero q] (v : Quad) :
    ∃ H : Subgroup bkAppendixGroup, (spinProject q).ker ≤ H ∧
      H.index = (evenRingOrbit (reduceQuad q v)).card ∧
      ∀ a b : bkAppendixGroup, a⁻¹*b ∈ H ↔
        reduceQuad q (orbit v (spinWord b)) = reduceQuad q (orbit v (spinWord a)) := by
  let G := BKAppendixQuotient (4*q)
  let f := spinVector q v
  let S : Subgroup G := {
    carrier := {a | f a = f 1}
    one_mem' := rfl
    mul_mem' := by
      intro a b ha hb
      change f a = f 1 at ha
      exact (show f (a*b) = f a by simpa only [mul_one] using spinVector_translate q v a b 1 hb).trans ha
    inv_mem' := by
      intro a ha
      change f a⁻¹ = f 1
      simpa only [inv_mul_cancel,mul_one] using (spinVector_translate q v a⁻¹ a 1 ha).symm }
  refine ⟨S.comap (spinProject q),?_,?_,?_⟩
  · intro a ha
    change spinProject q a = 1 at ha
    exact Subgroup.mem_comap.mpr (ha.symm ▸ S.one_mem)
  · have hs : Function.Surjective (spinProject q) :=
      fun x => ⟨spinRep q x,Subtype.ext x.property.choose_spec.2⟩
    rw [Subgroup.index_comap_of_surjective _ hs]
    have hm : f 1 ∈ evenRingOrbit (reduceQuad q v) := by
      rw [← spinVector_image]
      exact mem_image_of_mem _ (mem_univ _)
    have hi := spinVector_index q v (f 1) hm
    have hc : Nat.card S = (univ.filter fun g => spinVector q v g = f 1).card := by
      rw [Nat.card_eq_fintype_card]
      apply Fintype.card_of_subtype
      intro x
      rw [mem_filter,and_iff_right (mem_univ _)]
      rfl
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := S))
    rw [S.index_mul_card,hc,Nat.card_eq_fintype_card]
    exact hi
  · intro a b
    rw [Subgroup.mem_comap,map_mul,map_inv,← spinVector_project,← spinVector_project]
    change f ((spinProject q a)⁻¹*spinProject q b) = f 1 ↔ _
    constructor
    · intro he
      simpa only [mul_inv_cancel_left,mul_one] using
        spinVector_translate q v (spinProject q a) _ _ he
    · intro he
      simpa only [inv_mul_cancel] using spinVector_translate q v (spinProject q a)⁻¹ _ _ he

end Kontorovich.ApollonianLocalGlobal
