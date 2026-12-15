module
public import Kontorovich.ApollonianLocalGlobal.CollisionAssemblyFinal
public import Kontorovich.ApollonianLocalGlobal.WordShell
public import Kontorovich.ApollonianLocalGlobal.FrameCorrelation

/-! BK (3.3) and Proposition 5.14. A fixed first word acts injectively.
For a fixed bend, equality of forms determines the four ordered bends.
Thus paying for all first words and the maximal second-orbit fibre is
sufficient, without unique factorization of products. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset TauCeti
open scoped Classical
variable {ι κ : Type*}

def WordShell.quadAt (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
    (z : ι × κ) := frame s (P.right z.2 ++ P.left z.1) σ

def WordShell.bendIndices (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
    (T : ℝ) (a : ℕ) := (P.indices s (σ 0) T).filter fun z => P.quadAt s σ z 0 = (a:ℤ)

private theorem orbit_word_injective (w : List (Fin 4)) : Function.Injective (fun v => orbit v w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons i w ih =>
    intro x y he
    have h : reflect i x = reflect i y := ih he
    simpa only [reflect_twice] using congrArg (reflect i) h

private theorem form_injective_at_bend (v w : Quad) (ha : v 0 = w 0) (hf : form v = form w) :
    v = w := by
  have hA := congrArg BinaryQuadraticForm.a hf
  have hB := congrArg BinaryQuadraticForm.b hf
  have hC := congrArg BinaryQuadraticForm.c hf
  simp only [form] at hA hB hC
  funext i
  fin_cases i <;> norm_num <;> omega

private theorem WordShell.form_occurrences (P : WordShell ι κ) (s : Seed)
    (σ : Equiv.Perm (Fin 4)) (T : ℝ) (a L : ℕ)
    (hL : ∀ v : Quad, (P.J.filter fun k => orbit s.bend (P.right k) = v).card ≤ L)
    (F : BinaryQuadraticForm ℤ) :
    ((P.bendIndices s σ T a).filter fun z => form (P.quadAt s σ z) = F).card ≤ P.I.card * L := by
  let S := (P.bendIndices s σ T a).filter fun z => form (P.quadAt s σ z) = F
  have hm (z : ι × κ) (hz : z ∈ S) :
      z.1 ∈ P.I ∧ z.2 ∈ P.J ∧ P.quadAt s σ z 0 = (a:ℤ) ∧ form (P.quadAt s σ z) = F := by
    obtain ⟨hb,hf⟩ := mem_filter.mp hz
    obtain ⟨hi,ha⟩ := mem_filter.mp hb
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hi).1
    exact ⟨hl,hr,ha,hf⟩
  have sub : S.image Prod.fst ⊆ P.I := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (hm z hz).1
  have hfib (i : ι) (hi : i ∈ S.image Prod.fst) :
      (S.filter fun z => z.1 = i).card ≤ L := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    refine (card_le_card_of_injOn Prod.snd ?_ ?_).trans (hL (orbit s.bend (P.right z.2)))
    · intro w hw
      obtain ⟨hws,hfst⟩ := mem_filter.mp hw
      obtain ⟨_,hj,ha,hf⟩ := hm w hws
      obtain ⟨_,_,ha',hf'⟩ := hm z hz
      have he := form_injective_at_bend _ _ (ha.trans ha'.symm) (hf.trans hf'.symm)
      refine mem_filter.mpr ⟨hj,orbit_word_injective (P.left z.1) ?_⟩
      funext j
      have hg := congrFun he (σ.symm j)
      simpa only [quadAt,frame,Function.comp_apply,Equiv.apply_symm_apply,hfst,orbit,
        List.foldl_append] using hg
    · intro w hw v hv h
      exact Prod.ext ((mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm) h
  calc
    S.card = ∑ i ∈ S.image Prod.fst, (S.filter fun z => z.1 = i).card :=
      card_eq_sum_card_image Prod.fst S
    _ ≤ ∑ _i ∈ S.image Prod.fst, L := sum_le_sum hfib
    _ = (S.image Prod.fst).card * L := by simp
    _ ≤ _ := Nat.mul_le_mul_right L (card_le_card sub)

/-- Proposition 5.14 for the word ensemble at a fixed positive bend.
The extra factor is the first-list size times the second-vector fibre cap. -/
theorem WordShell.collision_count (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (P : WordShell ι κ) (s : Seed)
      (σ : Equiv.Perm (Fin 4)) (T : ℝ) (W : Finset (ℤ × ℤ))
      (A B C : ℤ) (a H M L : ℕ), a ≠ 0 → a ≤ H → 0 < M →
      0 ≤ A → A ≤ H → 0 < C → C ≤ H →
      Int.gcd (Int.gcd A B : ℤ) C = 1 → A*C-B^2 = (a : ℤ)^2 →
      (H : ℤ)^2 ≤ (a : ℤ)^2 * (K : ℤ)^2 →
      (∀ v : Quad, (P.J.filter fun k => orbit s.bend (P.right k) = v).card ≤ L) →
      let I := P.bendIndices s σ T a
      let F := fun z => form (P.quadAt s σ z)
      (∀ z ∈ I, 0 ≤ (F z).a ∧ (F z).a ≤ H ∧ 0 ≤ (F z).c ∧ (F z).c ≤ H) →
      (∑ x ∈ (Ioo (-(M : ℤ)) M).product (Ioo (-(M : ℤ)) M),
        (((I.product W).filter fun y => (F y.1).eval y.2.1 y.2.2 =
          A*x.1^2+2*B*x.1*x.2+C*x.2^2).card : ℝ)) ≤
        ((P.I.card:ℝ)*L) * (D * ((H : ℝ)*M)^ε * ((M : ℝ)^2 + (H : ℝ)*M)) := by
  obtain ⟨D,hD,h⟩ := collision_prop_5_14_indexed (ι := ι × κ) K ε hε
  refine ⟨D,hD,?_⟩
  intro P s σ T W A B C a H M L ha haH hM hA hAH hC hCH hp hd hK hL I F hb
  rw [← Nat.cast_mul]
  refine h I F W A B C a H M (P.I.card*L) ha haH hM hA hAH hC hCH hp hd hK ?_
    (P.form_occurrences s σ T a L hL)
  intro f hf
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hf
  let w := P.right z.2 ++ P.left z.1
  obtain ⟨b,hb',_⟩ := frame_form_primitive s w σ
  have he := (framePhase_data s w σ 1 0 0).2
  change (F z).b = 2*b at hb'
  change (F z).a * (F z).c - ((F z).b / 2)^2 = (P.quadAt s σ z 0)^2 at he
  rw [(mem_filter.mp hz).2, show (F z).b / 2 = b by omega] at he
  exact ⟨b,hb',he,hb z hz⟩

end Kontorovich.ApollonianLocalGlobal
