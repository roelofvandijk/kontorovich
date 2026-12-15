module

public import Kontorovich.ApollonianLocalGlobal.VarjuUnipotent
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.LinearCombination

/-! The half-count in the large-prime proof of BK Appendix A, Lemma A.4. -/
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators Classical Matrix

/-- A set occupying more than half of a finite group has full two-fold product. -/
theorem varju_mul_of_more_than_half {G : Type*} [Group G] [Fintype G]
    (A : Finset G) (hA : Fintype.card G < A.card + A.card) (g : G) :
    ∃ x ∈ A, ∃ y ∈ A, x*y = g := by
  let e : G ≃ G :=
    { toFun := fun y => g*y⁻¹
      invFun := fun x => x⁻¹*g
      left_inv := fun y => by simp [mul_assoc]
      right_inv := fun x => by simp }
  let B := A.map e.toEmbedding
  have hc : B.card = A.card := Finset.card_map _
  have hn : (A ∩ B).Nonempty :=
    Finset.inter_nonempty_of_card_lt_card_add_card
      (Finset.subset_univ A) (Finset.subset_univ B) (by rwa [Finset.card_univ, hc])
  obtain ⟨x, hx⟩ := hn
  obtain ⟨y, hy, hxy⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hx).2
  change g*y⁻¹ = x at hxy
  exact ⟨x, (Finset.mem_inter.mp hx).1, y, hy, by rw [← hxy, mul_assoc, inv_mul_cancel, mul_one]⟩

/-- Double count five translates. Three successful translates at each
point force the selected set to occupy more than half the finite type. -/
private theorem varju_more_than_half_of_five_translates {G : Type*} [Nonempty G] [Fintype G]
    (A : Finset G) (e : Fin 5 → G ≃ G)
    (hs : ∀ g, 3 ≤ (Finset.univ.filter (fun j => e j g ∈ A)).card) :
    Fintype.card G < A.card + A.card := by
  have hc (j : Fin 5) : (Finset.univ.filter (fun g => e j g ∈ A)).card = A.card := by
    refine Finset.card_bij' (fun g _ => e j g) (fun g _ => (e j).symm g) ?_ ?_ ?_ ?_
    · intro g hg
      exact (Finset.mem_filter.mp hg).2
    · intro g hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hg⟩
    · intro g _
      exact (e j).symm_apply_apply g
    · intro g _
      exact (e j).apply_symm_apply g
  have hsum : (∑ g : G, (Finset.univ.filter (fun j => e j g ∈ A)).card) =
      ∑ j : Fin 5, (Finset.univ.filter (fun g => e j g ∈ A)).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hcone : (∑ g : G, 3) ≤ ∑ g : G, (Finset.univ.filter (fun j => e j g ∈ A)).card :=
    Finset.sum_le_sum (fun g _ => hs g)
  rw [hsum] at hcone
  simp only [hc, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hcone
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  nlinarith

/-- A maximal ideal of a ring receiving `ZMod (p^m)` has residue characteristic `p`. -/
private theorem varju_maximal_residue_char {R : Type*} [CommRing R] {p m : ℕ} [Fact p.Prime]
    (φ : ZMod (p^m) →+* R) (M : Ideal R) [M.IsMaximal] : CharP (R ⧸ M) p := by
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr ?_
  apply eq_zero_of_pow_eq_zero (n := m)
  let ψ := (Ideal.Quotient.mk M).comp φ
  rw [← Nat.cast_pow, ← map_natCast ψ, ZMod.natCast_self, map_zero]

/-- A ring spanned by `1` and `i` over `ZMod (p^m)` has at most two maximal
ideals. Their residue product is a quotient of the two-dimensional residue space. -/
theorem varju_maximal_ideals_le_two {R : Type*} [CommRing R] {p m : ℕ} [Fact p.Prime]
    [Fintype {M : Ideal R // M.IsMaximal}] (φ : ZMod (p^m) →+* R) (i : R)
    (hspan : ∀ x : R, ∃ a b : ZMod (p^m), x = φ a + φ b*i) :
    Fintype.card {M : Ideal R // M.IsMaximal} ≤ 2 := by
  classical
  let I := {M : Ideal R // M.IsMaximal}
  let f (M : I) := M.val
  let Q (M : I) := R ⧸ f M
  have hp : p.Prime := Fact.out
  have hpair : Pairwise (Function.onFun IsCoprime f) := by
    intro M N hMN
    change IsCoprime M.val N.val
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra ht
    have hM := M.property.eq_of_le ht (le_sup_left : M.val ≤ M.val ⊔ N.val)
    have hN := N.property.eq_of_le ht (le_sup_right : N.val ≤ M.val ⊔ N.val)
    exact hMN (Subtype.ext (hM.trans hN.symm))
  let C := Ideal.quotientInfRingEquivPiQuotient f hpair
  let e (M : I) : ZMod p →+* Q M := by
    let _ : (f M).IsMaximal := M.property
    let _ : CharP (Q M) p := varju_maximal_residue_char φ (f M)
    exact ZMod.castHom (dvd_refl p) (Q M)
  let F (z : ZMod p × ZMod p) (M : I) : Q M :=
    e M z.1 + e M z.2 * Ideal.Quotient.mk (f M) i
  have he (M : I) (a : ZMod (p^m)) :
      e M (a.val : ZMod p) = Ideal.Quotient.mk (f M) (φ a) := by
    rw [map_natCast]
    have h := congrArg ((Ideal.Quotient.mk (f M)).comp φ) (ZMod.natCast_zmod_val a)
    simpa only [RingHom.comp_apply, map_natCast] using h
  have hsurj : Function.Surjective F := by
    intro x
    obtain ⟨y, hy⟩ := C.surjective x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, b, hab⟩ := hspan z
    refine ⟨((a.val : ZMod p), (b.val : ZMod p)), ?_⟩
    funext M
    have h := congrFun hy M
    change Ideal.Quotient.mk (f M) z = x M at h
    change e M (a.val : ZMod p) + e M (b.val : ZMod p) * Ideal.Quotient.mk (f M) i = x M
    rw [he, he, ← map_mul, ← map_add, ← hab, h]
  let _ : Finite (∀ M : I, Q M) := Finite.of_surjective F hsurj
  let _ : Fintype (∀ M : I, Q M) := Fintype.ofFinite _
  have hinj : Function.Injective (fun z : I → ZMod p => fun M => e M (z M)) := by
    intro x y h
    funext M
    let _ : (f M).IsMaximal := M.property
    exact (e M).injective (congrFun h M)
  have hc := (Fintype.card_le_of_injective _ hinj).trans (Fintype.card_le_of_surjective F hsurj)
  rw [Fintype.card_fun, Fintype.card_prod, ZMod.card] at hc
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (by simpa only [pow_two] using hc)

/-- With at most two maximal ideals, a lower-left unit occurs in at least
three of the five lower unipotent translates. The unit-pivot set is therefore
larger than half the determinant-one group. -/
theorem varju_unit_lower_left_more_than_half {R : Type*} [CommRing R] [Fintype R]
    {p m : ℕ} [Fact p.Prime] [Fintype {M : Ideal R // M.IsMaximal}]
    (hp₅ : 5 ≤ p) (φ : ZMod (p^m) →+* R)
    (hmax : Fintype.card {M : Ideal R // M.IsMaximal} ≤ 2) :
    let G := Matrix.SpecialLinearGroup (Fin 2) R
    let A : Finset G := Finset.univ.filter (fun g => IsUnit (g.val 1 0))
    Fintype.card G < A.card + A.card := by
  classical
  dsimp only
  let G := Matrix.SpecialLinearGroup (Fin 2) R
  let A : Finset G := Finset.univ.filter (fun g => IsUnit (g.val 1 0))
  let e (j : Fin 5) : G ≃ G := Equiv.mulLeft (varjuLowerUnipotent (j.val : R))
  change Fintype.card G < A.card + A.card
  apply varju_more_than_half_of_five_translates A e
  intro g
  let bad : Finset (Fin 5) := Finset.univ.filter (fun j => ¬ e j g ∈ A)
  have he (j : Fin 5) : (e j g).val 1 0 = g.val 1 0 + (j.val : R)*g.val 0 0 := by
    change (!![1,0;(j.val : R),1] * g.val) 1 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change (j.val : R)*g.val 0 0 + 1*g.val 1 0 = _
    ring
  have hideal (j : bad) : ∃ M : Ideal R, M.IsMaximal ∧ (e j g).val 1 0 ∈ M := by
    apply exists_max_ideal_of_mem_nonunits
    intro hu
    exact (Finset.mem_filter.mp j.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
  choose M hM hmem using hideal
  let P (j : bad) : {M : Ideal R // M.IsMaximal} := ⟨M j, hM j⟩
  have hP : Function.Injective P := by
    intro j k hjk
    have hEq : M j = M k := congrArg Subtype.val hjk
    let J := M j
    let _ : J.IsMaximal := hM j
    let Q := R ⧸ J
    let q : R →+* Q := Ideal.Quotient.mk J
    let _ : CharP Q p := varju_maximal_residue_char φ J
    have hj0 : q ((e j g).val 1 0) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (hmem j)
    have hk0 : q ((e k g).val 1 0) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (by
        change (e k g).val 1 0 ∈ M j
        rw [hEq]
        exact hmem k)
    rw [he, map_add, map_mul, map_natCast] at hj0 hk0
    have hsub : ((j.val.val : Q) - (k.val.val : Q)) * q (g.val 0 0) = 0 := by
      linear_combination hj0 - hk0
    have ha0 : q (g.val 0 0) ≠ 0 := by
      intro ha
      rw [ha, mul_zero, add_zero] at hj0
      obtain ⟨u, v, huv⟩ := g.isCoprime_col 0
      have hh := congrArg q huv
      simp only [map_add, map_mul, map_one, ha, hj0, mul_zero, add_zero] at hh
      exact zero_ne_one hh
    have hcast : ((j.val.val : ℕ) : Q) = (k.val.val : ℕ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right ha0)
    let ψ : ZMod p →+* Q := ZMod.castHom (dvd_refl p) Q
    have hzp : (j.val.val : ZMod p) = (k.val.val : ZMod p) := by
      apply ψ.injective
      rw [map_natCast, map_natCast]
      exact hcast
    have hval : j.val.val = k.val.val := by
      simpa only [ZMod.val_natCast_of_lt (j.val.isLt.trans_le hp₅),
        ZMod.val_natCast_of_lt (k.val.isLt.trans_le hp₅)] using congrArg ZMod.val hzp
    exact Subtype.ext (Fin.ext hval)
  have hb : bad.card ≤ 2 := by
    simpa only [Fintype.card_coe] using (Fintype.card_le_of_injective P hP).trans hmax
  let good := Finset.univ.filter (fun j : Fin 5 => e j g ∈ A)
  have hcard : good.card + bad.card = 5 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j : Fin 5 => e j g ∈ A)
  grind only

end Kontorovich.ApollonianLocalGlobal
