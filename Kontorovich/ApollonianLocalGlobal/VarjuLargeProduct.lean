module

public import Kontorovich.ApollonianLocalGlobal.VarjuLargeHalf
public import Kontorovich.ApollonianLocalGlobal.VarjuLargeWords
public import Kontorovich.ApollonianLocalGlobal.VarjuProduct
import Mathlib.Basic.Finite.Set

/-! Varjú's large-prime bounded product from the unit-pivot half-count. -/
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Classical

/-- The unit-pivot set is covered by 36 pairs. Its two-fold product covers
the group, and hence at most 72 pairs suffice. -/
theorem varju_large_prime_word {R : Type*} [CommRing R] [Fintype R]
    {p m : ℕ} [Fact p.Prime] (hp₅ : 5 ≤ p) (hm : 0 < m)
    (φ : ZMod (p^m) →+* R) (i : R) (hi : i^2 = -1)
    (hspan : ∀ x : R, ∃ a b : ZMod (p^m), x = φ a + φ b*i)
    (H₁ H₂ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R))
    (hreal : ∀ a, Matrix.SpecialLinearGroup.map φ a ∈ H₁)
    (hgamma : varjuThirdGenerator i hi ∈ H₂) (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    ∃ w : List (H₁ × H₂), w.length ≤ 72 ∧
      (w.map (fun x => (x.1 : Matrix.SpecialLinearGroup (Fin 2) R) * x.2)).prod = g := by
  let G := Matrix.SpecialLinearGroup (Fin 2) R
  let A : Finset G := Finset.univ.filter (fun x => IsUnit (x.val 1 0))
  let _ : Finite (Ideal R) := Finite.of_injective (fun J : Ideal R => (J : Set R))
    SetLike.coe_injective
  let _ : Fintype {M : Ideal R // M.IsMaximal} := Fintype.ofFinite _
  have hmax := varju_maximal_ideals_le_two φ i hspan
  have hhalf : Fintype.card G < A.card + A.card :=
    varju_unit_lower_left_more_than_half hp₅ φ hmax
  let E (z : H₁ × H₂) : G := (z.1 : G) * z.2
  have lower (x : R) : ∃ w : List (H₁ × H₂), w.length ≤ 10 ∧
      (w.map E).prod = varjuLowerUnipotent x := by
    obtain ⟨a, b, rfl⟩ := hspan x
    exact varju_lower_word hp₅ hm φ i hi H₁ H₂ hreal hgamma a b
  have upper (x : R) : ∃ w : List (H₁ × H₂), w.length ≤ 12 ∧
      (w.map E).prod = varjuUpperUnipotent x := by
    obtain ⟨a, b, rfl⟩ := hspan x
    exact varju_upper_word hp₅ hm φ i hi H₁ H₂ hreal hgamma a b
  have hcover (x : G) (hx : x ∈ A) :
      ∃ w : List (H₁ × H₂), w.length ≤ 36 ∧ (w.map E).prod = x := by
    obtain ⟨u, v, huv⟩ := varju_unit_lower_left_normal_form x ((Finset.mem_filter.mp hx).2)
    obtain ⟨w₁, hl₁, hw₁⟩ := upper u
    obtain ⟨w₂, hl₂, hw₂⟩ := lower (x.val 1 0)
    obtain ⟨w₃, hl₃, hw₃⟩ := upper v
    refine ⟨w₁ ++ w₂ ++ w₃, by simp only [List.length_append]; omega, ?_⟩
    simpa only [List.map_append, List.prod_append, hw₁, hw₂, hw₃] using huv
  obtain ⟨x, hx, y, hy, hxy⟩ := varju_mul_of_more_than_half A hhalf g
  obtain ⟨w₁, hl₁, hw₁⟩ := hcover x hx
  obtain ⟨w₂, hl₂, hw₂⟩ := hcover y hy
  refine ⟨w₁ ++ w₂, by simp only [List.length_append]; omega, ?_⟩
  change ((w₁ ++ w₂).map E).prod = g
  simpa only [List.map_append, List.prod_append, hw₁, hw₂] using hxy

/-- Pad a bounded list of pairs by identities and read it as the alternating
factorization expected by Lemma A.3. -/
theorem varju_pad_alternating_pairs {G : Type*} [Group G] {k : ℕ}
    (H₁ H₂ : Subgroup G) (w : List (H₁ × H₂)) (hw : w.length ≤ k) :
    ∃ a : Fin (2*k) → G, (∀ j, a j ∈ alternatingSubgroups k H₁ H₂ j) ∧
      (List.ofFn a).prod = (w.map (fun x => (x.1 : G) * x.2)).prod := by
  induction k generalizing w with
  | zero =>
    have hz : w.length = 0 := Nat.eq_zero_of_le_zero hw
    have he := List.length_eq_zero_iff.mp hz
    subst w
    exact ⟨fun _ => 1, fun j => Fin.elim0 j, rfl⟩
  | succ k ih =>
    cases w with
    | nil =>
      refine ⟨fun _ => 1, fun j => (alternatingSubgroups (k+1) H₁ H₂ j).one_mem, ?_⟩
      simp [List.ofFn_const, List.prod_replicate]
    | cons x w =>
      have hw' : w.length ≤ k := Nat.le_of_succ_le_succ hw
      obtain ⟨a, ha, hp⟩ := ih w hw'
      let b : Fin (2*k+2) → G := Fin.cons (x.1 : G) (Fin.cons (x.2 : G) a)
      refine ⟨b, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) j
        · simp [b, alternatingSubgroups]
        · simp [b, alternatingSubgroups]
        · have hs : l.succ.succ.val % 2 = l.val % 2 := by simp only [Fin.val_succ]; omega
          simpa only [b, alternatingSubgroups, Fin.cons_succ, hs] using ha l
      · dsimp [b]
        simp only [List.ofFn_cons, List.prod_cons, List.map_cons, hp, mul_assoc]

/-- The large-prime portion of Lemma A.4 in the factorization form of Lemma A.3.
The ring and two subgroup images are explicit premises. -/
theorem varju_large_prime_alternating_product {R : Type*} [CommRing R] [Fintype R]
    {p m : ℕ} [Fact p.Prime] (hp₅ : 5 ≤ p) (hm : 0 < m)
    (φ : ZMod (p^m) →+* R) (i : R) (hi : i^2 = -1)
    (hspan : ∀ x : R, ∃ a b : ZMod (p^m), x = φ a + φ b*i)
    (H₁ H₂ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R))
    (hreal : ∀ a, Matrix.SpecialLinearGroup.map φ a ∈ H₁)
    (hgamma : varjuThirdGenerator i hi ∈ H₂) (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    ∃ a : Fin (2 * 10^13) → Matrix.SpecialLinearGroup (Fin 2) R,
      (∀ j, a j ∈ alternatingSubgroups (10^13) H₁ H₂ j) ∧ (List.ofFn a).prod = g := by
  obtain ⟨w, hw, hprod⟩ := varju_large_prime_word hp₅ hm φ i hi hspan H₁ H₂ hreal hgamma g
  have hlen : w.length ≤ 10^13 := hw.trans (by decide)
  obtain ⟨a, ha, hp⟩ := varju_pad_alternating_pairs H₁ H₂ w hlen
  exact ⟨a, ha, hp.trans hprod⟩

end Kontorovich.ApollonianLocalGlobal
