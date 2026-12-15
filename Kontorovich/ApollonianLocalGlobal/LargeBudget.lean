module
public import Kontorovich.ApollonianLocalGlobal.LargeCollision
public import Kontorovich.ApollonianLocalGlobal.MediumWords

/-! BK (9.5) and (9.9). Charge a common majorant for the two
noncollision cases, with a separate price for each exact coincidence. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Classical
variable {ι κ : Type*}

private theorem large_pair_budget (I : Finset ι) (J : Finset κ)
    (a : ι → ℕ) (d : ι → κ → ℤ) (F : ι → ι → κ → κ → ℝ)
    (B E R : ℝ) (hb : 0 ≤ B) (he : 0 ≤ E)
    (h : ∀ i ∈ I, ∀ j ∈ I, ∀ n ∈ J, ∀ m ∈ J,
      (a j ≠ a i → F i j n m ≤ B) ∧
      (a j = a i → d j m ≠ d i n → F i j n m ≤ B) ∧
      (a j = a i → d j m = d i n → F i j n m ≤ E))
    (hr : ∀ i ∈ I, (∑ n ∈ J,
      ((((I.filter fun j => a j = a i).product J).filter fun y =>
        d y.1 y.2 = d i n).card:ℝ)) ≤ R) :
    (∑ i ∈ I, ∑ j ∈ I, ∑ n ∈ J, ∑ m ∈ J, F i j n m) ≤
      I.card * ((I.card:ℝ)*J.card^2*B + R*E) := by
  have hi (i : ι) (hi : i ∈ I) :
      (∑ j ∈ I, ∑ n ∈ J, ∑ m ∈ J, F i j n m) ≤
      (I.card:ℝ)*J.card^2*B + R*E := by
    let V := (I.filter fun j => a j = a i).product J
    let S (n : κ) := V.filter fun y => d y.1 y.2 = d i n
    have hn (n : κ) (hn : n ∈ J) : (∑ j ∈ I, ∑ m ∈ J, F i j n m) ≤
        (I.product J).card*B + (S n).card*E := by
      have sub : S n ⊆ I.product J := by
        intro y hy
        obtain ⟨hv,he'⟩ := mem_product.mp (mem_filter.mp hy).1
        exact mem_product.mpr ⟨(mem_filter.mp hv).1,he'⟩
      rw [← sum_product' I J (fun i' m => F i i' n m)]
      refine le_trans (b := ∑ y ∈ I.product J, (B + if y ∈ S n then E else 0)) ?_ ?_
      · apply sum_le_sum
        intro y hy
        obtain ⟨hj,hm⟩ := mem_product.mp hy
        obtain ⟨h₁,h₂,h₃⟩ := h i hi _ hj n hn _ hm
        split
        · rename_i hs
          obtain ⟨hp,hd⟩ := mem_filter.mp hs
          exact (h₃ (mem_filter.mp (mem_product.mp hp).1).2 hd).trans (le_add_of_nonneg_left hb)
        · rename_i hs
          rw [add_zero]
          by_cases ha : a y.1 = a i
          · exact h₂ ha (fun hd => hs (mem_filter.mpr
              ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hj,ha⟩,hm⟩,hd⟩))
          exact h₁ ha
      · rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
          sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    rw [sum_comm]
    refine (sum_le_sum hn).trans ?_
    rw [sum_add_distrib,← sum_mul (a := E),sum_const,nsmul_eq_mul,product_eq_sprod,card_product,Nat.cast_mul]
    exact add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (hr i hi) he)
  exact (sum_le_sum hi).trans_eq (by rw [sum_const,nsmul_eq_mul])

/-- BK Propositions 9.2–9.4. Sum G over ordered pairs of retained words
and pairs of frequencies in [−M,M]². Different bends, or equal bends
with different dual values, cost at most B per term. The larger bound E
is needed only when both invariants agree. The second summand counts
these collisions using the fibre multiplicity L and Proposition 5.14. -/
theorem WordShell.large_budget (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (P : WordShell ι κ) (s : Seed)
      (σ : Equiv.Perm (Fin 4)) (T : ℝ) (u H M L : ℕ),
      (∀ v : Quad, (P.J.filter fun k => orbit s.bend (P.right k) = v).card ≤ L) →
      let I := P.indices s (σ 0) T
      let F := fun z => form (P.quadAt s σ z)
      let J := Icc (fun _ : Fin 2 => -(M:ℤ)) (fun _ => (M:ℤ))
      let d z (n : Fin 2 → ℤ) := largeDualValue u (F z).a ((F z).b/2) (F z).c (n 0) (n 1)
      let r := ((2*M+1:ℕ):ℝ)
      let b := P.cutBend s (σ 0)
      0 ≤ T →
      (∀ z ∈ I, b z ≤ H ∧ (H:ℤ)^2 ≤ (b z:ℤ)^2*(K:ℤ)^2 ∧
        0 ≤ (F z).a ∧ (F z).a ≤ H ∧ 0 < (F z).c ∧ (F z).c ≤ H) →
      ∀ (G : (ι × κ) → (ι × κ) → (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ)
        (B E : ℝ), 0 ≤ B → 0 ≤ E →
      (∀ i ∈ I, ∀ j ∈ I, ∀ n ∈ J, ∀ m ∈ J,
        (b j ≠ b i → G i j n m ≤ B) ∧
        (b j = b i → d j m ≠ d i n → G i j n m ≤ B) ∧
        (b j = b i → d j m = d i n → G i j n m ≤ E)) →
      (∑ i ∈ I, ∑ j ∈ I, ∑ n ∈ J, ∑ m ∈ J, G i j n m) ≤
        I.card * ((I.card:ℝ)*J.card^2*B +
          ((P.I.card:ℝ)*L) * (D * ((H : ℝ)*r)^ε * (r^2 + H*r))*E) := by
  obtain ⟨D,hD,h⟩ := WordShell.large_collision_count (ι := ι) (κ := κ) K ε hε
  refine ⟨D,hD,?_⟩
  intro P s σ T u H M L hl I F J d r b ht hf G B E hb he hg
  apply large_pair_budget I J b d G B E _ hb he hg
  intro i hi
  have ha (j) (hj : j ∈ I) : (b j:ℤ) = P.quadAt s σ j 0 :=
    (P.cutBend_pos_cast s (σ 0) T ht hj).2
  have eq : I.filter (fun j => b j = b i) = P.bendIndices s σ T (b i) := by
    unfold WordShell.bendIndices
    apply filter_congr
    intro j hj
    rw [← ha j hj]
    exact Nat.cast_inj.symm
  rw [eq]
  obtain ⟨hah,hk,_⟩ := hf i hi
  exact h P s σ T u (b i) H M L (P.cutBend_pos_cast s (σ 0) T ht hi).1.ne' hah hk hl
    (fun z hz => (hf z (mem_filter.mp hz).1).2.2) i (mem_filter.mpr ⟨hi,(ha i hi).symm⟩)

end Kontorovich.ApollonianLocalGlobal
