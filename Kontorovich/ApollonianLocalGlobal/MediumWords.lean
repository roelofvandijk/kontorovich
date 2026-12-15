module

public import Kontorovich.ApollonianLocalGlobal.MediumDivisors
public import Kontorovich.ApollonianLocalGlobal.WordShell

/-! BK §8. The first and second forms are both indexed by the retained
factor pairs. Equal bends are counted by the residue class of the first bend
at the maximum modulus covered by the counting estimate. A large common
divisor is charged to its zero residue class. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open Finset
open scoped Classical

variable {ι κ : Type*}

/-- The shift attached to one factor pair. On the retained indices it is
positive, so conversion to naturals preserves its value. -/
def WordShell.cutBend (P : WordShell ι κ) (s : Seed) (j : Fin 4) (iz : ι × κ) : ℕ :=
  (orbit s.bend (P.right iz.2 ++ P.left iz.1) j).toNat

theorem WordShell.cutBend_pos_cast (P : WordShell ι κ) (s : Seed) (j : Fin 4)
    (T : ℝ) (hT : 0 ≤ T) {iz : ι × κ} (hi : iz ∈ P.indices s j T) :
    0 < P.cutBend s j iz ∧
      (P.cutBend s j iz : ℤ) = orbit s.bend (P.right iz.2 ++ P.left iz.1) j := by
  have hp := (div_nonneg hT (by norm_num : (0 : ℝ) ≤ 100)).trans_lt (mem_filter.mp hi).2
  have hz : 0 < orbit s.bend (P.right iz.2 ++ P.left iz.1) j := by exact_mod_cast hp
  have he : (P.cutBend s j iz : ℤ) = _ := Int.toNat_of_nonneg hz.le
  refine ⟨?_, he⟩
  exact_mod_cast (show (0 : ℤ) < P.cutBend s j iz by rwa [he])

/-- Count a natural bend divisor via a zero residue of the signed output. -/
private theorem WordShell.card_cutBend_dvd_le (P : WordShell ι κ) (s : Seed) (j : Fin 4)
    (T : ℝ) (hT : 0 ≤ T) (q : ℕ) :
    (((P.indices s j T).filter fun iz => q ∣ P.cutBend s j iz).card : ℝ) ≤
      (((P.indices s j T).filter fun iz =>
        (q:ℤ) ∣ orbit s.bend (P.right iz.2 ++ P.left iz.1) j - 0).card : ℝ) := by
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro iz hi
  obtain ⟨hi, hd⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi, ?_⟩
  rw [sub_zero, ← (P.cutBend_pos_cast s j T hT hi).2]
  exact_mod_cast hd

/-- An equal bend is in its residue class for every counting modulus. -/
private theorem WordShell.card_cutBend_eq_le (P : WordShell ι κ) (s : Seed) (j : Fin 4)
    (T : ℝ) (hT : 0 ≤ T) (q a : ℕ) :
    (((P.indices s j T).filter fun iz => P.cutBend s j iz = a).card : ℝ) ≤
      (((P.indices s j T).filter fun iz =>
        (q:ℤ) ∣ orbit s.bend (P.right iz.2 ++ P.left iz.1) j - (a:ℤ)).card : ℝ) := by
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro iz hi
  obtain ⟨hi, ha⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi, ?_⟩
  rw [← (P.cutBend_pos_cast s j T hT hi).2, ha, sub_self]
  exact dvd_zero _

/-- Sum the exceptional and small-gcd partner estimates over the first
factor pair as well. The bound assumes only uniform residue counts through
Q and a divisor-count envelope through Q cubed. -/
theorem WordShell.medium_sum_of_modular_bound (P : WordShell ι κ) (s : Seed)
    (j : Fin 4) (T : ℝ) (hT : 0 ≤ T) (M H Q : ℕ) (hQ : 0 < Q)
    (η C D : ℝ) (hη : 0 ≤ η) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hheight : ∀ iz ∈ P.indices s j T, P.cutBend s j iz ≤ Q)
    (hτ : ∀ v : ℕ, 0 < v → v ≤ Q^3 → (v.divisors.card : ℝ) ≤ D)
    (hmod : ∀ q : ℕ, 0 < q → q ≤ Q → ∀ a : ℤ,
      (((P.indices s j T).filter fun iz =>
        (q:ℤ) ∣ orbit s.bend (P.right iz.2 ++ P.left iz.1) j - a).card:ℝ) ≤
        C / (q:ℝ)^η) :
    let I := P.indices s j T
    let E₀ := C / (Q:ℝ)^η
    let E := C / ((H+1 : ℕ):ℝ)^η
    (∑ iz ∈ I, ∑ iz' ∈ I, ∑ q ∈ Icc 1 M,
      mediumWeight (P.cutBend s j iz) (P.cutBend s j iz') q) ≤
      (I.card : ℝ) * ((E₀ + D*E) * ((M:ℝ)^(1/4:ℝ)*M*(2*D)) +
        I.card * ((H:ℝ)^2 * (M*(2*D)))) := by
  let I := P.indices s j T
  let b := P.cutBend s j
  let E₀ := C / (Q:ℝ)^η
  let E := C / ((H+1 : ℕ):ℝ)^η
  have hE : 0 ≤ E := by unfold E; positivity
  have hpos (iz : ι × κ) (hi : iz ∈ I) : 0 < b iz :=
    (P.cutBend_pos_cast s j T hT hi).1
  have hQ1 : 1 ≤ Q := by omega
  have hQQ : Q ≤ Q^3 := by
    calc
      _ = Q * 1 := (mul_one Q).symm
      _ ≤ Q * Q^2 := Nat.mul_le_mul_left _ (one_le_pow₀ hQ1)
      _ = _ := by ring
  have htau₂ (iz : ι × κ) (hi : iz ∈ I) : (((b iz)^2).divisors.card:ℝ) ≤ D := by
    refine hτ _ (pow_pos (hpos iz hi) 2) ?_
    calc
      _ ≤ Q^2 := Nat.pow_le_pow_left (hheight iz hi) 2
      _ = 1 * Q^2 := (one_mul _).symm
      _ ≤ Q * Q^2 := Nat.mul_le_mul_right _ hQ1
      _ = _ := by ring
  change _ ≤ (I.card : ℝ) * ((E₀ + D*E) * ((M:ℝ)^(1/4:ℝ)*M*(2*D)) +
        I.card * ((H:ℝ)^2 * (M*(2*D))))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun iz hi => ?_
  have hd : (((I.filter fun iz' => b iz' = b iz).card) : ℝ) ≤ E₀ :=
    (P.card_cutBend_eq_le s j T hT Q (b iz)).trans (hmod Q hQ le_rfl _)
  have he (d : ℕ) (hd : d ∈ (b iz).divisors) (hdH : H < d) :
      (((I.filter fun iz' => d ∣ b iz').card) : ℝ) ≤ E := by
    have hdp := Nat.pos_of_mem_divisors hd
    have hdh : H+1 ≤ d := by omega
    have hdQ := (Nat.le_of_dvd (hpos iz hi) (Nat.dvd_of_mem_divisors hd)).trans (hheight iz hi)
    refine ((P.card_cutBend_dvd_le s j T hT d).trans (hmod d hdp hdQ 0)).trans ?_
    exact div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdh) hη)
  have hprod (iz' : ι × κ) (hi' : iz' ∈ I) (hne : b iz' ≠ b iz) :
      (((b iz * b iz' * ((b iz : ℤ)-b iz').natAbs).divisors.card) : ℝ) ≤ 2*D := by
    have hs : 0 < ((b iz : ℤ)-b iz').natAbs := Int.natAbs_pos.mpr
      (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hne))
    have hle : ((b iz : ℤ)-b iz').natAbs ≤ Q := by
      rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_le]
      have h₁ : (b iz : ℤ) ≤ Q := by exact_mod_cast hheight iz hi
      have h₂ : (b iz' : ℤ) ≤ Q := by exact_mod_cast hheight iz' hi'
      omega
    have h :=
      hτ _ (Nat.mul_pos (Nat.mul_pos (hpos iz hi) (hpos iz' hi')) hs)
        (by
          rw [show Q^3 = Q*Q*Q by ring]
          exact Nat.mul_le_mul (Nat.mul_le_mul (hheight iz hi) (hheight iz' hi')) hle)
    linarith only [h, hD]
  refine (medium_partner_sum I b (b iz) M H (hpos iz hi) hpos E₀ E (2*D)
    hE (by positivity) hd he (fun iz' hi' => by linarith [htau₂ iz hi, htau₂ iz' hi']) hprod).trans ?_
  have ht := hτ _ (hpos iz hi) ((hheight iz hi).trans hQQ)
  exact add_le_add
    (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht hE)) (by positivity)) le_rfl

/-- The two coset-counting inputs of WordShell.modular_count suffice for
the medium-denominator arithmetic sum on the word indices. -/
private theorem WordShell.medium_sum (P : WordShell ι κ) (s : Seed)
    (j : Fin 4) (T : ℝ) (hT : 0 ≤ T) (M H Q H₀ : ℕ) (hQ : 0 < Q)
    (η A B E₁ E₂ D : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1/12)
    (hA : (P.I.card:ℝ) ≤ A) (hB : (P.J.card:ℝ) ≤ B)
    (he₁ : 0 ≤ E₁) (he₂ : 0 ≤ E₂) (hD : 0 ≤ D)
    (hheight : ∀ i ∈ P.I, ∀ k, |outputRow j (P.left i) k| ≤ (H₀:ℤ))
    (hheight' : ∀ iz ∈ P.indices s j T, P.cutBend s j iz ≤ Q)
    (hτ : ∀ v : ℕ, 0 < v → v ≤ Q^3 → (v.divisors.card : ℝ) ≤ D)
    (hsmall : ∀ (q : ℕ) [NeZero q], q ≤ Q → q ≤ 24 * (2 * H₀)^4 →
      (q:ℝ)^4 * E₂ ≤ B ∧
      ∀ x ∈ evenRingOrbit (reduceQuad q s.bend),
        ((P.J.filter (fun z => reduceQuad q (orbit s.bend (P.right z)) = x)).card:ℝ)
          ≤ B / (evenRingOrbit (reduceQuad q s.bend)).card + E₂)
    (hlarge : ∀ q : ℕ, 0 < q → q ≤ Q → ∃ X : ℝ,
      3 ≤ X ∧ (q:ℝ)^η ≤ X ∧ (3*X)^3 * E₁ ≤ A ∧
      ∀ p : ℕ, p.Prime → X ≤ (p:ℝ) → (p:ℝ) ≤ 3*X → ∀ x,
        ((P.I.filter (fun i => reduceQuad p (outputRow j (P.left i)) = x)).card:ℝ)
          ≤ A / (p:ℝ)^3 + E₁) :
    let I := P.indices s j T
    let C := 64*A*B
    let E₀ := C / (Q:ℝ)^η
    let E := C / ((H+1 : ℕ):ℝ)^η
    (∑ iz ∈ I, ∑ iz' ∈ I, ∑ q ∈ Icc 1 M,
      mediumWeight (P.cutBend s j iz) (P.cutBend s j iz') q) ≤
      (I.card : ℝ) * ((E₀ + D*E) * ((M:ℝ)^(1/4:ℝ)*M*(2*D)) +
        I.card * ((H:ℝ)^2 * (M*(2*D)))) := by
  have hAn := (Nat.cast_nonneg P.I.card (α := ℝ)).trans hA
  have hBn := (Nat.cast_nonneg P.J.card (α := ℝ)).trans hB
  refine P.medium_sum_of_modular_bound s j T hT M H Q hQ η (64*A*B) D
    hη (by positivity) hD hheight' hτ ?_
  intro q hq hqQ a
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨X,hX,hXq,hbal,hm⟩ := hlarge q hq hqQ
  exact P.modular_count s j T q a H₀ hheight η A B E₁ E₂ X hη' hA hB
    he₁ he₂ (hsmall q hqQ) hX hXq hbal hm

/-- Restore the denominator in BK (8.5) on one dyadic modulus block.
The numerator estimate can use every modulus through twice the block scale. -/
theorem medium_dyadic_sum_le {α : Type*} (I : Finset α) (b : α → ℕ)
    (M : ℕ) (hM : 0 < M) (B : ℝ)
    (hs : (∑ i ∈ I, ∑ i' ∈ I, ∑ q ∈ Icc 1 (2*M), mediumWeight (b i) (b i') q) ≤ B) :
    (∑ i ∈ I, ∑ i' ∈ I, ∑ q ∈ Ico M (2*M),
      mediumWeight (b i) (b i') q / (q:ℝ)^(5/4:ℝ)) ≤ B / (M:ℝ)^(5/4:ℝ) := by
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  have hd : 0 < (M:ℝ)^(5/4:ℝ) := Real.rpow_pos_of_pos hp _
  refine le_trans ?_ (div_le_div_of_nonneg_right hs hd.le)
  simp only [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => ?_
  calc
    _ ≤ ∑ q ∈ Ico M (2*M), mediumWeight (b i) (b i') q / (M:ℝ)^(5/4:ℝ) := by
      refine Finset.sum_le_sum fun q hq => div_le_div_of_nonneg_left
        (medium_weight_nonneg _ _ _) hd ?_
      apply Real.rpow_le_rpow hp.le (by exact_mod_cast (Finset.mem_Ico.mp hq).1) (by norm_num)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun q hq => let h := Finset.mem_Ico.mp hq; Finset.mem_Icc.mpr ⟨hM.trans_le h.1, h.2.le⟩)
      (fun q _ _ => div_nonneg (medium_weight_nonneg _ _ _) hd.le)

end Kontorovich.ApollonianLocalGlobal
