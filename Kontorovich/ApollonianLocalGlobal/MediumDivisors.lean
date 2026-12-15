module
public import Kontorovich.ApollonianLocalGlobal.FrameCorrelation
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.GCDMonoid.Nat

/-! BK Propositions 8.2–8.4. Keep both bends fixed while grouping moduli.
For unequal bends the three gcds divide a single gcd after charging the
square of the common bend divisor. This keeps the shift's divisor count
finite. Equal bends require a separate estimate. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Classical

private theorem medium_gcd_sum (a M : ℕ) (ha : 0 < a) :
    (∑ q ∈ Icc 1 M, (Nat.gcd q a : ℝ)) ≤ M * (a.divisors.card:ℝ) := by
  let f (q d : ℕ) : ℝ := if d ∣ q then d else 0
  have hp (q : ℕ) : (Nat.gcd q a : ℝ) ≤ ∑ d ∈ a.divisors, f q d := by
    have hd := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q a,ha.ne'⟩
    refine le_trans (b := f q (Nat.gcd q a)) ?_ (single_le_sum (f := f q)
      (fun i _ => by unfold f; split <;> positivity) hd)
    simp [f,Nat.gcd_dvd_left]
  refine (sum_le_sum (fun q _ => hp q)).trans ?_
  rw [sum_comm,mul_comm (M:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d hd => ?_
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  let S := (Icc 1 M).filter (d ∣ ·)
  have he : S.card ≤ M/d := by
    have h := Finset.card_le_card_of_injOn (s := S) (t := Icc 1 (M/d))
      (fun z : ℕ => z/d) (by
        intro z hz
        have ⟨hi, hdz⟩ := mem_filter.mp hz
        obtain ⟨hz₁,hzM⟩ := mem_Icc.mp hi
        exact mem_Icc.mpr ⟨(Nat.one_le_div_iff hdpos).mpr (Nat.le_of_dvd hz₁ hdz),
          Nat.div_le_div_right hzM⟩) (by
        intro x hx y hy he
        have h := congrArg (fun z : ℕ => z*d) he
        rw [Nat.div_mul_cancel (mem_filter.mp hx).2,Nat.div_mul_cancel (mem_filter.mp hy).2] at h
        exact h)
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using h
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact_mod_cast (Nat.mul_le_mul_right d he).trans (Nat.div_mul_le_self M d)

private theorem medium_three_gcd (a b d q : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hq : 0 < q) (had : Nat.gcd a d ∣ b) (hbd : Nat.gcd b d ∣ a) :
    Nat.gcd q a * Nat.gcd q b * Nat.gcd q d ∣
      Nat.gcd a b ^ 2 * Nat.gcd q (a*b*d) := by
  have hqa := Nat.gcd_pos_of_pos_left a hq
  have hqb := Nat.gcd_pos_of_pos_left b hq
  have hqd := Nat.gcd_pos_of_pos_left d hq
  have hab := Nat.gcd_pos_of_pos_left b ha
  have hg := Nat.gcd_pos_of_pos_left (a*b*d) hq
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  have hu := (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left d ha).ne' hb.ne').mpr had p
  have hv := (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left d hb).ne' ha.ne').mpr hbd p
  rw [Nat.factorization_gcd ha.ne' hd.ne'] at hu
  rw [Nat.factorization_gcd hb.ne' hd.ne'] at hv
  rw [Nat.factorization_mul (by positivity) hqd.ne',Nat.factorization_mul hqa.ne' hqb.ne',
    Nat.factorization_mul (by positivity) hg.ne',Nat.factorization_pow,
    Nat.factorization_gcd ha.ne' hb.ne',Nat.factorization_gcd hq.ne' ha.ne',
    Nat.factorization_gcd hq.ne' hb.ne',Nat.factorization_gcd hq.ne' hd.ne',
    Nat.factorization_gcd hq.ne' (by positivity),Nat.factorization_mul (by positivity) hd.ne',
    Nat.factorization_mul ha.ne' hb.ne']
  simp only [Finsupp.add_apply,Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul,Nat.min_eq_min] at *
  omega

private theorem medium_square_gcd (a q : ℕ) (hq : 0 < q) :
    Real.sqrt (Nat.gcd q (a^2):ℝ) ≤ (Nat.gcd q a:ℝ) := by
  have h : Nat.gcd q (a^2) ∣ Nat.gcd q a ^ 2 := gcd_pow_right_dvd_pow_gcd
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by exact_mod_cast Nat.le_of_dvd (pow_pos (Nat.gcd_pos_of_pos_left a hq) 2) h⟩

/-- The arithmetic weight in (8.4) without the denominator q^(5/4). -/
def mediumWeight (a b q : ℕ) : ℝ :=
  Real.sqrt (Nat.gcd q (a^2):ℝ) * Real.sqrt (Nat.gcd q (b^2):ℝ) *
    (Nat.gcd q ((a:ℤ)-b).natAbs:ℝ)^(1/4:ℝ)

theorem medium_weight_nonneg (a b q : ℕ) : 0 ≤ mediumWeight a b q := by unfold mediumWeight; positivity

private theorem medium_fixed_pair (a b M : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∑ q ∈ Icc 1 M, mediumWeight a b q) ≤
      (M:ℝ)^(1/4:ℝ) * M * (((a^2).divisors.card:ℝ) + (b^2).divisors.card) := by
  have hh (q : ℕ) (hq : q ∈ Icc 1 M) :
      mediumWeight a b q ≤ (M:ℝ)^(1/4:ℝ) *
        ((Nat.gcd q (a^2):ℝ) + Nat.gcd q (b^2)) := by
    have hg : (Nat.gcd q ((a:ℤ)-b).natAbs:ℝ) ≤ M := by
      exact_mod_cast (Nat.le_of_dvd (mem_Icc.mp hq).1 (Nat.gcd_dvd_left q
        ((a:ℤ)-b).natAbs)).trans (mem_Icc.mp hq).2
    unfold mediumWeight
    rw [mul_comm _ ((Nat.gcd q ((a:ℤ)-b).natAbs:ℝ)^(1/4:ℝ))]
    refine mul_le_mul (Real.rpow_le_rpow (by positivity) hg (by norm_num)) ?_
      (by positivity) (by positivity)
    rw [← Real.sqrt_mul (by positivity),Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.gcd q (a^2)))
      (Nat.cast_nonneg (α := ℝ) (Nat.gcd q (b^2)))]
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum,sum_add_distrib,mul_assoc,mul_add (M:ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add (medium_gcd_sum _ M (pow_pos ha 2))
    (medium_gcd_sum _ M (pow_pos hb 2))) (by positivity)

/-- Proposition 8.4. Summing the shift divisors before varying the second
bend gives a divisor loss and the square of the common divisor. -/
theorem medium_small_common (a b M H : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) (hH : Nat.gcd a b ≤ H) :
    let d := ((a:ℤ)-b).natAbs
    (∑ q ∈ Icc 1 M, mediumWeight a b q) ≤
      (H:ℝ)^2 * (M * ((a*b*d).divisors.card:ℝ)) := by
  intro d
  have hd : 0 < d := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  have had : Nat.gcd a d ∣ b := by
    have he : ((Nat.gcd a d:ℕ):ℤ) ∣ (a:ℤ)-b :=
      Int.natAbs_dvd_natAbs.mp (by simpa using Nat.gcd_dvd_right a d)
    have ha' : ((Nat.gcd a d:ℕ):ℤ) ∣ (a:ℤ) := by exact_mod_cast Nat.gcd_dvd_left a d
    exact_mod_cast (show ((Nat.gcd a d:ℕ):ℤ) ∣ (b:ℤ) by simpa using dvd_sub ha' he)
  have hbd : Nat.gcd b d ∣ a := by
    have he : ((Nat.gcd b d:ℕ):ℤ) ∣ (a:ℤ)-b :=
      Int.natAbs_dvd_natAbs.mp (by simpa using Nat.gcd_dvd_right b d)
    have hb' : ((Nat.gcd b d:ℕ):ℤ) ∣ (b:ℤ) := by exact_mod_cast Nat.gcd_dvd_left b d
    exact_mod_cast (show ((Nat.gcd b d:ℕ):ℤ) ∣ (a:ℤ) by simpa using dvd_add he hb')
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (medium_gcd_sum (a*b*d) M (by positivity)) (by positivity : 0 ≤ (H:ℝ)^2))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hq' := (mem_Icc.mp hq).1
  have hgd : (1:ℝ) ≤ Nat.gcd q d := by exact_mod_cast Nat.gcd_pos_of_pos_left d hq'
  have hu : (Nat.gcd q d:ℝ)^(1/4:ℝ) ≤ (Nat.gcd q d:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hgd (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have he := Nat.le_of_dvd (Nat.mul_pos (pow_pos (Nat.gcd_pos_of_pos_left b ha) 2)
    (Nat.gcd_pos_of_pos_left (a*b*d) hq')) (medium_three_gcd a b d q ha hb hd hq' had hbd)
  unfold mediumWeight
  refine (mul_le_mul (mul_le_mul (medium_square_gcd a q hq') (medium_square_gcd b q hq')
    (by positivity) (by positivity)) hu (by positivity) (by positivity)).trans ?_
  exact_mod_cast he.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hH 2))

private theorem medium_exceptional_partners {ι : Type*} (I : Finset ι) (b : ι → ℕ)
    (a H : ℕ) (ha : 0 < a) (E₀ E : ℝ) (he : 0 ≤ E)
    (hdiag : ((I.filter fun i => b i = a).card:ℝ) ≤ E₀)
    (hdiv : ∀ d ∈ a.divisors, H < d → ((I.filter fun i => d ∣ b i).card:ℝ) ≤ E) :
    ((I.filter fun i => b i = a ∨ H < Nat.gcd a (b i)).card:ℝ) ≤
      E₀ + a.divisors.card * E := by
  let S := a.divisors.filter (H < ·)
  let F (d : ℕ) := I.filter fun i => d ∣ b i
  have hs : (I.filter fun i => b i = a ∨ H < Nat.gcd a (b i)) ⊆
      (I.filter fun i => b i = a) ∪ S.biUnion F := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    rcases h with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨Nat.gcd a (b i),
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,ha.ne'⟩,h⟩,
        mem_filter.mpr ⟨hi,Nat.gcd_dvd_right _ _⟩⟩)
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le (s := S) (t := F)) _))
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add,Nat.cast_sum]
  refine add_le_add hdiag ?_
  have h (d : ℕ) (hd : d ∈ S) : ((F d).card:ℝ) ≤ E :=
    hdiv d (mem_filter.mp hd).1 (mem_filter.mp hd).2
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) he

/-- Sum (8.4) over the second bend and over all q up to M. The diagonal
and large-gcd rows use the two counting bounds of Lemma 5.2. The remaining
rows have a nonzero shift, so all three modulus gcds can be summed first. -/
theorem medium_partner_sum {ι : Type*} (I : Finset ι) (b : ι → ℕ)
    (a M H : ℕ) (ha : 0 < a) (hb : ∀ i ∈ I, 0 < b i)
    (E₀ E L : ℝ) (he : 0 ≤ E) (hl : 0 ≤ L)
    (hdiag : ((I.filter fun i => b i = a).card:ℝ) ≤ E₀)
    (hdiv : ∀ d ∈ a.divisors, H < d → ((I.filter fun i => d ∣ b i).card:ℝ) ≤ E)
    (hτ : ∀ i ∈ I, (((a^2).divisors.card:ℝ) + ((b i)^2).divisors.card) ≤ L)
    (hτ' : ∀ i ∈ I, b i ≠ a → ((a*b i*((a:ℤ)-b i).natAbs).divisors.card:ℝ) ≤ L) :
    (∑ i ∈ I, ∑ q ∈ Icc 1 M, mediumWeight a (b i) q) ≤
      (E₀ + a.divisors.card * E) * ((M:ℝ)^(1/4:ℝ)*M*L) +
        I.card * ((H:ℝ)^2 * (M*L)) := by
  let P (i : ι) := b i = a ∨ H < Nat.gcd a (b i)
  let A := (M:ℝ)^(1/4:ℝ)*M*L
  let B := (H:ℝ)^2*(M*L)
  have he' : 0 ≤ A := by unfold A; positivity
  have hb' : 0 ≤ B := by unfold B; positivity
  have h (i : ι) (hi : i ∈ I) :
      ∑ q ∈ Icc 1 M, mediumWeight a (b i) q ≤ (if P i then A else 0) + B := by
    split
    · exact (medium_fixed_pair a (b i) M ha (hb i hi)).trans
        ((mul_le_mul_of_nonneg_left (hτ i hi) (by positivity)).trans (le_add_of_nonneg_right hb'))
    · rename_i hn
      obtain ⟨hne,hH⟩ := not_or.mp hn
      rw [zero_add]
      exact (medium_small_common a (b i) M H ha (hb i hi) (Ne.symm hne) (le_of_not_gt hH)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hτ' i hi hne)
          (by positivity)) (by positivity))
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (medium_exceptional_partners I b a H ha E₀ E he hdiag hdiv) he') le_rfl

end Kontorovich.ApollonianLocalGlobal
