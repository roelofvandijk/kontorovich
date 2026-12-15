module

public import Kontorovich.ApollonianLocalGlobal.Ensemble

/-! BK §§3 and 6. The discarded Möbius divisors control both differences.
The count charges each row to at most one target. The major-arc bound can
group by coordinate pair before taking absolute values. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Classical ArithmeticFunction.Moebius

/-- Divisors excluded by the strict truncation. For the zero pair the
divisor set is empty, as it is in `truncatedWeight`. -/
def mobiusTail (U x y : ℕ) : Finset ℕ :=
  (Nat.gcd (2 * x) y).divisors.filter (U ≤ ·)

private theorem exactWeight_sub_truncatedWeight_eq (W : Window) (r : Sample) :
    exactWeight r - truncatedWeight W r =
      r.weight * ∑ d ∈ mobiusTail W.U r.x r.y, (μ d : ℝ) := by
  have hc : IsCoprime (2 * (r.x : ℤ)) (r.y : ℤ) ↔ Nat.gcd (2 * r.x) r.y = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.isCoprime_iff_coprime (m := 2 * r.x) (n := r.y))
  have hfull : exactWeight r =
      r.weight * ∑ d ∈ (Nat.gcd (2 * r.x) r.y).divisors, (μ d : ℝ) := by
    rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply, exactWeight]
    split_ifs <;> simp_all
  rw [hfull, truncatedWeight, ← mul_sub]
  congr 1
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Nat.gcd (2 * r.x) r.y).divisors (· < W.U) (fun d => (μ d : ℝ))
  simp only [not_lt] at hsplit
  rw [← hsplit, add_sub_cancel_left, mobiusTail]

private theorem abs_sum_mobius_le_card (D : Finset ℕ) :
    |∑ d ∈ D, (μ d : ℝ)| ≤ (D.card : ℝ) := by
  calc
    _ ≤ ∑ d ∈ D, |(μ d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ D, (1 : ℝ) := by
      refine Finset.sum_le_sum fun d _ => ?_
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    _ = _ := by simp

private theorem abs_exactWeight_sub_truncatedWeight_le (W : Window) (r : Sample) :
    |exactWeight r - truncatedWeight W r| ≤
      r.weight * ((mobiusTail W.U r.x r.y).card : ℝ) := by
  rw [exactWeight_sub_truncatedWeight_eq, abs_mul, abs_of_nonneg r.nonneg]
  exact mul_le_mul_of_nonneg_left (abs_sum_mobius_le_card _) r.nonneg

private theorem sum_abs_list_sub_mul_le {ι α : Type*} (A : Finset ι) (rows : List α)
    (f g B : α → ℝ) (K : α → ι → ℝ) (hB : ∀ r, |f r - g r| ≤ B r) :
    (∑ n ∈ A, |(rows.map fun r => f r * K r n).sum -
      (rows.map fun r => g r * K r n).sum|) ≤
      (rows.map fun r => B r * ∑ n ∈ A, |K r n|).sum := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.map_cons, List.sum_cons]
    calc
      _ ≤ ∑ n ∈ A, (B r * |K r n| +
          |(rows.map fun t => f t * K t n).sum - (rows.map fun t => g t * K t n).sum|) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [add_sub_add_comm, ← sub_mul]
        refine (abs_add_le ..).trans ?_
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hB r) (abs_nonneg _)) le_rfl
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add le_rfl ih

private theorem sum_hit_le_one (A : Finset ℕ) (z : ℤ) :
    (∑ n ∈ A, |if z = (n : ℤ) then (1 : ℝ) else 0|) ≤ 1 := by
  calc
    _ ≤ ∑ n ∈ A, if z.toNat = n then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun n _ => ?_
      split_ifs with h h'
      · simp
      · exact (h' (by simpa using congrArg Int.toNat h)).elim
      · simp
      · simp
    _ ≤ 1 := by
      rw [Finset.sum_ite_eq]
      split_ifs <;> norm_num

/-- The `ℓ¹` count loss, over any finite set of targets. The right side
sums over the list of rows, including repetitions. -/
private theorem count_tail_le (s : Seed) (W : Window) (A : Finset ℕ) :
    (∑ n ∈ A, |count s W exactWeight n - count s W (truncatedWeight W) n|) ≤
      (W.rows.map fun r => r.weight * ((mobiusTail W.U r.x r.y).card : ℝ)).sum := by
  have h := sum_abs_list_sub_mul_le A W.rows exactWeight (truncatedWeight W)
    (fun r => r.weight * ((mobiusTail W.U r.x r.y).card : ℝ))
    (fun r n => if value s W r = (n : ℤ) then 1 else 0)
    (abs_exactWeight_sub_truncatedWeight_le W)
  simp only [mul_ite, mul_one, mul_zero] at h
  unfold count
  refine h.trans ?_
  induction W.rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.map_cons, List.sum_cons]
    refine add_le_add ?_ ih
    exact mul_le_of_le_one_right (mul_nonneg r.nonneg (Nat.cast_nonneg _)) (sum_hit_le_one A _)

/-- The rowwise major-arc analogue. The right side retains the
absolute kernel mass over the chosen targets, including the zero frequency. -/
private theorem major_tail_le (s : Seed) (W : Window) (A : Finset ℕ) :
    (∑ n ∈ A, |major s W exactWeight n - major s W (truncatedWeight W) n|) ≤
      (W.rows.map fun r => r.weight * ((mobiusTail W.U r.x r.y).card : ℝ) *
        ∑ n ∈ A, |majorKernel W (value s W r - n)|).sum := by
  exact sum_abs_list_sub_mul_le A W.rows exactWeight (truncatedWeight W)
    (fun r => r.weight * ((mobiusTail W.U r.x r.y).card : ℝ))
    (fun r n => majorKernel W (value s W r - n)) (abs_exactWeight_sub_truncatedWeight_le W)

private theorem sum_list_map_comm {ι α : Type*} (P : Finset ι) (rows : List α)
    (f : ι → α → ℝ) :
    (∑ p ∈ P, (rows.map (f p)).sum) = (rows.map fun r => ∑ p ∈ P, f p r).sum := by
  induction rows with
  | nil => simp
  | cons r rows ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private theorem mul_list_sum_map {α : Type*} (a : ℝ) (rows : List α) (f : α → ℝ) :
    a * (rows.map f).sum = (rows.map fun r => a * f r).sum := by
  induction rows with
  | nil => simp
  | cons r rows ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

/-- Sum of the major kernel across all rows at one coordinate pair, with
the original weights and both product words. -/
def majorAtPair (s : Seed) (W : Window) (p : ℕ × ℕ) (n : ℕ) : ℝ :=
  (W.rows.map fun r => if (r.x, r.y) = p then
    r.weight * majorKernel W (value s W r - n) else 0).sum

private theorem major_sub_eq_sum_pairs (s : Seed) (W : Window) (P : Finset (ℕ × ℕ))
    (hP : ∀ r ∈ W.rows, (r.x, r.y) ∈ P) (n : ℕ) :
    major s W exactWeight n - major s W (truncatedWeight W) n =
      ∑ p ∈ P, (∑ d ∈ mobiusTail W.U p.1 p.2, (μ d : ℝ)) * majorAtPair s W p n := by
  let K (r : Sample) := majorKernel W (value s W r - n)
  let c (p : ℕ × ℕ) := ∑ d ∈ mobiusTail W.U p.1 p.2, (μ d : ℝ)
  have hsub (rows : List Sample) :
      (rows.map fun r => exactWeight r * K r).sum -
        (rows.map fun r => truncatedWeight W r * K r).sum =
        (rows.map fun r => (exactWeight r - truncatedWeight W r) * K r).sum := by
    induction rows with
    | nil => simp
    | cons r rows ih =>
      simp only [List.map_cons, List.sum_cons, add_sub_add_comm, ih, sub_mul]
  change _ = ∑ p ∈ P, c p * _
  rw [show major s W exactWeight n - major s W (truncatedWeight W) n = _ from hsub W.rows]
  simp only [majorAtPair, mul_list_sum_map, sum_list_map_comm]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  rw [exactWeight_sub_truncatedWeight_eq]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, ite_eq_left (hP r hr)]
  change r.weight * c (r.x, r.y) * K r = c (r.x, r.y) * (r.weight * K r)
  rw [mul_comm r.weight, mul_assoc]

/-- The major-arc Möbius transfer with the word sum inside the absolute
value. Any finite set containing the coordinate support is allowed. -/
private theorem major_tail_le_by_pair (s : Seed) (W : Window) (A : Finset ℕ)
    (P : Finset (ℕ × ℕ)) (hP : ∀ r ∈ W.rows, (r.x, r.y) ∈ P) :
    (∑ n ∈ A, |major s W exactWeight n - major s W (truncatedWeight W) n|) ≤
      ∑ p ∈ P, ((mobiusTail W.U p.1 p.2).card : ℝ) * ∑ n ∈ A, |majorAtPair s W p n| := by
  simp_rw [major_sub_eq_sum_pairs s W P hP]
  calc
    _ ≤ ∑ n ∈ A, ∑ p ∈ P, ((mobiusTail W.U p.1 p.2).card : ℝ) * |majorAtPair s W p n| := by
      refine Finset.sum_le_sum fun n _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun p _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_sum_mobius_le_card _) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]

private theorem dvd_two_mul_iff_div_gcd_dvd (d x : ℕ) (hd : 0 < d) :
    d ∣ 2 * x ↔ d / Nat.gcd d 2 ∣ x := by
  let g := Nat.gcd d 2
  have hg : 0 < g := Nat.gcd_pos_of_pos_left 2 hd
  have hgd : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d 2)
  have hg2 : g * (2 / g) = 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right d 2)
  have hcop : Nat.Coprime (d / g) (2 / g) := Nat.coprime_div_gcd_div_gcd hg
  calc
    d ∣ 2 * x ↔ g * (d / g) ∣ g * ((2 / g) * x) := by rw [← Nat.mul_assoc, hgd, hg2]
    _ ↔ d / g ∣ (2 / g) * x := Nat.mul_dvd_mul_iff_left hg
    _ ↔ d / g ∣ x := ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

private theorem card_pos_multiples (X d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 X).filter (d ∣ ·)).card = X / d := by
  let e : ℕ ↪ ℕ := ⟨(d * ·), fun _ _ hab => Nat.eq_of_mul_eq_mul_left hd hab⟩
  have he : (Finset.Icc 1 X).filter (d ∣ ·) = (Finset.Icc 1 (X / d)).map e := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy, k, rfl⟩ := Finset.mem_filter.mp hy
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hy
      refine Finset.mem_map.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra! h
        have hk : k = 0 := by omega
        simp [hk] at hlo
      · exact (Nat.le_div_iff_mul_le hd).2 (by simpa only [Nat.mul_comm] using hhi)
    · intro hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hk
      change d * k ∈ (Finset.Icc 1 X).filter (d ∣ ·)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩
      · exact Nat.mul_pos hd hlo
      · exact Nat.mul_comm k d ▸ (Nat.le_div_iff_mul_le hd).1 hhi
  simp [he]

/-- Exact positive-box incidence count for one omitted divisor. The even
modulus correction is the divisor `gcd d 2` in the first factor. -/
private theorem card_box_dvd (X Y d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 X ×ˢ Finset.Icc 1 Y).filter
      (fun p => d ∣ 2 * p.1 ∧ d ∣ p.2)).card =
      (X / (d / Nat.gcd d 2)) * (Y / d) := by
  have hg : 0 < d / Nat.gcd d 2 :=
    Nat.div_pos_iff.mpr ⟨Nat.gcd_pos_of_pos_left 2 hd, Nat.gcd_le_left 2 hd⟩
  have he : (Finset.Icc 1 X ×ˢ Finset.Icc 1 Y).filter
      (fun p => d ∣ 2 * p.1 ∧ d ∣ p.2) =
      ((Finset.Icc 1 X).filter (d / Nat.gcd d 2 ∣ ·)) ×ˢ
        ((Finset.Icc 1 Y).filter (d ∣ ·)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, dvd_two_mul_iff_div_gcd_dvd d _ hd]
    tauto
  rw [he, Finset.card_product, card_pos_multiples X _ hg, card_pos_multiples Y d hd]

/-- Double counting the omitted divisors over a positive box. Positivity
of the second coordinate bounds every divisor by `Y`. -/
private theorem sum_mobiusTail_card_box (U X Y : ℕ) (hU : 0 < U) :
    (∑ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 Y, (mobiusTail U p.1 p.2).card) =
      ∑ d ∈ Finset.Icc U Y, (X / (d / Nat.gcd d 2)) * (Y / d) := by
  let P := Finset.Icc 1 X ×ˢ Finset.Icc 1 Y
  let D := Finset.Icc U Y
  have htail (p : ℕ × ℕ) (hp : p ∈ P) :
      mobiusTail U p.1 p.2 = D.filter (fun d => d ∣ 2 * p.1 ∧ d ∣ p.2) := by
    have hy := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
    have hg : Nat.gcd (2 * p.1) p.2 ≠ 0 := (Nat.gcd_pos_of_pos_right (2 * p.1) hy.1).ne'
    ext d
    simp only [mobiusTail, D, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨⟨hd, _⟩, hle⟩ => ⟨⟨hle, (Nat.le_of_dvd hy.1 hd.2).trans hy.2⟩, hd⟩,
      fun ⟨hle, hd⟩ => ⟨⟨hd, hg⟩, hle.1⟩⟩
  calc
    _ = ∑ p ∈ P, (D.filter (fun d => d ∣ 2 * p.1 ∧ d ∣ p.2)).card :=
      Finset.sum_congr rfl fun p hp => congrArg Finset.card (htail p hp)
    _ = ∑ d ∈ D, (P.filter (fun p => d ∣ 2 * p.1 ∧ d ∣ p.2)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d hd => card_box_dvd X Y d (hU.trans_le (Finset.mem_Icc.mp hd).1)

/-- An explicit `O(XY/U)` bound for the positive-box divisor budget. -/
theorem sum_mobiusTail_card_box_le (U X Y : ℕ) (hU : 0 < U) :
    (∑ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 Y,
      ((mobiusTail U p.1 p.2).card : ℝ)) ≤ 4 * (X : ℝ) * Y / U := by
  rw [← Nat.cast_sum, sum_mobiusTail_card_box U X Y hU]
  push_cast
  by_cases hUY : U ≤ Y
  · let f (d : ℕ) : ℝ := -(1 / (d : ℝ))
    have hstep (d : ℕ) (hd : 0 < d) :
        ((X / (d / Nat.gcd d 2) : ℕ) : ℝ) * ((Y / d : ℕ) : ℝ) ≤
          4 * (X : ℝ) * Y * (f (d + 1) - f d) := by
      let g := Nat.gcd d 2
      have hgd : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d 2)
      have hX : (X / (d / g)) * d ≤ g * X := by
        calc
          _ = (X / (d / g)) * (g * (d / g)) := congrArg (fun z => (X / (d / g)) * z) hgd.symm
          _ = g * ((X / (d / g)) * (d / g)) := by ac_rfl
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      have hx : ((X / (d / g) : ℕ) : ℝ) * (d : ℝ) ≤ (g : ℝ) * X := by exact_mod_cast hX
      have hy : ((Y / d : ℕ) : ℝ) * (d : ℝ) ≤ (Y : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self Y d
      have hgr : (g : ℝ) ≤ 2 := by
        exact_mod_cast Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_right d 2)
      have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
      change ((X / (d / g) : ℕ) : ℝ) * ((Y / d : ℕ) : ℝ) ≤ _
      calc
        _ ≤ 2 * (X : ℝ) * Y / (d : ℝ) ^ 2 := by
          apply (le_div_iff₀ (sq_pos_of_pos hd')).2
          calc
            _ = (((X / (d / g) : ℕ) : ℝ) * (d : ℝ)) *
                (((Y / d : ℕ) : ℝ) * (d : ℝ)) := by ring
            _ ≤ (g : ℝ) * X * Y := mul_le_mul hx hy (by positivity) (by positivity)
            _ ≤ _ := by gcongr
        _ ≤ _ := by
          have hmono : (1 / (d : ℝ) ^ 2) ≤ 2 * (f (d + 1) - f d) := by
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            simp only [f, Nat.cast_add, Nat.cast_one]
            field_simp
            nlinarith
          calc
            _ = (2 * (X : ℝ) * Y) * (1 / (d : ℝ) ^ 2) := by ring
            _ ≤ (2 * (X : ℝ) * Y) * (2 * (f (d + 1) - f d)) :=
              mul_le_mul_of_nonneg_left hmono (by positivity)
            _ = _ := by ring
    calc
      _ ≤ ∑ d ∈ Finset.Icc U Y, 4 * (X : ℝ) * Y * (f (d + 1) - f d) :=
        Finset.sum_le_sum fun d hd => hstep d (hU.trans_le (Finset.mem_Icc.mp hd).1)
      _ = 4 * (X : ℝ) * Y * (f (Y + 1) - f U) := by
        rw [← Finset.mul_sum, Finset.sum_Icc_sub hUY]
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simp only [f, one_div]
        have : 0 ≤ (((Y + 1 : ℕ) : ℝ))⁻¹ := by positivity
        linarith
  · rw [Finset.Icc_eq_empty hUY, Finset.sum_empty]
    positivity

private theorem sum_mobiusTail_card_mul_box_le (U X Y : ℕ) (hU : 0 < U)
    (F : ℕ × ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hF : ∀ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 Y, F p ≤ M) :
    (∑ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 Y,
      ((mobiusTail U p.1 p.2).card : ℝ) * F p) ≤ 4 * (X : ℝ) * Y / U * M := by
  calc
    _ ≤ ∑ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 Y, ((mobiusTail U p.1 p.2).card : ℝ) * M :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hF p hp) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_mobiusTail_card_box_le U X Y hU) hM

/-- Box form of `count_tail_le`. The bound on weight per pair is on the
full list, including every repeated row. -/
theorem count_tail_le_box (s : Seed) (W : Window) (A : Finset ℕ) (X Y : ℕ)
    (hU : 0 < W.U) (hP : ∀ r ∈ W.rows, (r.x, r.y) ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 Y)
    (M : ℝ) (hM : 0 ≤ M)
    (hweight : ∀ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 Y,
      (W.rows.map fun r => if (r.x, r.y) = p then r.weight else 0).sum ≤ M) :
    (∑ n ∈ A, |count s W exactWeight n - count s W (truncatedWeight W) n|) ≤
      4 * (X : ℝ) * Y / W.U * M := by
  let P := Finset.Icc 1 X ×ˢ Finset.Icc 1 Y
  let pairWeight (p : ℕ × ℕ) := (W.rows.map fun r =>
    if (r.x, r.y) = p then r.weight else 0).sum
  refine (count_tail_le s W A).trans ?_
  calc
    _ = ∑ p ∈ P, ((mobiusTail W.U p.1 p.2).card : ℝ) * pairWeight p := by
      simp only [pairWeight, mul_list_sum_map, sum_list_map_comm]
      refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
      have hrP : (r.x, r.y) ∈ P := hP r hr
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, ite_eq_left hrP]
      exact mul_comm _ _
    _ ≤ _ := sum_mobiusTail_card_mul_box_le W.U X Y hU pairWeight M hM hweight

/-- Box form of `major_tail_le_by_pair`. A uniform bound on the grouped
kernel mass transfers to all omitted divisors in the box. -/
theorem major_tail_le_box (s : Seed) (W : Window) (A : Finset ℕ) (X Y : ℕ)
    (hU : 0 < W.U) (hP : ∀ r ∈ W.rows, (r.x, r.y) ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 Y)
    (M : ℝ) (hM : 0 ≤ M)
    (hmajor : ∀ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 Y, (∑ n ∈ A, |majorAtPair s W p n|) ≤ M) :
    (∑ n ∈ A, |major s W exactWeight n - major s W (truncatedWeight W) n|) ≤
      4 * (X : ℝ) * Y / W.U * M :=
  (major_tail_le_by_pair s W A _ hP).trans <|
    sum_mobiusTail_card_mul_box_le W.U X Y hU
      (fun p => ∑ n ∈ A, |majorAtPair s W p n|) M hM hmajor

end Kontorovich.ApollonianLocalGlobal
