module

public import Kontorovich.ApollonianLocalGlobal.Conductor
public import Kontorovich.ApollonianLocalGlobal.WeightedStationary
import TauCeti.Data.ZMod.Count

/-! Dyadic stationary phase with a bounded weight of conductor dividing eight. -/

public section
open scoped BigOperators

namespace Kontorovich.ApollonianLocalGlobal

private theorem unit_intCast_two_pow {k : ℕ} (hk : 0 < k) {a : ℤ}
    (ha : ¬ (2 : ℤ) ∣ a) : IsUnit (a : ZMod (2 ^ k)) := by
  have h := (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two hk).2
    (mt Int.natCast_dvd.2 ha)
  obtain hpos | hneg := Int.natAbs_eq a
  · rw [hpos, Int.cast_natCast]
    exact h
  · rw [hneg, Int.cast_neg, Int.cast_natCast]
    exact h.neg

private theorem sq_one_reduce {k : ℕ} (hk : 2 ≤ k) (u : (ZMod (2 ^ k))ˣ)
    (hu : (u : ZMod (2 ^ k)) ^ 2 = 1) :
    (↑(ZMod.unitsMap (pow_dvd_pow 2 (Nat.sub_le k 1)) u) : ZMod (2 ^ (k - 1))) = 1 ∨
    (↑(ZMod.unitsMap (pow_dvd_pow 2 (Nat.sub_le k 1)) u) : ZMod (2 ^ (k - 1))) = -1 := by
  let x := (u : ZMod (2 ^ k)).val
  have hx : Odd x := by
    have h := (ZMod.val_coe_unit_coprime u).coprime_dvd_right
      (dvd_pow_self 2 (by omega : k ≠ 0))
    rwa [Nat.coprime_two_right] at h
  have hdvd : 2 ^ k ∣ (x - 1) * (x + 1) := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_mul, Nat.cast_sub hx.pos, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    linear_combination hu)
  have hxpos := hx.pos
  obtain ⟨t, ht⟩ := hx
  have hminus : x - 1 = 2 * t := by omega
  have hplus : x + 1 = 2 * (t + 1) := by omega
  have he : 4 * 2 ^ (k - 2) = 2 ^ k := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, show 2 + (k - 2) = k by omega]
  rw [← he, hminus, hplus, show 2 * t * (2 * (t + 1)) = 4 * (t * (t + 1)) by ring] at hdvd
  have hd := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp hdvd
  have hsplit : 2 ^ (k - 2) ∣ t ∨ 2 ^ (k - 2) ∣ t + 1 := by
    rcases Nat.even_or_odd t with ht_even | ht_odd
    · exact Or.inl (((Nat.coprime_two_left.mpr (ht_even.add_odd odd_one)).pow_left _
        ).dvd_of_dvd_mul_right hd)
    · exact Or.inr (((Nat.coprime_two_left.mpr ht_odd).pow_left _).dvd_of_dvd_mul_left hd)
  have he' : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  change ((u : ZMod (2 ^ k)).cast : ZMod (2 ^ (k - 1))) = 1 ∨
    ((u : ZMod (2 ^ k)).cast : ZMod (2 ^ (k - 1))) = -1
  rw [ZMod.cast_eq_val]
  change (x : ZMod (2 ^ (k - 1))) = 1 ∨ (x : ZMod (2 ^ (k - 1))) = -1
  rcases hsplit with hd | hd
  · left
    apply sub_eq_zero.mp
    have hz : ((x - 1 : ℕ) : ZMod (2 ^ (k - 1))) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, ← he', hminus]
      exact Nat.mul_dvd_mul_left 2 hd
    simpa only [Nat.cast_sub hxpos, Nat.cast_one] using hz
  · right
    apply add_eq_zero_iff_eq_neg.mp
    have hz : ((x + 1 : ℕ) : ZMod (2 ^ (k - 1))) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, ← he', hplus]
      exact Nat.mul_dvd_mul_left 2 hd
    simpa only [Nat.cast_add, Nat.cast_one] using hz

private theorem norm_weighted_dyadic_primitive {m : ℕ} (hm : 5 ≤ m)
    (h : 8 ∣ 2 ^ m) (w : (ZMod 8)ˣ → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) (a b : ℤ)
    (hab : ¬ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b)) :
    ‖weightedKloosterman 8 (2 ^ m) h w a b‖ ≤ 4 * (2 : ℝ) ^ (m - m / 2) := by
  classical
  let k := m / 2
  let c := 2 ^ m
  let q := 2 ^ k
  let r := 2 ^ (k - 1)
  let d := 2 ^ (m - k)
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hdc : d * q = c := by rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self _ _)]
  have hpd : 8 ∣ d := pow_dvd_pow 2 (show 3 ≤ m - k by dsimp [k]; omega)
  have hd₂ : c ∣ d ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow 2 (by dsimp [k]; omega)
  have hqc : q ∣ c := pow_dvd_pow 2 (Nat.div_le_self _ _)
  have hrq : r ∣ q := pow_dvd_pow 2 (Nat.sub_le _ _)
  have hrc : r ∣ c := hrq.trans hqc
  have hrc' : (2 * d) * r = c := by
    rw [mul_comm 2 d, mul_assoc, ← pow_succ', show k - 1 + 1 = k by omega]
    exact hdc
  let red := ZMod.unitsMap hqc
  let red' := ZMod.unitsMap hrc
  let P (u : (ZMod c)ˣ) : Prop := (a : ZMod q) * (red u : ZMod q) ^ 2 = b
  let s := Finset.univ.filter P
  rw [weightedKloosterman_eq_sum_stationary h hpd hdc hd₂]
  change ‖∑ u ∈ s, _‖ ≤ _
  have hs : s.card ≤ (2 * d) * 2 := by
    by_cases hne : s.Nonempty
    · obtain ⟨u, hu⟩ := hne
      have hu' := (Finset.mem_filter.mp hu).2
      have ha : IsUnit (a : ZMod q) := by
        by_cases hpa : (2 : ℤ) ∣ a
        · have hb : IsUnit (b : ZMod q) :=
            unit_intCast_two_pow (by omega) (fun hpb ↦ hab ⟨hpa, hpb⟩)
          apply isUnit_of_mul_isUnit_left (y := (red u : ZMod q) ^ 2)
          rwa [hu']
        · exact unit_intCast_two_pow (by omega) hpa
      let roots : Finset ((ZMod r)ˣ) := {red' u, -red' u}
      have hsub : s ⊆ Finset.univ.filter (fun v : (ZMod c)ˣ ↦ red' v ∈ roots) := by
        intro v hv
        have hv' := (Finset.mem_filter.mp hv).2
        have he : (red v : ZMod q) ^ 2 = (red u : ZMod q) ^ 2 :=
          ha.mul_right_inj.mp (hv'.trans hu'.symm)
        have hquot : ((red v * (red u)⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 2 = 1 := by
          rw [Units.val_mul, mul_pow, he, ← mul_pow, ← Units.val_mul]
          simp
        have hred (z : (ZMod c)ˣ) : ZMod.unitsMap hrq (red z) = red' z :=
          DFunLike.congr_fun (ZMod.unitsMap_comp hrq hqc) z
        have hh := sq_one_reduce hk (red v * (red u)⁻¹) hquot
        rw [map_mul, map_inv, hred, hred] at hh
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hh with hh | hh
        · have hh' : red' v * (red' u)⁻¹ = 1 := Units.ext hh
          have he' : red' v = red' u := by
            simpa using congrArg (· * red' u) hh'
          simp [roots, he']
        · have hh' : red' v * (red' u)⁻¹ = -1 := Units.ext hh
          have he' : red' v = -red' u := by
            simpa using congrArg (· * red' u) hh'
          simp [roots, he']
      let t := Finset.univ.filter fun x : ZMod c ↦ (x.val : ZMod r) ∈ roots.image Units.val
      have hcand := ZMod.mul_card_filter_natCast_val hrc (fun x ↦ x ∈ roots.image Units.val)
      rw [show Finset.univ.filter (fun x : ZMod r ↦ x ∈ roots.image Units.val) =
        roots.image Units.val by ext; simp] at hcand
      have ht : t.card = (2 * d) * (roots.image Units.val).card := by
        apply Nat.eq_of_mul_eq_mul_left (by dsimp [r]; positivity : 0 < r)
        calc
          _ = c * (roots.image Units.val).card := hcand
          _ = _ := by rw [← hrc']; ring
      have hst : s.card ≤ t.card := by
        apply Finset.card_le_card_of_injOn (fun v : (ZMod c)ˣ ↦ (v : ZMod c))
        · intro v hv
          have hv' := (Finset.mem_filter.mp (hsub hv)).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr
            ⟨red' v, hv', ZMod.cast_eq_val (R := ZMod r) (v : ZMod c)⟩⟩
        · intro v _ z _ hvz
          exact Units.ext hvz
      rw [ht] at hst
      have hroots : roots.card ≤ 2 := by
        simpa [roots] using (Finset.card_insert_le (red' u) ({-red' u} : Finset ((ZMod r)ˣ)))
      exact hst.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans hroots))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  calc
    _ ≤ ∑ u ∈ s, ‖w (ZMod.unitsMap h u) * ZMod.stdAddChar
        ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _u ∈ s, (1 : ℝ) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      simpa only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one] using
        hw (ZMod.unitsMap h u)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      calc
        _ ≤ (((2 * d) * 2 : ℕ) : ℝ) := by exact_mod_cast hs
        _ = _ := by
          dsimp only [d, k]
          push_cast
          ring

private theorem weighted_dyadic_drop (k : ℕ)
    (h : 8 ∣ 2 ^ (k+3)) (h' : 8 ∣ 2 ^ (k+4)) (w : (ZMod 8)ˣ → ℂ) (a b : ℤ) :
    weightedKloosterman 8 (2 ^ (k+4)) h' w (2*a) (2*b) =
      2 * weightedKloosterman 8 (2 ^ (k+3)) h w a b := by
  let d := 2 ^ (k+3)
  have hd : 2 * d = 2 ^ (k+4) := by unfold d; rw [← pow_succ']
  have hdd : d ∣ 2 ^ (k+4) := dvd_of_mul_left_eq _ hd
  let F (x : (ZMod d)ˣ) := w (ZMod.unitsMap h x) *
    ZMod.stdAddChar ((a : ZMod d) * (x : ZMod d) + (b : ZMod d) * (↑(x⁻¹) : ZMod d))
  have he : weightedKloosterman 8 (2 ^ (k+4)) h' w (2*a) (2*b) =
      ∑ x, F (ZMod.unitsMap hdd x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmap : ZMod.unitsMap h (ZMod.unitsMap hdd x) = ZMod.unitsMap h' x :=
      DFunLike.congr_fun (ZMod.unitsMap_comp h hdd) x
    unfold F
    rw [hmap, ← map_inv, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    exact congrArg (w (ZMod.unitsMap h' x) * ·) (congrArg₂ (· * ·)
      (scaled_shift_char hdd 2 hd a x) (scaled_shift_char hdd 2 hd b (x⁻¹)))
  have ht : (2 ^ (k+4)).totient = d.totient * 2 := by
    unfold d
    rw [Nat.totient_prime_pow_succ Nat.prime_two, Nat.totient_prime_pow_succ Nat.prime_two]
    simp [pow_succ]
  have hn : (d.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by unfold d; positivity)).ne'
  apply mul_left_cancel₀ hn
  rw [he, unit_average_project hdd F, ht, Nat.cast_mul, mul_assoc]
  rfl

private theorem norm_weightedKloosterman_dyadic_trivial (m : ℕ) (h : 8 ∣ 2 ^ m)
    (w : (ZMod 8)ˣ → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) (a b : ℤ) :
    ‖weightedKloosterman 8 (2 ^ m) h w a b‖ ≤ ((2 ^ m : ℕ) : ℝ) := by
  unfold weightedKloosterman
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) ?_).trans ?_)
  · intro x _
    simpa only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one] using
      hw (ZMod.unitsMap h x)
  · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ZMod.card_units_eq_totient, mul_one]
    exact_mod_cast Nat.totient_le (2 ^ m)

/-- The fourth-power estimate for every dyadic modulus divisible by eight. -/
theorem weighted_dyadic_gcd_fourth (w : (ZMod 8)ˣ → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1)
    (k : ℕ) (h : 8 ∣ 2 ^ (k+3)) (a b : ℤ) :
    ‖weightedKloosterman 8 (2 ^ (k+3)) h w a b‖ ^ 4 ≤
      256 * ((2 ^ (k+3) : ℕ) : ℝ) ^ 3 * (Nat.gcd (2 ^ (k+3)) a.natAbs : ℝ) := by
  have hg (j : ℕ) (a : ℤ) : (1 : ℝ) ≤ Nat.gcd (2 ^ j) a.natAbs := by
    exact_mod_cast Nat.gcd_pos_of_pos_left a.natAbs (by positivity : 0 < 2 ^ j)
  induction k generalizing a b with
  | zero =>
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_weightedKloosterman_dyadic_trivial 3 h w hw a b) 4).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (hg 3 a))
    norm_num
  | succ k ih =>
    by_cases hab : (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b
    · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := hab
      have hd : 8 ∣ 2 ^ (k+3) := pow_dvd_pow 2 (by omega : 3 ≤ k+3)
      change ‖weightedKloosterman 8 (2 ^ (k+4)) h w (2*a) (2*b)‖ ^ 4 ≤ _
      rw [weighted_dyadic_drop k hd h, norm_mul, Complex.norm_ofNat, mul_pow]
      refine (mul_le_mul_of_nonneg_left (ih hd a b) (by positivity : 0 ≤ (2:ℝ)^4)).trans_eq ?_
      rw [show k + 1 + 3 = k + 3 + 1 by omega, pow_succ' 2 (k+3),
        Int.natAbs_mul, show Int.natAbs 2 = 2 from rfl, Nat.gcd_mul_left]
      push_cast
      ring
    · cases k with
      | zero =>
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_weightedKloosterman_dyadic_trivial 4 h w hw a b) 4).trans ?_
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (hg 4 a))
        norm_num
      | succ k =>
        let m := k + 5
        change ‖weightedKloosterman 8 (2 ^ m) h w a b‖ ^ 4 ≤
          256 * ((2 ^ m : ℕ) : ℝ) ^ 3 * (Nat.gcd (2 ^ m) a.natAbs : ℝ)
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_weighted_dyadic_primitive (by omega)
          h w hw a b hab) 4).trans ?_
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (hg m a))
        rw [mul_pow, ← pow_mul, Nat.cast_pow, ← pow_mul]
        norm_num
        exact pow_le_pow_right₀ (by norm_num) (by omega)

end Kontorovich.ApollonianLocalGlobal
