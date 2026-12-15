module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Units
import TauCeti.Data.ZMod.Count

@[expose] public section

open scoped BigOperators

namespace Kontorovich.ApollonianLocalGlobal

/-- A complete Kloosterman sum whose weight is read on a lower unit group. -/
noncomputable def weightedKloosterman (p c : ℕ) [NeZero c] (hpc : p ∣ c)
    (weight : (ZMod p)ˣ → ℂ) (a b : ℤ) : ℂ :=
  ∑ u : (ZMod c)ˣ, weight (ZMod.unitsMap hpc u) *
    ZMod.stdAddChar ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c))

private def stationaryShift {c : ℕ} (d : ZMod c) (hd : d ^ 2 = 0) (z : ZMod c) : (ZMod c)ˣ :=
  have h : (1 + d * z) * (1 - d * z) = 1 := by
    linear_combination -(z ^ 2) * hd
  ⟨1 + d * z, 1 - d * z, h, mul_comm (1 + d * z) _ ▸ h⟩

private theorem sum_standard_mul {c : ℕ} [NeZero c] (a : ZMod c) :
    (∑ z : ZMod c, ZMod.stdAddChar (a * z)) = if a = 0 then (c : ℂ) else 0 := by
  classical
  let ψ := (ZMod.stdAddChar (N := c)).mulShift a
  change (∑ z, ψ z) = _
  have hψ : ψ = 0 ↔ a = 0 := by
    constructor
    · intro h
      have h₁ := DFunLike.congr_fun h (1 : ZMod c)
      exact ZMod.injective_stdAddChar (by simpa [ψ] using h₁)
    · rintro rfl
      simp [ψ, AddChar.one_eq_zero]
  rw [ψ.sum_eq_ite, ZMod.card]
  simp only [hψ]

private theorem mul_eq_zero_iff_cast_eq_zero {d q c : ℕ} [NeZero c]
    (hdc : d * q = c) (x : ZMod c) :
    (d : ZMod c) * x = 0 ↔ (x.cast : ZMod q) = 0 := by
  have hd : d ≠ 0 := by
    intro h
    exact NeZero.ne c (by simpa [h] using hdc.symm)
  calc
    _ ↔ c ∣ d * x.val := by rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    _ ↔ q ∣ x.val := by
      generalize x.val = v
      rw [← hdc, mul_dvd_mul_iff_left hd]
    _ ↔ _ := by rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

private theorem cast_stationary_iff {q c : ℕ} (hqc : q ∣ c) (a b : ℤ) (u : (ZMod c)ˣ) :
    (((a : ZMod c) * (u : ZMod c) - (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)).cast : ZMod q) = 0 ↔
      (a : ZMod q) * ((u : ZMod c).cast : ZMod q) ^ 2 = b := by
  rw [← ZMod.castHom_apply (h := hqc)]
  simp only [map_sub, map_mul, map_intCast]
  let v := ZMod.unitsMap hqc u
  change (a : ZMod q) * (v : ZMod q) - (b : ZMod q) * ((v⁻¹ : (ZMod q)ˣ) : ZMod q) = 0 ↔
    (a : ZMod q) * (v : ZMod q) ^ 2 = b
  constructor
  · intro h
    linear_combination (v : ZMod q) * h + (b : ZMod q) * v.inv_val
  · intro h
    linear_combination ((v⁻¹ : (ZMod q)ˣ) : ZMod q) * h -
      (a : ZMod q) * (v : ZMod q) * v.val_inv

/-- A nilpotent principal-unit shift forces the stationary quadratic
congruence, even in the presence of a weight constant modulo `p`. -/
theorem weightedKloosterman_eq_sum_stationary {p d q c : ℕ} [NeZero c]
    (hpc : p ∣ c) (hpd : p ∣ d) (hdc : d * q = c) (hd₂ : c ∣ d ^ 2)
    (weight : (ZMod p)ˣ → ℂ) (a b : ℤ) :
    weightedKloosterman p c hpc weight a b =
      ∑ u ∈ Finset.univ.filter (fun u : (ZMod c)ˣ ↦
        (a : ZMod q) * ((u : ZMod c).cast : ZMod q) ^ 2 = b),
          weight (ZMod.unitsMap hpc u) *
            ZMod.stdAddChar ((a : ZMod c) * (u : ZMod c) +
              (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) := by
  classical
  let R := ZMod c
  let χ := ZMod.stdAddChar (N := c)
  let F (u : Rˣ) := weight (ZMod.unitsMap hpc u) * χ ((a : R) * (u : R) + (b : R) * ((u⁻¹ : Rˣ) : R))
  let L (u : Rˣ) := (d : R) * ((a : R) * (u : R) - (b : R) * ((u⁻¹ : Rˣ) : R))
  have hnil : (d : R) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hd₂
  let shift (z : R) := stationaryShift (d : R) hnil z
  have hmod (z : R) : ZMod.unitsMap hpc (shift z) = 1 := by
    apply Units.ext
    change (ZMod.cast ((1 : R) + (d : R) * z) : ZMod p) = 1
    rw [← ZMod.castHom_apply (h := hpc), map_add, map_one, map_mul, map_natCast,
      (ZMod.natCast_eq_zero_iff d p).2 hpd, zero_mul, add_zero]
  have hterm (u : Rˣ) (z : R) : F (u * shift z) = F u * χ (L u * z) := by
    have hv : ((u * shift z : Rˣ) : R) = (u : R) * (1 + (d : R) * z) := rfl
    have hi : (((u * shift z)⁻¹ : Rˣ) : R) = ((u⁻¹ : Rˣ) : R) * (1 - (d : R) * z) := by
      rw [mul_inv_rev, Units.val_mul, mul_comm]
      rfl
    simp only [F, L, map_mul, hmod, mul_one, hv, hi]
    rw [mul_assoc (_ : ℂ), ← χ.map_add_eq_mul]
    congr 2
    ring
  have hshift (z : R) : (∑ u : Rˣ, F (u * shift z)) = weightedKloosterman p c hpc weight a b :=
    Fintype.sum_equiv (Equiv.mulRight (shift z)) _ _ (fun _ ↦ rfl)
  have havg : (c : ℂ) * weightedKloosterman p c hpc weight a b =
      ∑ z : R, ∑ u : Rˣ, F (u * shift z) := by
    simp_rw [hshift]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hqc : q ∣ c := ⟨d, by rw [← hdc, mul_comm]⟩
  have hL (u : Rˣ) : L u = 0 ↔ (a : ZMod q) * ((u : R).cast : ZMod q) ^ 2 = b :=
    (mul_eq_zero_iff_cast_eq_zero hdc _).trans (cast_stationary_iff hqc a b u)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne c) : (c : ℂ) ≠ 0)
  rw [havg, Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  change (∑ z : R, F (u * shift z)) =
    if (a : ZMod q) * ((u : R).cast : ZMod q) ^ 2 = b then (c : ℂ) * F u else 0
  calc
    _ = ∑ z : R, F u * χ (L u * z) := Finset.sum_congr rfl fun z _ ↦ hterm u z
    _ = F u * (if L u = 0 then (c : ℂ) else 0) := by
      rw [← Finset.mul_sum]
      exact congrArg (F u * ·) (sum_standard_mul (L u))
    _ = _ := by simp only [hL]; split_ifs <;> ring

private theorem isUnit_prime_pow_of_reduce_ne_zero {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    [NeZero (p ^ k)] (x : ZMod (p ^ k))
    (hx : ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x ≠ 0) : IsUnit x := by
  have hndvd : ¬ p ∣ x.val := by
    intro h
    apply hx
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact h
  rw [← ZMod.natCast_zmod_val x]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).2 hndvd

private theorem eq_or_eq_neg_of_unit_sq_eq {p k : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hk : 0 < k) [NeZero (p ^ k)] {x y : ZMod (p ^ k)} (hx : IsUnit x) (h : x ^ 2 = y ^ 2) :
    x = y ∨ x = -y := by
  let : Fact p.Prime := ⟨hp⟩
  let π := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have hprod : (x - y) * (x + y) = 0 := by linear_combination h
  by_cases hd : π (x - y) = 0
  · have hxy : π x = π y := sub_eq_zero.mp (by simpa only [map_sub] using hd)
    have hp₂' : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hdvd := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa only [Nat.cast_ofNat] using hz)
      exact hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hdvd)
    have hsum : π (x + y) ≠ 0 := by
      rw [map_add, ← hxy, ← two_mul]
      exact mul_ne_zero hp₂' (hx.map π).ne_zero
    have hu := isUnit_prime_pow_of_reduce_ne_zero hp hk _ hsum
    exact Or.inl (sub_eq_zero.mp (hu.mul_left_injective (by simpa only [zero_mul] using hprod)))
  · have hu := isUnit_prime_pow_of_reduce_ne_zero hp hk _ hd
    exact Or.inr (add_eq_zero_iff_eq_neg.mp
      (hu.mul_right_injective (by simpa only [mul_zero] using hprod)))

private theorem int_unit_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) : IsUnit (a : ZMod (p ^ k)) := by
  have h := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).2 (mt Int.natCast_dvd.2 ha)
  obtain hpos | hneg := Int.natAbs_eq a
  · rw [hpos, Int.cast_natCast]
    exact h
  · rw [hneg, Int.cast_neg, Int.cast_natCast]
    exact h.neg

private theorem card_units_reduction_mem_le {d q c : ℕ} [NeZero q] [NeZero c]
    (hdc : d * q = c) (roots : Finset (ZMod q)) :
    (Finset.univ.filter fun u : (ZMod c)ˣ ↦ ((u : ZMod c).cast : ZMod q) ∈ roots).card ≤
      d * roots.card := by
  classical
  let t := Finset.univ.filter fun x : ZMod c ↦ (x.val : ZMod q) ∈ roots
  have hqc : q ∣ c := ⟨d, by rw [← hdc, mul_comm]⟩
  have hcard := ZMod.mul_card_filter_natCast_val hqc (fun x ↦ x ∈ roots)
  have hroots : Finset.univ.filter (fun x : ZMod q ↦ x ∈ roots) = roots := by ext; simp
  rw [hroots] at hcard
  have ht : t.card = d * roots.card := by
    apply Nat.eq_of_mul_eq_mul_left (NeZero.pos q)
    calc
      q * t.card = c * roots.card := hcard
      _ = q * (d * roots.card) := by rw [← hdc]; ring
  rw [← ht]
  apply Finset.card_le_card_of_injOn (fun u : (ZMod c)ˣ ↦ (u : ZMod c))
  · intro u hu
    have hu' := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (ZMod.cast_eq_val (R := ZMod q) (u : ZMod c)) ▸ hu'⟩
  · intro u _ v _ h
    exact Units.ext h

/-- The stationary congruence has at most two roots and each admits at most
`p ^ (m - m / 2)` lifts. The estimate allows any bounded weight modulo `p`. -/
private theorem norm_weightedKloosterman_prime_pow_le {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp₂ : p ≠ 2) (hm : 2 ≤ m) (hpc : p ∣ p ^ m)
    (weight : (ZMod p)ˣ → ℂ) (hw : ∀ u, ‖weight u‖ ≤ 1) (a b : ℤ)
    (hab : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
    ‖weightedKloosterman p (p ^ m) hpc weight a b‖ ≤ 2 * (p : ℝ) ^ (m - m / 2) := by
  classical
  let k := m / 2
  let q := p ^ k
  let d := p ^ (m - k)
  let c := p ^ m
  have hk : 0 < k := by dsimp [k]; omega
  have hkm : k ≤ m := Nat.div_le_self _ _
  have : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hqc : q ∣ c := pow_dvd_pow p hkm
  have hdc : d * q = c := by rw [← pow_add, Nat.sub_add_cancel hkm]
  have hpd : p ∣ d := dvd_pow_self p (by dsimp [k]; omega)
  have hd₂ : c ∣ d ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow p (by dsimp [k]; omega)
  let red (u : (ZMod c)ˣ) : ZMod q := (u : ZMod c).cast
  let P (u : (ZMod c)ˣ) : Prop := (a : ZMod q) * red u ^ 2 = b
  let s := Finset.univ.filter P
  rw [weightedKloosterman_eq_sum_stationary hpc hpd hdc hd₂]
  change ‖∑ u ∈ s, _‖ ≤ _
  have hs : s.card ≤ d * 2 := by
    by_cases h : s.Nonempty
    · obtain ⟨u, hu⟩ := h
      have hu' := (Finset.mem_filter.mp hu).2
      have ha : IsUnit (a : ZMod q) := by
        by_cases hpa : (p : ℤ) ∣ a
        · have hb : IsUnit (b : ZMod q) := int_unit_prime_pow hp hk (fun hpb ↦ hab ⟨hpa, hpb⟩)
          apply isUnit_of_mul_isUnit_left (y := red u ^ 2)
          rwa [hu']
        · exact int_unit_prime_pow hp hk hpa
      let roots : Finset (ZMod q) := {red u, -red u}
      have hsub : s ⊆ Finset.univ.filter (fun v : (ZMod c)ˣ ↦ red v ∈ roots) := by
        intro v hv
        have hv' := (Finset.mem_filter.mp hv).2
        have he : red v ^ 2 = red u ^ 2 := ha.mul_right_inj.mp (hv'.trans hu'.symm)
        have hr : IsUnit (red v) := ZMod.isUnit_cast_of_dvd hqc v
        have hr' := eq_or_eq_neg_of_unit_sq_eq hp hp₂ hk hr he
        simpa [roots] using hr'
      have hr : roots.card ≤ 2 := by
        simpa [roots] using Finset.card_insert_le (red u) {-red u}
      exact (Finset.card_le_card hsub).trans
        ((card_units_reduction_mem_le hdc roots).trans (Nat.mul_le_mul_left d hr))
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      exact Nat.zero_le _
  calc
    _ ≤ ∑ u ∈ s, ‖weight (ZMod.unitsMap hpc u) *
        ZMod.stdAddChar ((a : ZMod c) * (u : ZMod c) +
          (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _u ∈ s, (1 : ℝ) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      simpa only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one] using
        hw (ZMod.unitsMap hpc u)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have he : (d : ℝ) = (p : ℝ) ^ (m - m / 2) := Nat.cast_pow ..
      rw [← he, mul_comm]
      exact_mod_cast hs

/-- The primitive odd prime-power estimate in the form used for the paired
minor-arc sum. -/
theorem norm_weightedKloosterman_le_three_quarters {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp₂ : p ≠ 2) (hm : 2 ≤ m) (hpc : p ∣ p ^ m)
    (weight : (ZMod p)ˣ → ℂ) (hw : ∀ u, ‖weight u‖ ≤ 1) (a b : ℤ)
    (hab : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
    ‖weightedKloosterman p (p ^ m) hpc weight a b‖ ≤ 2 * ((p ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
  refine (norm_weightedKloosterman_prime_pow_le hp hp₂ hm hpc weight hw a b hab).trans ?_
  rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) m, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast (p : ℝ) (m - m / 2)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) ?_) (by norm_num)
  have h : 4 * (m - m / 2) ≤ 3 * m := by omega
  have h' : (4 : ℝ) * (↑(m - m / 2) : ℝ) ≤ 3 * m := by exact_mod_cast h
  linarith

end Kontorovich.ApollonianLocalGlobal
