module

public import Kontorovich.ApollonianLocalGlobal.PrimePaired
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

/-! BK (5.30). Reduce the outer unit average when the shift
has the conductor factor. Unit counts are retained on both sides. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open CircleMethod

variable {q c : ℕ} [NeZero q] [NeZero c]

theorem scaled_shift_char (h : q ∣ c) (d : ℕ) (hd : d*q = c)
    (a : ℤ) (x : (ZMod c)ˣ) :
    ZMod.stdAddChar (((d*a : ℤ) : ZMod c) * (x : ZMod c)) =
      ZMod.stdAddChar ((a : ZMod q) * (ZMod.unitsMap h x : ZMod q)) := by
  let v : ℤ := (x : ZMod c).val
  have hc : (v : ZMod c) = (x : ZMod c) := by simp [v]
  have hq : (v : ZMod q) = (ZMod.unitsMap h x : ZMod q) := by
    change (v : ZMod q) = ZMod.castHom h (ZMod q) (x : ZMod c)
    exact (map_intCast (ZMod.castHom h (ZMod q)) v).symm.trans (congrArg _ hc)
  rw [← hq, ← hc, ← Int.cast_mul, ← Int.cast_mul,
    ← stdExp_div_eq_stdAddChar, ← stdExp_div_eq_stdAddChar]
  congr 1
  have hc' : (d:ℝ) * q = c := by exact_mod_cast hd
  push_cast
  apply (div_eq_div_iff (by (expose_names; exact NeZero.natCast_ne c ℝ)) (by (expose_names; exact NeZero.natCast_ne q ℝ))).mpr
  rw [← hc']
  ring

theorem unit_average_project (h : q ∣ c) (F : (ZMod q)ˣ → ℂ) :
    (q.totient : ℂ) * (∑ x : (ZMod c)ˣ, F (ZMod.unitsMap h x)) =
      (c.totient : ℂ) * (∑ y : (ZMod q)ˣ, F y) := by
  let π := ZMod.unitsMap h
  have hr (y : (ZMod q)ˣ) :
      (∑ x : (ZMod c)ˣ, F (π x * y)) = ∑ x : (ZMod c)ˣ, F (π x) := by
    obtain ⟨z,rfl⟩ := ZMod.unitsMap_surjective h y
    simpa using (Equiv.sum_comp (Equiv.mulRight z) (fun x => F (π x)))
  have hl (x : (ZMod c)ˣ) : (∑ y : (ZMod q)ˣ, F (π x * y)) = ∑ y, F y :=
    Equiv.sum_comp (Equiv.mulLeft (π x)) F
  have he := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun x : (ZMod c)ˣ => fun y : (ZMod q)ˣ => F (π x * y))
  simpa only [hl, hr, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ZMod.card_units_eq_totient] using he.symm

/-- BK's outer and reduced denominators. The exact ratio is φ(c)/φ(q),
which also accounts for primes dividing c but missing from q. -/
theorem pairedAt_scaled (h : q ∣ c) (d : ℕ) (hd : d*q = c)
    (f g : PhaseData q) (u : (ZMod q)ˣ) (a : ℤ) :
    (q.totient : ℂ) * pairedAt h f g u (d*a) = (c.totient : ℂ) * paired f g u a := by
  unfold pairedAt paired
  simp_rw [scaled_shift_char h d hd a]
  exact unit_average_project h (fun x => f.sum (x*u) * star (g.sum (x*u)) *
    ZMod.stdAddChar ((a : ZMod q) * (x : ZMod q)))

/-- Lower the conductor when both frequencies have a common prime
factor. The p lifts have identical weight, including when the residual
modulus is just p. -/
private theorem weighted_drop_prime {p : ℕ} [Fact p.Prime] (k : ℕ)
    (h : p ∣ p^(k+1)) (h' : p ∣ p^(k+2))
    (w : (ZMod p)ˣ → ℂ) (a b : ℤ) :
    weightedKloosterman p (p^(k+2)) h' w (p*a) (p*b) =
      (p:ℂ) * weightedKloosterman p (p^(k+1)) h w a b := by
  let d := p^(k+1)
  have hc : p*d = p^(k+2) := by unfold d; rw [pow_succ p (k+1), mul_comm]
  have hd : d ∣ p^(k+2) := dvd_of_mul_left_eq _ hc
  let F (x : (ZMod d)ˣ) := w (ZMod.unitsMap h x) *
    ZMod.stdAddChar ((a : ZMod d) * (x : ZMod d) + (b : ZMod d) * (↑(x⁻¹) : ZMod d))
  have he : weightedKloosterman p (p^(k+2)) h' w (p*a) (p*b) =
      ∑ x, F (ZMod.unitsMap hd x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hmap : ZMod.unitsMap h (ZMod.unitsMap hd x) = ZMod.unitsMap h' x :=
      DFunLike.congr_fun (ZMod.unitsMap_comp h hd) x
    unfold F
    rw [hmap, ← map_inv, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      scaled_shift_char hd p hc a x, scaled_shift_char hd p hc b (x⁻¹)]
  have hp := (Fact.out : p.Prime)
  have ht : (p^(k+2)).totient = d.totient * p := by
    unfold d
    rw [Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hp, pow_succ]
    ring
  have hn : (d.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos hp.pos _)).ne'
  apply mul_left_cancel₀ hn
  rw [he, unit_average_project hd F, ht, Nat.cast_mul, mul_assoc]
  rfl

/-- All shifts, including multiples of p. Retain the gcd loss of §5.2. -/
theorem weighted_gcd_fourth {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2)
    (w : (ZMod p)ˣ → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) (hs : ∀ x u, w (x*u^2) = w x)
    (k : ℕ) (h : p ∣ p^(k+1)) (a b : ℤ) :
    ‖weightedKloosterman p (p^(k+1)) h w a b‖^4 ≤
      16 * ((p^(k+1) : ℕ):ℝ)^3 * (Nat.gcd (p^(k+1)) a.natAbs : ℝ) := by
  have hp := (Fact.out : p.Prime)
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : (0:ℝ) < p := by linarith
  induction k generalizing a b with
  | zero =>
    simp only [zero_add, pow_one] at h ⊢
    have he : weightedKloosterman p p h w a b = primeWeightedSum w a b := by
      simp only [weightedKloosterman, ZMod.unitsMap_self, MonoidHom.id_apply, primeWeightedSum]
    rw [he]
    by_cases ha : (p : ℤ) ∣ a
    · have hga := Nat.gcd_eq_left (Int.natCast_dvd.mp ha)
      rw [hga]
      have ht : ‖primeWeightedSum w a b‖ ≤ p := by
        unfold primeWeightedSum
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans ?_)
        · intro x _
          simpa only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one] using hw x
        · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
            ZMod.card_units_eq_totient, mul_one]
          exact_mod_cast Nat.totient_le p
      refine (pow_le_pow_left₀ (norm_nonneg _) ht 4).trans ?_
      nlinarith [show 0 ≤ (p:ℝ)^4 by positivity]
    · have hne : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
      have hh := primeWeightedSum_pointwise_fourth_le w 1 zero_le_one hw hs (b := b) hne
      have hg : (1:ℝ) ≤ Nat.gcd p a.natAbs := by
        exact_mod_cast Nat.gcd_pos_of_pos_left a.natAbs hp.pos
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hg)
      apply le_of_mul_le_mul_left _ hpos
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ ‖primeWeightedSum w a b‖^4 by positivity),
        show 0 ≤ (p:ℝ)^4 by positivity]
  | succ k ih =>
    by_cases hab : (p:ℤ) ∣ a ∧ (p:ℤ) ∣ b
    · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := hab
      have hd : p ∣ p^(k+1) := dvd_pow_self p (Nat.succ_ne_zero k)
      rw [weighted_drop_prime k hd h, norm_mul, Complex.norm_natCast, mul_pow]
      refine (mul_le_mul_of_nonneg_left (ih hd a b) (by positivity : 0 ≤ (p:ℝ)^4)).trans_eq ?_
      rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ' p (k+1), Nat.gcd_mul_left]
      push_cast
      ring
    · have hb := norm_weightedKloosterman_le_three_quarters hp hp₂ (by omega) h w hw a b hab
      have hg : (1:ℝ) ≤ Nat.gcd (p^(k+2)) a.natAbs := by
        exact_mod_cast Nat.gcd_pos_of_pos_left a.natAbs (pow_pos hp.pos (k+2))
      refine (pow_le_pow_left₀ (norm_nonneg _) hb 4).trans ?_
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
      norm_num
      exact le_mul_of_one_le_right (by positivity) hg

private theorem paired_gcd_fourth {p k : ℕ} [Fact p.Prime]
    (hp₂ : p ≠ 2)
    (f g : PhaseData (p^(k+1)))
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (hg : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1)
    (htwo : IsUnit (2 : ZMod (p^(k+1)))) (u : (ZMod (p^(k+1)))ˣ)
    (a : ℤ) :
    ‖paired f g u a‖^4 ≤ (f.amplitude * g.amplitude)^4 *
      (16 * ((p^(k+1):ℕ):ℝ)^3 * (Nat.gcd (p^(k+1)) a.natAbs : ℝ)) := by
  have hp := (Fact.out : p.Prime)
  let M := f.amplitude * g.amplitude
  have hm : 0 ≤ M := mul_nonneg f.amplitude_nonneg g.amplitude_nonneg
  by_cases hz : paired f g u a = 0
  · rw [hz,norm_zero, zero_pow (by decide : 4 ≠ 0)]
    positivity
  obtain ⟨b,hb,_⟩ := paired_reduction f g u a htwo hz
  have h : p ∣ p^(k+1) := dvd_pow_self p (Nat.succ_ne_zero k)
  obtain ⟨wt,hwt⟩ := square_weight_descends hp hp₂ h (pairWeight f g u)
    (pairWeight_mul_sq f g u)
  have H (z : (ZMod p)ˣ) : ‖wt z‖ ≤ M := by
    obtain ⟨x,rfl⟩ := ZMod.unitsMap_surjective h z
    rw [hwt]
    exact norm_pairWeight_le f g hf hg htwo u x
  have hm' : 0 < M := by
    refine lt_of_le_of_ne hm ?_
    intro h0
    apply hz
    rw [hb]
    apply Finset.sum_eq_zero
    intro x _
    have ht := H (ZMod.unitsMap h x)
    rw [hwt, ← h0] at ht
    rw [norm_le_zero_iff.mp ht, zero_mul]
  let w := fun z => wt z / (M : ℂ)
  have hw (z) : ‖w z‖ ≤ 1 := by
    unfold w
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm']
    exact (div_le_one hm').mpr (H z)
  have he : paired f g u a =
      (M:ℂ) * weightedKloosterman p (p^(k+1)) h w a b.val := by
    rw [hb, weightedKloosterman, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hM : (M : ℂ) ≠ 0 := by exact_mod_cast hm'.ne'
    simp only [w, hwt, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← mul_assoc, mul_div_cancel₀ _ hM]
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm']
  have hs (x v : (ZMod p)ˣ) : w (x*v^2) = w x := by
    obtain ⟨x,rfl⟩ := ZMod.unitsMap_surjective h x
    obtain ⟨v,rfl⟩ := ZMod.unitsMap_surjective h v
    unfold w
    rw [← map_pow, ← map_mul, hwt, hwt, pairWeight_mul_sq]
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (weighted_gcd_fourth hp₂ w hw hs k h a b.val)
    (by positivity)

private theorem pairedAt_support {p j k : ℕ} [Fact p.Prime]
    (h : p^(k+1) ∣ p^(j+1)) (d : ℕ) (hd : d*p^(k+1) = p^(j+1))
    (f g : PhaseData (p^(k+1))) (u : (ZMod (p^(k+1)))ˣ) (a : ℤ)
    (hne : pairedAt h f g u a ≠ 0) : (d:ℤ) ∣ a := by
  let R := ZMod (p^(j+1))
  let t : R := ↑(p^(k+1) : ℕ)
  let hp := dvd_pow_self p (Nat.succ_ne_zero j)
  let π := ZMod.castHom hp (ZMod p)
  have ht : π t = 0 := by
    rw [show t = ((p^(k+1) : ℕ) : R) from rfl, map_natCast, ZMod.natCast_eq_zero_iff]
    exact dvd_pow_self p (Nat.succ_ne_zero k)
  have hu (x : Rˣ) : IsUnit ((x:R) + t) := by
    let y := (x:R) + t
    have hy : π y ≠ 0 := by
      unfold y
      rw [map_add, ht, add_zero]
      exact (ZMod.unitsMap hp x).ne_zero
    have hy' : ¬ p ∣ y.val := by
      intro he
      apply hy
      rw [show π = ZMod.castHom hp (ZMod p) from rfl, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
      exact he
    change IsUnit y
    rw [← ZMod.natCast_zmod_val y]
    exact
      (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (Nat.succ_pos j)).mpr hy'
  let T (x : Rˣ) := (hu x).unit
  have hinj : Function.Injective T := by
    intro x y he
    exact Units.ext (add_right_cancel (show (x:R) + t = (y:R) + t from congrArg Units.val he))
  let e := Equiv.ofBijective T (Finite.injective_iff_bijective.mp hinj)
  have hmap (x : Rˣ) : ZMod.unitsMap h (e x) = ZMod.unitsMap h x := by
    apply Units.ext
    change ZMod.castHom h _ ((x:R) + t) = ZMod.castHom h _ (x : R)
    rw [map_add, show t = ((p^(k+1) : ℕ) : R) from rfl, map_natCast, ZMod.natCast_self, add_zero]
  let F (x : Rˣ) := f.sum (ZMod.unitsMap h x * u) * star (g.sum (ZMod.unitsMap h x * u)) *
    ZMod.stdAddChar ((a : R) * (x : R))
  have hs (x : Rˣ) : F (e x) = F x * ZMod.stdAddChar ((a:R)*t) := by
    unfold F
    rw [hmap, show (↑(e x) : R) = (x:R)+t from rfl, mul_add, AddChar.map_add_eq_mul]
    simp only [mul_assoc]
  have he := Equiv.sum_comp e F
  simp_rw [hs] at he
  rw [← Finset.sum_mul] at he
  have hh : ZMod.stdAddChar ((a:R)*t) = 1 :=
    mul_left_cancel₀ hne (by rw [mul_one]; exact he)
  have hz : (a:R)*t = 0 := ZMod.injective_stdAddChar (hh.trans (AddChar.map_zero_eq_one _).symm)
  have hv : ((p^(j+1):ℕ) : ℤ) ∣ a * ((p^(k+1):ℕ):ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_natCast]
    exact hz
  have hn : ((p^(k+1):ℕ):ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  rw [← hd, Nat.cast_mul] at hv
  exact (mul_dvd_mul_iff_right hn).mp hv


/-- Lemma 5.7 at odd prime powers with positive inner exponent.
The outer gcd includes the loss of all omitted conductor digits. -/
theorem pairedAt_odd_prime_power {p j k : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2)
    (h : p^(k+1) ∣ p^(j+1)) (d : ℕ) (hd : d*p^(k+1) = p^(j+1))
    (f g : PhaseData (p^(k+1)))
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (hg : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1)
    (htwo : IsUnit (2 : ZMod (p^(k+1)))) (u : (ZMod (p^(k+1)))ˣ) (a : ℤ) :
    ‖pairedAt h f g u a‖^4 ≤ (f.amplitude * g.amplitude)^4 *
      (16 * ((p^(j+1):ℕ):ℝ)^3 * (Nat.gcd (p^(j+1)) a.natAbs : ℝ)) := by
  by_cases hz : pairedAt h f g u a = 0
  · rw [hz,norm_zero, zero_pow (by decide : 4 ≠ 0)]
    positivity
  obtain ⟨b,rfl⟩ := pairedAt_support h d hd f g u a hz
  have hp := (Fact.out : p.Prime)
  have he : d * p^k = p^j := by
    rw [pow_succ, pow_succ, ← mul_assoc] at hd
    exact Nat.eq_of_mul_eq_mul_right hp.pos hd
  have ht : (p^(j+1)).totient = d * (p^(k+1)).totient := by
    rw [Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hp, ← mul_assoc, he]
  have hi := pairedAt_scaled h d hd f g u b
  rw [ht, Nat.cast_mul, mul_comm (d:ℂ), mul_assoc] at hi
  have hn : ((p^(k+1)).totient:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos hp.pos _)).ne'
  rw [mul_left_cancel₀ hn hi, norm_mul, Complex.norm_natCast, mul_pow]
  refine (mul_le_mul_of_nonneg_left (paired_gcd_fourth hp₂ f g hf hg htwo u b)
    (by positivity : 0 ≤ (d:ℝ)^4)).trans_eq ?_
  rw [← hd, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
  push_cast
  ring

end Kontorovich.ApollonianLocalGlobal
