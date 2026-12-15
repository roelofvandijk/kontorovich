module

public import Kontorovich.ApollonianLocalGlobal.Paired
public import Kontorovich.ApollonianLocalGlobal.SharpComplete
public import Kontorovich.ApollonianLocalGlobal.PrimeMoment
public import Kontorovich.ApollonianLocalGlobal.WeightedStationary
import TauCeti.Data.ZMod.PrincipalUnits
import Mathlib.Analysis.Real.Sqrt

/-! BK §5.2. The prime-modulus bound for unequal shifts. Fourth powers
avoid fractional exponent conversions in the bound. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

variable {q : ℕ} [NeZero q]

def PhaseData.amplitude (f : PhaseData q) : ℝ :=
  Real.sqrt (Int.gcd (q:ℤ) f.det : ℝ) / (q:ℝ)

omit [NeZero q] in
theorem PhaseData.amplitude_nonneg (f : PhaseData q) : 0 ≤ f.amplitude := by
  unfold amplitude
  positivity

private theorem PhaseData.hom_bound (f : PhaseData q)
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (htwo : IsUnit (2 : ZMod q)) (r : (ZMod q)ˣ) :
    ‖f.hom r‖ ≤ f.amplitude := by
  apply le_of_sq_le_sq _ f.amplitude_nonneg
  rw [amplitude, div_pow, Real.sq_sqrt (by positivity)]
  exact norm_complete_sq_le_gcd q f.A f.B f.C r 0 0 hf r.isUnit htwo

theorem norm_pairWeight_le (f g : PhaseData q)
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (hg : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1)
    (htwo : IsUnit (2 : ZMod q)) (u r : (ZMod q)ˣ) :
    ‖pairWeight f g u r‖ ≤ f.amplitude * g.amplitude := by
  rw [pairWeight, norm_mul, norm_star]
  exact mul_le_mul (f.hom_bound hf htwo _) (g.hom_bound hg htwo _)
    (norm_nonneg _) f.amplitude_nonneg

/-- For q=q₀=p odd prime, any four frequencies and any unit multiplier.
When the determinants are units this gives |S|⁴ ≤ 12/p⁵. -/
private theorem paired_prime_nondegenerate [Fact q.Prime] (f g : PhaseData q)
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (hg : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1)
    (htwo : IsUnit (2 : ZMod q)) (u : (ZMod q)ˣ) (a : ZMod q) (ha : a ≠ 0 ∨ (f.det = g.det ∧ g.dual ≠ f.dual)) :
    (q:ℝ)^5 * ‖paired f g u a‖^4 ≤
      12 * (Int.gcd (q:ℤ) f.det : ℝ)^2 * (Int.gcd (q:ℤ) g.det : ℝ)^2 := by
  by_cases hz : paired f g u a = 0
  · rw [hz, norm_zero, zero_pow (by decide : 4 ≠ 0), mul_zero]
    positivity
  obtain ⟨b,hb,hdual⟩ := paired_reduction f g u a htwo hz
  have he : paired f g u a = primeWeightedSum (pairWeight f g u) a b := hb
  have Haux := fun {x y : ZMod q} (hx : x ≠ 0) =>
    primeWeightedSum_pointwise_fourth_le (pairWeight f g u)
      (f.amplitude * g.amplitude) (mul_nonneg f.amplitude_nonneg g.amplitude_nonneg)
      (norm_pairWeight_le f g hf hg htwo u) (pairWeight_mul_sq f g u) (b := y) hx
  have H : ((q:ℝ)-1) * ‖paired f g u a‖^4 ≤
      6 * (q:ℝ)^4 * (f.amplitude * g.amplitude)^4 := by
    rw [he]
    rcases ha with hn | ⟨hd,hne⟩
    · exact Haux hn
    have hn : b ≠ 0 := by
      intro hz'
      have ht := hdual hd
      rw [hz', mul_zero] at ht
      exact hne (sub_eq_zero.mp ht.symm)
    have hswap : primeWeightedSum (pairWeight f g u) a b =
        primeWeightedSum (pairWeight f g u) b a := by
      unfold primeWeightedSum
      refine Fintype.sum_equiv (Equiv.inv (ZMod q)ˣ) _ _ ?_
      intro x
      have hw : pairWeight f g u x⁻¹ = pairWeight f g u x := by
        simpa only [sq, ← mul_assoc, mul_inv_cancel, one_mul] using pairWeight_mul_sq f g u x x⁻¹
      simp only [Equiv.inv_apply, inv_inv, hw, add_comm]
    rw [hswap]
    exact Haux hn
  have hq : (2:ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).two_le
  have hp : (0:ℝ) < q := by linarith
  have hratio : (q:ℝ) ≤ 2 * ((q:ℝ) - 1) := by linarith
  have hs (x : PhaseData q) :
      x.amplitude ^ 4 = (Int.gcd (q:ℤ) x.det : ℝ)^2 / (q:ℝ)^4 := by
    rw [PhaseData.amplitude, div_pow, show (4:ℕ) = 2*2 by decide,
      pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)]
  rw [mul_pow (f.amplitude), hs f, hs g] at H
  calc
    _ = (q:ℝ)^4 * (q * ‖paired f g u a‖^4) := by ring
    _ ≤ (q:ℝ)^4 * (2 * (6 * (q:ℝ)^4 *
        (((Int.gcd (q:ℤ) f.det : ℝ)^2 / (q:ℝ)^4) *
          ((Int.gcd (q:ℤ) g.det : ℝ)^2 / (q:ℝ)^4)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_right hratio (by positivity)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left H (by norm_num))
    _ = _ := by field_simp; ring

private theorem paired_prime_fourth_le [Fact q.Prime] (f g : PhaseData q)
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (hg : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1)
    (htwo : IsUnit (2 : ZMod q)) (u : (ZMod q)ˣ) (a : ZMod q) (ha : a ≠ 0) :
    (q:ℝ)^5 * ‖paired f g u a‖^4 ≤
      12 * (Int.gcd (q:ℤ) f.det : ℝ)^2 * (Int.gcd (q:ℤ) g.det : ℝ)^2 :=
  paired_prime_nondegenerate f g hf hg htwo u a (.inl ha)

/-- Unit square invariance makes the amplitude a function of the reduction
modulo p. This uses exactly that principal units are squares at odd p. -/
theorem square_weight_descends {p k : ℕ} [NeZero (p^(k+1))]
    (hp : p.Prime) (hp₂ : p ≠ 2) (h : p ∣ p^(k+1))
    (w : (ZMod (p^(k+1)))ˣ → ℂ) (hs : ∀ x u, w (x*u^2) = w x) :
    ∃ wt : (ZMod p)ˣ → ℂ, ∀ x, wt (ZMod.unitsMap h x) = w x := by
  choose lift hl using ZMod.unitsMap_surjective h
  refine ⟨fun z => w (lift z), ?_⟩
  intro x
  let y := lift (ZMod.unitsMap h x)
  have he : ZMod.unitsMap h (y / x) = 1 := by rw [map_div, show ZMod.unitsMap h y = _ from hl _]; erw [div_self']
  obtain ⟨v,hv⟩ := ZMod.isSquare_of_unitsMap_eq_one hp hp₂ he
  have hy : y = x * v ^ 2 := by rw [sq, ← hv, mul_comm, div_mul_cancel]
  change w y = w x
  rw [hy, hs]

/-- BK unequal shifts at q=q₀=p^(k+1), k positive, p not dividing
the shift difference. The bound retains both determinant gcds. -/
private theorem paired_power_nondegenerate {p k : ℕ} [NeZero (p^(k+1))]
    (hp : p.Prime) (hp₂ : p ≠ 2) (hk : 1 ≤ k)
    (f g : PhaseData (p^(k+1)))
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (hg : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1)
    (htwo : IsUnit (2 : ZMod (p^(k+1)))) (u : (ZMod (p^(k+1)))ˣ)
    (a : ℤ) (ha : (¬ (p:ℤ) ∣ a) ∨ (f.det = g.det ∧
      ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) (g.dual - f.dual) ≠ 0)) :
    ‖paired f g u a‖ ≤ (f.amplitude * g.amplitude) *
      (2 * ((p^(k+1) : ℕ) : ℝ) ^ (3 / 4 : ℝ)) := by
  let M := f.amplitude * g.amplitude
  have hm : 0 ≤ M := mul_nonneg f.amplitude_nonneg g.amplitude_nonneg
  by_cases hz : paired f g u a = 0
  · rw [hz,norm_zero]
    exact mul_nonneg hm (by positivity)
  obtain ⟨b,hb,hdual⟩ := paired_reduction f g u a htwo hz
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
  have hab : ¬ ((p:ℤ) ∣ a ∧ (p:ℤ) ∣ (b.val:ℤ)) := by
    rintro ⟨hpa,hpb⟩
    rcases ha with hna | ⟨hd,hn⟩
    · exact hna hpa
    apply hn
    have hzero : ZMod.castHom h (ZMod p) b = 0 := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
      exact Int.natCast_dvd_natCast.mp hpb
    rw [← hdual hd, map_mul, hzero, mul_zero]
  exact mul_le_mul_of_nonneg_left (norm_weightedKloosterman_le_three_quarters
    hp hp₂ (by omega) h w hw a b.val hab) hm

private theorem paired_odd_power_le {p k : ℕ} [NeZero (p^(k+1))]
    (hp : p.Prime) (hp₂ : p ≠ 2) (hk : 1 ≤ k)
    (f g : PhaseData (p^(k+1)))
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (hg : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1)
    (htwo : IsUnit (2 : ZMod (p^(k+1)))) (u : (ZMod (p^(k+1)))ˣ)
    (a : ℤ) (ha : ¬ (p:ℤ) ∣ a) :
    ‖paired f g u a‖ ≤ (f.amplitude * g.amplitude) *
      (2 * ((p^(k+1) : ℕ) : ℝ) ^ (3 / 4 : ℝ)) :=
  paired_power_nondegenerate hp hp₂ hk f g hf hg htwo u a (.inl ha)

/-- BK (5.30) with distinct outer and inner denominators. -/
def pairedAt {c : ℕ} [NeZero c] (h : q ∣ c) (f g : PhaseData q)
    (u : (ZMod q)ˣ) (a : ℤ) : ℂ :=
  ∑ r : (ZMod c)ˣ, f.sum (ZMod.unitsMap h r * u) *
    star (g.sum (ZMod.unitsMap h r * u)) *
    ZMod.stdAddChar ((a : ZMod c) * (r : ZMod c))

/-- If the weight factors through c/p and p² divides c, the paired sum vanishes
unless p divides the difference of the shifts. This includes p = 2 and requires
no primitivity assumption on the matrices. -/
private theorem pairedAt_eq_zero {c d p : ℕ} [NeZero c] [Fact p.Prime]
    (h : q ∣ c) (hd : q ∣ d) (hc : d * p = c) (hp : p ∣ d)
    (f g : PhaseData q) (u : (ZMod q)ˣ) (a : ℤ) (ha : ¬ (p:ℤ) ∣ a) :
    pairedAt h f g u a = 0 := by
  let w := fun r : (ZMod q)ˣ => f.sum (r*u) * star (g.sum (r*u))
  have he : pairedAt h f g u a = weightedKloosterman q c h w a 0 := by
    simp only [pairedAt, weightedKloosterman, w, Int.cast_zero, zero_mul, add_zero]
  have hnil : c ∣ d^2 := by rw [← hc, sq]; exact Nat.mul_dvd_mul_left d hp
  rw [he, weightedKloosterman_eq_sum_stationary h hd hc hnil]
  apply Finset.sum_eq_zero
  intro r hr
  have hpc : p ∣ c := hc ▸ dvd_mul_left p d
  have hu : IsUnit ((r : ZMod c).cast : ZMod p) := (ZMod.unitsMap hpc r).isUnit
  have ha' : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
  have hh := (Finset.mem_filter.mp hr).2
  rw [Int.cast_zero] at hh
  exact False.elim ((mul_ne_zero ha' (pow_ne_zero 2 hu.ne_zero)) hh)

end Kontorovich.ApollonianLocalGlobal
