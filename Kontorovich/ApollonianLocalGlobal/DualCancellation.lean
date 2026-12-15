module
public import Kontorovich.ApollonianLocalGlobal.Conductor

/-! BK §5.2. Inverting the unit variable gives cancellation from the dual
difference, without dividing by the possibly singular determinant. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem weighted_swap {p c : ℕ} [NeZero c] (h : p ∣ c)
    (w : (ZMod p)ˣ → ℂ) (a b : ℤ) :
    weightedKloosterman p c h w a b =
      weightedKloosterman p c h (fun x => w x⁻¹) b a := by
  unfold weightedKloosterman
  apply Fintype.sum_equiv (Equiv.inv (ZMod c)ˣ)
  intro x
  simp [add_comm]

private theorem dual_gcd_le {q : ℕ} [NeZero q] (b r : ZMod q) (D : ℤ)
    (hd : r * b = (D : ZMod q)) :
    Nat.gcd q b.val ≤ Nat.gcd q D.natAbs := by
  let d := Nat.gcd q b.val
  have hdq : d ∣ q := Nat.gcd_dvd_left _ _
  have hb : (b.val : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_right _ _)
  have he := congrArg (ZMod.castHom hdq (ZMod d)) hd
  rw [map_mul, map_intCast, ← ZMod.natCast_zmod_val b, map_natCast, hb, mul_zero] at he
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (NeZero.pos _))
    (Nat.dvd_gcd hdq (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he.symm)))

theorem paired_dual_fourth {p k : ℕ} [Fact p.Prime]
    (hp₂ : p ≠ 2)
    (f g : PhaseData (p^(k+1)))
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (hg : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1)
    (htwo : IsUnit (2 : ZMod (p^(k+1)))) (u : (ZMod (p^(k+1)))ˣ)
    (a D : ℤ) (heq : f.det = g.det)
    (hD : g.dual - f.dual = (D : ZMod (p^(k+1)))) :
    ‖paired f g u a‖^4 ≤ (f.amplitude * g.amplitude)^4 *
      (16 * ((p^(k+1):ℕ):ℝ)^3 * (Nat.gcd (p^(k+1)) D.natAbs : ℝ)) := by
  have hp := (Fact.out : p.Prime)
  let M := f.amplitude * g.amplitude
  have hm : 0 ≤ M := mul_nonneg f.amplitude_nonneg g.amplitude_nonneg
  by_cases hz : paired f g u a = 0
  · rw [hz,norm_zero, zero_pow (by decide : 4 ≠ 0)]
    positivity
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
  have hs (x v : (ZMod p)ˣ) : w (x*v^2) = w x := by
    obtain ⟨x,rfl⟩ := ZMod.unitsMap_surjective h x
    obtain ⟨v,rfl⟩ := ZMod.unitsMap_surjective h v
    unfold w
    rw [← map_pow, ← map_mul, hwt, hwt, pairWeight_mul_sq]
  rw [mul_pow, weighted_swap]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi (x v : (ZMod p)ˣ) : w ((x*v^2)⁻¹) = w x⁻¹ := by
    rw [mul_inv_rev, mul_comm, ← inv_pow, hs]
  refine (weighted_gcd_fourth hp₂ (fun x => w x⁻¹) (fun x => hw _) hi k h b.val a).trans ?_
  simp only [Int.natAbs_natCast]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (dual_gcd_le b _ D ((hdual heq).trans hD))) (by positivity)

end Kontorovich.ApollonianLocalGlobal
