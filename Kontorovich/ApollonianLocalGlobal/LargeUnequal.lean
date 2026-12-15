module

public import Kontorovich.ApollonianLocalGlobal.MediumCorrelation

/-! BK §9. Sum the unequal-bend estimate for a fixed pair of frames on a
dyadic block of outer moduli, retaining the square of the common bend
divisor and the divisor count of the nonzero shift product. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open Finset
open scoped Classical

/-- The arithmetic weight over any subset of the dyadic block. -/
private theorem large_unequal_weight_sum (a b Q : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) (S : Finset ℕ) (hS : S ⊆ Ico Q (2*Q)) (hQ : 0 < Q) :
    (∑ c ∈ S, mediumWeight a b c) ≤
      2*(Q:ℝ) * (Nat.gcd a b : ℝ)^2 * ((a*b*((a:ℤ)-b).natAbs).divisors.card : ℝ) := by
  have sub : S ⊆ Icc 1 (2*Q) := by
    intro c hc
    obtain ⟨hl,hu⟩ := mem_Ico.mp (hS hc)
    exact mem_Icc.mpr ⟨hQ.trans_le hl,hu.le⟩
  have h := medium_small_common a b (2*Q) (Nat.gcd a b) ha hb hne le_rfl
  push_cast at h
  calc
    _ ≤ ∑ c ∈ Icc 1 (2*Q), mediumWeight a b c :=
      sum_le_sum_of_subset_of_nonneg sub fun c _ _ => medium_weight_nonneg a b c
    _ ≤ _ := h.trans_eq (by ring)

/-- The fixed unequal-bend block bound for the parity pullbacks.
The unit may vary with the outer modulus. All frames and dual frequencies
remain fixed throughout the modulus sum. -/
theorem large_unequal_modulus_sum (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q u : ℕ) (hQ : 0 < Q) (_hu : 0 < u)
      (S : Finset ℕ) (hS : S ⊆ Ico Q (2*Q))
      (s : Seed) (w w' : List (Fin 4)) (σ σ' : Equiv.Perm (Fin 4))
      (a b : ℕ) (_ha : 0 < a) (_hb : 0 < b) (_hne : a ≠ b)
      (_ha' : frame s w σ 0 = (a:ℤ)) (_hb' : frame s w' σ' 0 = (b:ℤ))
      (n m n' m' : ℤ)
      (U : ∀ c : ℕ, (ZMod (minorDenominator c u))ˣ),
      let f := form (frame s w σ)
      let g := form (frame s w' σ')
      (∑ c ∈ S.attach,
        letI : NeZero c.val := ⟨(hQ.trans_le (mem_Ico.mp (hS c.property)).1).ne'⟩
        letI := minorDenominator_neZero c.val u
        let hq : minorDenominator c.val u ∣ c.val :=
          Nat.div_dvd_of_dvd (Nat.gcd_dvd_right (u^2) c.val)
        ‖pairedAt hq (PhaseData.ofMinor u f.a (f.b/2) f.c (n,m))
          (PhaseData.ofMinor u g.a (g.b/2) g.c (n',m')) (U c.val) ((b:ℤ)-a)‖) ≤
        K * (2*(Q:ℝ))^ε * (u:ℝ)^4 * (2*(Q:ℝ)) * (Nat.gcd a b : ℝ)^2 *
          ((a*b*((a:ℤ)-b).natAbs).divisors.card : ℝ) / (Q:ℝ)^(5/4:ℝ) := by
  obtain ⟨K,hK,H⟩ := medium_frame_paired ε hε
  refine ⟨K,hK,?_⟩
  intro Q u hQ hu S hS s w w' σ σ' a b ha hb hne ha' hb' n m n' m' U f g
  let L : ℝ := K * (2*(Q:ℝ))^ε * (u:ℝ)^4 / (Q:ℝ)^(5/4:ℝ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  calc
    _ ≤ ∑ c ∈ S.attach, L * mediumWeight a b c.val := by
      refine sum_le_sum fun c _ => ?_
      obtain ⟨hcQ,hc₂⟩ := mem_Ico.mp (hS c.property)
      have : NeZero c.val := ⟨(hQ.trans_le hcQ).ne'⟩
      let q := minorDenominator c.val u
      have : NeZero q := minorDenominator_neZero c.val u
      have hq : q ∣ c.val := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right (u^2) c.val)
      have hbound := H s w w' σ σ' q c.val hq (U c.val) u (n,m) (n',m') a b ha' hb'
      have hcancel : (u^2).gcd c.val * q = c.val := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
      have hratio : (c.val : ℝ) / q = ((u^2).gcd c.val : ℝ) :=
        (div_eq_iff hq0.ne').2 (by exact_mod_cast hcancel.symm)
      have hgcd : ((u^2).gcd c.val : ℝ) ≤ (u : ℝ)^2 := by
        exact_mod_cast Nat.le_of_dvd (pow_pos hu 2) (Nat.gcd_dvd_left (u^2) c.val)
      have hupper : (c.val : ℝ)^ε ≤ (2*(Q:ℝ))^ε :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hc₂.le) hε.le
      have hlower : (Q:ℝ)^(5/4:ℝ) ≤ (c.val:ℝ)^(5/4:ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hcQ) (by norm_num)
      dsimp only at hbound
      refine hbound.trans ?_
      rw [hratio]
      calc
        _ ≤ K * (2*(Q:ℝ))^ε * ((u:ℝ)^2)^2 * mediumWeight a b c.val /
            (Q:ℝ)^(5/4:ℝ) := by
          have hw := medium_weight_nonneg a b c.val
          gcongr
        _ = _ := by dsimp [L]; ring
    _ = L * ∑ c ∈ S, mediumWeight a b c := by
      rw [← mul_sum, sum_attach S (mediumWeight a b)]
    _ ≤ L * (2*(Q:ℝ) * (Nat.gcd a b : ℝ)^2 *
        ((a*b*((a:ℤ)-b).natAbs).divisors.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (large_unequal_weight_sum a b Q ha hb hne S hS hQ) hL
    _ = _ := by dsimp [L]; ring

end Kontorovich.ApollonianLocalGlobal
