module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sullivan (1984), §§2 and 5. Integral comparison for parabolic translates. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set

def psL2CuspProfile (s t : ℝ) : ℝ := (1 + t ^ 2) ^ (-s)

private theorem ps_l2_profile_nonneg (s t : ℝ) : 0 ≤ psL2CuspProfile s t :=
  Real.rpow_nonneg (by positivity) _

private theorem ps_l2_profile_antitone {s : ℝ} (hs : 0 ≤ s) :
    AntitoneOn (psL2CuspProfile s) (Ici 0) := by
  intro x hx y _ hxy
  unfold psL2CuspProfile
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add le_rfl (pow_le_pow_left₀ (mem_Ici.mp hx) hxy 2)) (neg_nonpos.mpr hs)

private theorem ps_l2_profile_integrable {s : ℝ} (hs : 1 / 2 < s) :
    IntegrableOn (psL2CuspProfile s) (Ioi 0) := by
  have hc : Continuous (psL2CuspProfile s) := by
    unfold psL2CuspProfile
    refine Continuous.rpow_const (by fun_prop) (fun _ => Or.inl (by positivity))
  have hsmall : IntegrableOn (psL2CuspProfile s) (Ioc 0 1) := hc.integrableOn_Ioc
  have htail : IntegrableOn (psL2CuspProfile s) (Ioi 1) := by
    have hpow : IntegrableOn (fun t : ℝ => t ^ (-2 * s)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hpow.mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : (0 : ℝ) < t := zero_lt_one.trans ht
    calc
      ‖psL2CuspProfile s t‖ = psL2CuspProfile s t :=
        Real.norm_of_nonneg (ps_l2_profile_nonneg s t)
      _ ≤ (t ^ 2) ^ (-s) := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hp)
        (by linarith) (by linarith)
      _ = t ^ (-2 * s) := by
        rw [← Real.rpow_natCast_mul hp.le]
        norm_num
  have hu : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · linarith
    · intro ht
      by_cases h : t ≤ 1
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (lt_of_not_ge h)
  rw [← hu]
  exact hsmall.union htail

/-- Sullivan's rank-one orbit sum is bounded by a constant times height. -/
theorem ps_l2_rank_one_series {s : ℝ} (hs : 1 / 2 < s) :
    ∃ B : ℝ, 0 < B ∧ ∀ {y a : ℝ}, 1 ≤ y → a ∈ Icc 0 1 →
      Summable (fun n : ℤ => psL2CuspProfile s |((n : ℝ) + a) / y|) ∧
      (∑' n : ℤ, psL2CuspProfile s |((n : ℝ) + a) / y|) ≤ B * y := by
  let f := psL2CuspProfile s
  let I := ∫ t : ℝ in Ioi 0, f t
  have hI : 0 ≤ I := integral_nonneg (ps_l2_profile_nonneg s)
  refine ⟨2 * (1 + I), by positivity, ?_⟩
  intro y a hy ha
  have hy' : 0 < y := zero_lt_one.trans_le hy
  have hi := inv_pos.mpr hy'
  let g (t : ℝ) := f (y⁻¹ * t)
  have hf : AntitoneOn f (Ici 0) := ps_l2_profile_antitone (by linarith)
  have hg : AntitoneOn g (Ici 0) := fun x hx t ht hxt =>
    hf (mul_nonneg hi.le hx) (mul_nonneg hi.le ht) (mul_le_mul_of_nonneg_left hxt hi.le)
  have hint : IntegrableOn g (Ioi 0) := by
    simpa only [g] using (integrableOn_Ioi_comp_mul_left_iff f 0 hi).2
      (by simpa only [mul_zero] using ps_l2_profile_integrable hs)
  have hsum := hg.summable_of_integrableOn_Ioi_zero hint (fun t _ => ps_l2_profile_nonneg _ _)
  have hbs := hg.tsum_le_integral hint (fun t _ => ps_l2_profile_nonneg _ _)
  have hscale : (∫ t in Ioi 0, g t) = y * I := by
    simpa only [g, I, mul_zero, inv_inv, smul_eq_mul] using integral_comp_mul_left_Ioi f 0 hi
  have hg0 : g 0 = 1 := by simp [g, f, psL2CuspProfile]
  rw [hscale, hg0] at hbs
  let F (n : ℤ) := f |((n : ℝ) + a) / y|
  have hF (n : ℤ) : 0 ≤ F n := ps_l2_profile_nonneg _ _
  have hplus (n : ℕ) : F n ≤ g n := by
    apply hf (mul_nonneg hi.le (Nat.cast_nonneg _)) (abs_nonneg _)
    rw [Int.cast_natCast, mul_comm, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right (by linarith [ha.1]) hy'.le).trans (le_abs_self _)
  have hminus (n : ℕ) : F (-(n + 1 : ℤ)) ≤ g n := by
    apply hf (mul_nonneg hi.le (Nat.cast_nonneg _)) (abs_nonneg _)
    push_cast
    rw [mul_comm, ← div_eq_mul_inv]
    have hn : (n : ℝ) ≤ -(-(n + 1) + a) := by linarith [ha.2]
    have hdiv : (n : ℝ) / y ≤ -((-(n + 1) + a) / y) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hn hy'.le
    exact hdiv.trans (neg_le_abs _)
  have hpos := Summable.of_nonneg_of_le (fun n : ℕ => hF n) hplus hsum
  have hneg := Summable.of_nonneg_of_le (fun n : ℕ => hF (-(n + 1 : ℤ))) hminus hsum
  refine ⟨hpos.of_nat_of_neg_add_one hneg, ?_⟩
  change (∑' n : ℤ, F n) ≤ 2 * (1 + I) * y
  rw [tsum_of_nat_of_neg_add_one hpos hneg]
  have hp := hpos.tsum_le_tsum hplus hsum
  have hn := hneg.tsum_le_tsum hminus hsum
  nlinarith

def psL2CuspPlane (s x t : ℝ) : ℝ := (1 + x ^ 2 + t ^ 2) ^ (-s)

private theorem ps_l2_profile_pair {s : ℝ} (hs : 0 ≤ s) (x t : ℝ) :
    psL2CuspPlane s x t ≤ psL2CuspProfile (s / 2) |x| * psL2CuspProfile (s / 2) |t| := by
  have h : (1 + x ^ 2) * (1 + t ^ 2) ≤ (1 + x ^ 2 + t ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (x ^ 2), sq_nonneg (t ^ 2), mul_nonneg (sq_nonneg x) (sq_nonneg t)]
  unfold psL2CuspPlane psL2CuspProfile
  rw [sq_abs, sq_abs]
  calc
    _ = ((1 + x ^ 2 + t ^ 2) ^ 2) ^ (-(s / 2)) := by
      rw [← Real.rpow_natCast_mul (by positivity)]
      congr 1
      push_cast
      ring
    _ ≤ ((1 + x ^ 2) * (1 + t ^ 2)) ^ (-(s / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)
    _ = _ := Real.mul_rpow (by positivity) (by positivity)

/-- Sullivan's rank-two orbit sum is bounded by a constant times height squared. -/
theorem ps_l2_rank_two_series {s : ℝ} (hs : 1 < s) :
    ∃ B : ℝ, 0 < B ∧ ∀ {y a b : ℝ}, 1 ≤ y → a ∈ Icc 0 1 → b ∈ Icc 0 1 →
      Summable (fun n : ℤ × ℤ => psL2CuspPlane s (((n.1 : ℝ) + a) / y) (((n.2 : ℝ) + b) / y)) ∧
      (∑' n : ℤ × ℤ, psL2CuspPlane s (((n.1 : ℝ) + a) / y) (((n.2 : ℝ) + b) / y)) ≤ B * y ^ 2 := by
  obtain ⟨B, hB, h⟩ := ps_l2_rank_one_series (s := s / 2) (by linarith)
  refine ⟨B ^ 2, sq_pos_of_pos hB, ?_⟩
  intro y a b hy ha hb
  let F (d : ℝ) (n : ℤ) := psL2CuspProfile (s / 2) |((n : ℝ) + d) / y|
  let G (n : ℤ × ℤ) := psL2CuspPlane s (((n.1 : ℝ) + a) / y) (((n.2 : ℝ) + b) / y)
  obtain ⟨haF, haSum⟩ := h hy ha
  obtain ⟨hbF, hbSum⟩ := h hy hb
  have hF (d : ℝ) (n : ℤ) : 0 ≤ F d n := ps_l2_profile_nonneg _ _
  have hprod : Summable (fun n : ℤ × ℤ => F a n.1 * F b n.2) :=
    (summable_prod_of_nonneg (fun n => mul_nonneg (hF a n.1) (hF b n.2))).2
      ⟨fun n => hbF.mul_left (F a n), by
        simp_rw [tsum_mul_left]
        exact haF.mul_right _⟩
  have hle (n : ℤ × ℤ) : G n ≤ F a n.1 * F b n.2 :=
    ps_l2_profile_pair (le_of_lt (zero_lt_one.trans hs)) _ _
  have hG : Summable G :=
    Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (by positivity) _) hle hprod
  refine ⟨hG, (hG.tsum_le_tsum hle hprod).trans ?_⟩
  rw [hprod.tsum_prod]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]
  calc
    _ ≤ (B * y) * (B * y) :=
      mul_le_mul haSum hbSum (tsum_nonneg (hF b)) (mul_nonneg hB.le (by linarith))
    _ = _ := by ring

/-- The Poisson term at height `y` with squared horizontal separation `T`. -/
@[expose] def psL2CuspTerm (s y T : ℝ) : ℝ := (y / (T + y ^ 2)) ^ s

private theorem ps_l2_cusp_term_factor (s : ℝ) {y T : ℝ} (hy : 0 < y) (hT : 0 ≤ T) :
    psL2CuspTerm s y T = y ^ (-s) * (1 + T / y ^ 2) ^ (-s) := by
  have hD : 0 < T + y ^ 2 := by positivity
  have hB : 0 < 1 + T / y ^ 2 := by positivity
  have hr : y / (T + y ^ 2) = y⁻¹ * (1 + T / y ^ 2)⁻¹ := by
    field_simp [hy.ne', hD.ne', hB.ne']
    exact add_comm _ _
  rw [psL2CuspTerm, hr, Real.mul_rpow (inv_nonneg.mpr hy.le) (inv_nonneg.mpr hB.le),
    ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_neg_eq_inv_rpow]

private theorem ps_l2_cusp_term_series {ι : Type*} {s y B r : ℝ} (hy : 0 < y)
    {T g : ι → ℝ} (hT : ∀ n, 0 ≤ T n) (hg : Summable g) (hB : (∑' n, g n) ≤ B * y ^ r)
    (hdom : ∀ n, psL2CuspTerm s y (T n) ≤ y ^ (-s) * g n) :
    Summable (fun n => psL2CuspTerm s y (T n)) ∧
      (∑' n, psL2CuspTerm s y (T n)) ≤ B * y ^ (r - s) := by
  have hmul := hg.mul_left (y ^ (-s))
  have hsum := Summable.of_nonneg_of_le (fun n => by
      have h := hT n
      exact Real.rpow_nonneg (by positivity) _) hdom hmul
  refine ⟨hsum, (hsum.tsum_le_tsum hdom hmul).trans ?_⟩
  rw [tsum_mul_left]
  calc
    _ ≤ y ^ (-s) * (B * y ^ r) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by
      rw [sub_eq_add_neg, Real.rpow_add hy]
      ring

theorem ps_l2_rank_one_poisson_series {s : ℝ} (hs : 1 / 2 < s) :
    ∃ B : ℝ, 0 < B ∧ ∀ {y a d : ℝ}, 1 ≤ y → a ∈ Icc 0 1 →
      Summable (fun n : ℤ => psL2CuspTerm s y (((n : ℝ) + a) ^ 2 + d ^ 2)) ∧
      (∑' n : ℤ, psL2CuspTerm s y (((n : ℝ) + a) ^ 2 + d ^ 2)) ≤ B * y ^ (1 - s) := by
  obtain ⟨B, hB, h⟩ := ps_l2_rank_one_series hs
  refine ⟨B, hB, ?_⟩
  intro y a d hy ha
  have hy' : 0 < y := zero_lt_one.trans_le hy
  obtain ⟨hg, hsum⟩ := h hy ha
  have hbound : (∑' n : ℤ, psL2CuspProfile s |((n : ℝ) + a) / y|) ≤ B * y ^ (1 : ℝ) := by
    simpa only [Real.rpow_one] using hsum
  refine ps_l2_cusp_term_series hy' (fun _ => by positivity) hg hbound (fun n => ?_)
  rw [ps_l2_cusp_term_factor _ hy' (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold psL2CuspProfile
  rw [sq_abs, div_pow]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (sq_nonneg d)) (sq_nonneg y))

theorem ps_l2_rank_two_poisson_series {s : ℝ} (hs : 1 < s) :
    ∃ B : ℝ, 0 < B ∧ ∀ {y a b : ℝ}, 1 ≤ y → a ∈ Icc 0 1 → b ∈ Icc 0 1 →
      Summable (fun n : ℤ × ℤ => psL2CuspTerm s y (((n.1 : ℝ) + a) ^ 2 + ((n.2 : ℝ) + b) ^ 2)) ∧
      (∑' n : ℤ × ℤ, psL2CuspTerm s y (((n.1 : ℝ) + a) ^ 2 + ((n.2 : ℝ) + b) ^ 2)) ≤
        B * y ^ (2 - s) := by
  obtain ⟨B, hB, h⟩ := ps_l2_rank_two_series hs
  refine ⟨B, hB, ?_⟩
  intro y a b hy ha hb
  have hy' : 0 < y := zero_lt_one.trans_le hy
  obtain ⟨hg, hsum⟩ := h hy ha hb
  have hbound :
      (∑' n : ℤ × ℤ, psL2CuspPlane s (((n.1 : ℝ) + a) / y) (((n.2 : ℝ) + b) / y)) ≤
        B * y ^ (2 : ℝ) := by
    simpa only [Real.rpow_two] using hsum
  refine ps_l2_cusp_term_series hy' (fun _ => by positivity) hg hbound (fun n => ?_)
  rw [ps_l2_cusp_term_factor _ hy' (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold psL2CuspPlane
  rw [div_pow, div_pow, add_div]
  exact le_of_eq (by congr 1; ring)

end Kontorovich.ApollonianLocalGlobal
