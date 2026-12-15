module

public import Kontorovich.ApollonianLocalGlobal.Main
public import Kontorovich.ApollonianLocalGlobal.EffectiveBisector
import Kontorovich.ApollonianLocalGlobal.PackingExample

/-! Estimates for the family used in BK Theorem 1.2. Write N = 2^k for the left
endpoint of the shell and R = N^η for the saving, with η = `explicitEta`.
For each label and residue modulo 24 the normalized representation sums use
one choice of weights and cutoffs, independent of the range and the target n. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Classical

theorem paper_shell_exists (s : Seed) :
    ∃ A : BisectorCartan, ∃ k₀ : ℕ, ∀ j k r, k₀ ≤ k →
      Nonempty (PaperShell s j k r (explicitEta : ℝ)
        (bisectorCriticalExponent (bkAppendixH3Subgroup 1) A)) := by
  obtain ⟨b,e,he⟩ := exists_explicit_counting_approx
  obtain ⟨rates,hd⟩ := e.rates_with_dimension
  refine ⟨b.A, ?_⟩
  rw [← he, e.exponent_eq, ← b.dim, ← hd]
  exact (paper_shells_at s rates).2.2

def shellThreshold (s : Seed) : ℕ := (paper_shell_exists s).choose_spec.choose

def selectedShell (s : Seed) (j : Fin 4) (k : ℕ) (r : Fin 24)
    (hk : shellThreshold s ≤ k) : PaperShell s j k r (explicitEta : ℝ)
      (bisectorCriticalExponent (bkAppendixH3Subgroup 1) (paper_shell_exists s).choose) :=
  Classical.choice ((paper_shell_exists s).choose_spec.choose_spec j k r hk)

variable (s : Seed) (j : Fin 4) (k : ℕ) (r : Fin 24) (hk : shellThreshold s ≤ k)

/-- BK Theorem 7.3. The tent multiplier handles (3.22) and (3.23) together. -/
theorem theorem_7_3 :
    let P := selectedShell s j k r hk
    let W := P.E.window
    let Z := minorSignal s W (minorMultiplier W P.hw)
    let N := (2:ℝ)^k
    (∑ q ∈ Ico 1 W.Q, arcEnergy Z P.ranges.M q) ≤ N/(3*N^(explicitEta:ℝ)) := by
  exact (selectedShell s j k r hk).ranges.small

/-- BK Theorem 8.5. Sum all intermediate blocks up to the second cutoff L. -/
theorem theorem_8_5 :
    let P := selectedShell s j k r hk
    let W := P.E.window
    let Z := minorSignal s W (minorMultiplier W P.hw)
    let N := (2:ℝ)^k
    (∑ q ∈ Ico W.Q P.ranges.L, arcEnergy Z P.ranges.M q) ≤ N/(3*N^(explicitEta:ℝ)) := by
  exact (selectedShell s j k r hk).ranges.medium

/-- BK Theorem 9.5. The final block includes the Farey order M. -/
theorem theorem_9_5 :
    let P := selectedShell s j k r hk
    let W := P.E.window
    let Z := minorSignal s W (minorMultiplier W P.hw)
    let N := (2:ℝ)^k
    (∑ q ∈ Ico P.ranges.L (P.ranges.M+1), arcEnergy Z P.ranges.M q) ≤
      N/(3*N^(explicitEta:ℝ)) := by
  exact (selectedShell s j k r hk).ranges.large

/-- BK Lemma 5.2. For 1 ≤ q ≤ Q, where Q is the bend bound, each residue class
contains at most 64 A₁ A₂ / q^α pairs of indices. The same α > 0 works throughout
this range. -/
theorem lemma_5_2 :
    let D := selectedShell s j k r hk
    D.T ≤ (D.Q:ℝ) ∧ (D.P.I.card:ℝ) ≤ D.A₁ ∧ (D.P.J.card:ℝ) ≤ D.A₂ ∧
    0 < D.α ∧ ∀ q : ℕ, 1 ≤ q → q ≤ D.Q → ∀ b : ℤ,
      (((D.P.indices s (D.σ 0) D.T).filter fun z =>
        (q:ℤ) ∣ orbit s.bend (D.P.right z.2 ++ D.P.left z.1) (D.σ 0) - b).card:ℝ) ≤
        64*D.A₁*D.A₂/(q:ℝ)^D.α := by
  intro D
  obtain ⟨_,_,_,_,h₁,h₂,_,hQ⟩ := D.realization
  exact ⟨hQ,h₁,h₂,D.pos,D.count⟩

/-- BK Lemma 5.1. Count the annulus Y ≤ ‖g‖² < 2Y modulo sign. The subgroup S
contains the congruence kernel and −I, so coset membership is independent of
the lift. The two-sided estimate is uniform in the level, S and the representative. -/
theorem lemma_5_1 :
    ∃ A : BisectorCartan, ∃ Ymin C ε : ℝ, 0 < ε ∧
    let d := bisectorCriticalExponent (bkAppendixH3Subgroup 1) A
    1 < d ∧ d < 2 ∧
    ∀ Y : ℝ, Ymin ≤ Y → ∀ L : SpinList Y,
    ∀ (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup),
      (spinProject q).ker ≤ S → spinMinus ∈ S → 1 ≤ S.index →
      |((L.indices.filter fun i => a⁻¹ * L.lift i ∈ S).card:ℝ) -
        (L.indices.card:ℝ)/S.index| ≤ C * Y^(d-ε/11) := by
  let seed := PrimitiveIntegralPacking.unitGasket.seed
  exact ⟨(paper_shell_exists seed).choose, (selectedShell seed 0 (shellThreshold seed) 0 le_rfl).annulus⟩

/-- BK Theorem 6.1, (6.7). For a target in the chosen label and residue class
other than the left endpoint N, the finite local density times the real
contribution is at least 2. The coset error is at most 1/R. -/
theorem theorem_6_1 (n : ℕ) (hn : n ∈ shell (labelBends s j) k r) (hne : n ≠ 2^k) :
    let E := (selectedShell s j k r hk).E
    2 - 1 / ((2:ℝ)^k)^(explicitEta:ℝ) ≤ major s E.window exactWeight n := by
  let P := selectedShell s j k r hk
  let E := P.E
  let W := E.window
  let R := ((2:ℝ)^k)^(explicitEta:ℝ)
  let ε := (E.Q:ℝ)^6 * P.δ
  have hh : 0 < R := by unfold R; positivity
  obtain ⟨hs,hi⟩ := P.main n hn
  have hmain : 2 ≤ coordinateSeries s W n *
      ∑ p ∈ E.primitive, realAtPair s W (realKernel W) p n :=
    (hi hne).trans (mul_le_mul_of_nonneg_left (E.real_mass_lower s n) hs)
  have hc := E.compare s {n} (realKernel W) (realKernel_nonneg W)
    (fun v => sum_realKernel_le W P.hw v {n}) (pairSeries s W) R ε (1/R) hh.le
    (by
      intro p hp m hm
      obtain rfl := mem_singleton.mp hm
      exact P.localBound p hp _ hn)
    (by
      intro p hp
      rw [sum_singleton]
      exact coset_discrepancy_le s W p n P.even P.δ P.nonneg (P.cosets p hp n hn))
    (by
      rw [sum_singleton, E.separate_main, max_eq_left (sub_nonpos.mpr hmain), zero_add]
      exact (le_div_iff₀ hh).mpr P.pointError)
  have h := hc.1
  rw [sum_singleton] at h
  exact sub_le_comm.mp ((le_max_right _ _).trans h)

/-- BK Theorem 6.2. Outside at most 152 N/R targets in the open shell,
the truncated major term is at least 1/2. -/
theorem theorem_6_2 :
    let E := (selectedShell s j k r hk).E
    let N := (2:ℝ)^k
    let A := (shell (labelBends s j) k r).erase (2^k)
    ((A.filter fun n => major s E.window (truncatedWeight E.window) n < 1/2).card:ℝ) ≤
      152*N/N^(explicitEta:ℝ) := by
  let P := selectedShell s j k r hk
  let E := P.E
  let W := E.window
  let N := (2:ℝ)^k
  let R := N^(explicitEta:ℝ)
  let A := shell (labelBends s j) k r
  let ε := (A.card:ℝ) * ((E.Q:ℝ)^6 * P.δ)
  have hr : 1 ≤ R := by
    unfold R N
    exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by exact_mod_cast explicitEta_pos.le)
  have hp := P.nonneg
  have hm : 0 ≤ E.mass := by
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
    exact w.nonneg
  have hd : ∀ p ∈ E.box, (∑ n ∈ A, |majorAtPair s W p n -
      pairSeries s W p n * realAtPair s W (realKernel W) p n|) ≤ ε := by
    intro p h
    refine (Finset.sum_le_sum (s := A) (fun n hn =>
      coset_discrepancy_le s W p n P.even P.δ hp (P.cosets p h n hn))).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl
  have cmp := E.compare s A (realKernel W) (realKernel_nonneg W)
    (fun v => sum_realKernel_le W P.hw v A) (pairSeries s W) R ε _
    (zero_le_one.trans hr) P.localBound hd (le_refl _)
  let M := ε + (1 + 16 * R) * E.mass
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hr0 := zero_le_one.trans hr
  have ht := E.transfers s A M (76*N/R)
    (by unfold M; linarith [mul_nonneg hr0 hm])
    (fun p h => (cmp.2 p h).trans (by unfold M; linarith)) P.tail
  let bad := (A.erase (2^k)).filter fun n => major s W (truncatedWeight W) n < 1/2
  let err := fun n => |major s W exactWeight n - major s W (truncatedWeight W) n|
  have h : (bad.card:ℝ) * (1/2) ≤ 76*N/R := by
    calc
      _ = ∑ _n ∈ bad, (1/2:ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ bad, err n := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hm,hlt⟩ := mem_filter.mp hn
        obtain ⟨hne,ha⟩ := mem_erase.mp hm
        have h₁ : 2-1/R ≤ major s W exactWeight n := theorem_6_1 s j k r hk n ha hne
        exact le_trans (by linarith [one_div_le_one_div_of_le zero_lt_one hr] :
          (1:ℝ)/2 ≤ major s W exactWeight n - major s W (truncatedWeight W) n) (le_abs_self _)
      _ ≤ ∑ n ∈ A, err n := sum_le_sum_of_subset_of_nonneg
        ((filter_subset _ _).trans (erase_subset _ _)) (fun _ _ _ => abs_nonneg _)
      _ ≤ _ := ht.2
  change (bad.card:ℝ) ≤ 152*N/R
  calc
    _ = 2 * ((bad.card:ℝ) * (1/2)) := by ring
    _ ≤ 2 * (76*N/R) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

end Kontorovich.ApollonianLocalGlobal
