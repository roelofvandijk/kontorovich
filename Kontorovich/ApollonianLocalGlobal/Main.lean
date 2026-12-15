module

public import Kontorovich.ApollonianLocalGlobal.ShellTransfer
public import Kontorovich.ApollonianLocalGlobal.SingularSeries
public import Kontorovich.ApollonianLocalGlobal.RateTransfer

public section
namespace Kontorovich.ApollonianLocalGlobal

/-! ## From a dyadic shell to Theorem 1.2 (BK §§3–9)

On [N, 2N) take N = 2^k, T = (2N)^(1/100), Y₁Y₂ = T and M = ⌈XT⌉.
The seed and frame determine the positive factor in shape·T·X² = (81/1000)·2N.
For each label and residue modulo 24, `paper_shells_at` selects the same
two annular lists, weights and cutoffs for the major and minor arcs.

* The finite coordinate series and the real window give a lower bound for
  the major term. The local witnesses must represent the chosen label.
* Möbius truncation costs O(T^δ X²/U) before normalization. Transferring
  the major term also requires an upper bound for nonprimitive pairs (2x,y).
* Parseval bounds the signed remainder using three denominator ranges.
  Below Q₀ the proof uses the tent cutoff and Poisson summation. From Q₀
  to ⌊X/T^ε⌋ it separates equal bends and large common divisors. From
  ⌊X/T^ε⌋ through M it counts collisions of dual values with the multiplicity
  of each form in the two lists.

`analytic_estimate_at` gives the four error bounds for the chosen rate.
The label sets may overlap, but `label_cover` puts every admissible integer
in at least one of them. The effective version of Theorem 1.2 uses
`exists_explicit_counting_approx` to fix the exponent independently of the seed. -/

/-- The arithmetic reduction with all four estimates explicit. It is independent
of the construction of the analytic estimates. All labels share one exponent and constant. -/
theorem exception_count_of_label_estimates (s : Seed) (η : ℝ)
    (bounds :
      ∃ (F : Fin 4 → Family) (C : ℝ), 0 < η ∧ η < 1 ∧ 0 < C ∧
        ∀ (j : Fin 4) (N : ℕ), 1 ≤ N →
          let W := selectWindow (F j)
          let A := candidates (labelBends s j) N
          let B := C * (N : ℝ) ^ (1 - η)
          (∑ n ∈ A, max 0 (2 - major s (W n) exactWeight n)) ≤ B ∧
          (∑ n ∈ A, |count s (W n) exactWeight n -
            count s (W n) (truncatedWeight (W n)) n|) ≤ B ∧
          (∑ n ∈ A, |major s (W n) exactWeight n -
            major s (W n) (truncatedWeight (W n)) n|) ≤ B ∧
          (∑ n ∈ A, minor s (W n) n ^ 2) ≤ B) :
    ∃ C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ((exceptions (bends s) N).card : ℝ) ≤ C * (N : ℝ) ^ (1 - η) := by
  obtain ⟨F, C, hη, hη', hC, h⟩ := bounds
  refine ⟨16*C, hη, hη', by positivity, ?_⟩
  intro N hN
  refine (count_le_label_losses s N (fun j => selectWindow (F j))).trans ?_
  calc
    _ ≤ ∑ _j : Fin 4, 4 * (C * (N : ℝ) ^ (1 - η)) := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨hm, ht, hu, he⟩ := h j N hN
      simp only [loss, Finset.sum_add_distrib]
      exact (add_le_add (add_le_add (add_le_add hm ht) hu) he).trans_eq (by ring)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]; ring


open AddCircle

/-- The five counting estimates determine a rational margin and hence an exponent
before the choice of seed. `BKCountingInputs.hasApprox` gives the margin existentially. -/
theorem exists_rate_data : ∃ g : ℚ, Nonempty (BKRateData g) := by
  obtain ⟨b⟩ := bk_counting_inputs
  obtain ⟨e⟩ := b.hasApprox
  exact ⟨e.margin, e.rates⟩

/-- The selected ensembles before discarding the separate range estimates.
The threshold works for all four labels and all residues modulo 24. -/
theorem paper_shells_at (s : Seed) {g : ℚ} (rates : BKRateData g) :
    let η := (effectiveSaving g : ℝ)
    0 < η ∧ η < 1 ∧ ∃ k₀ : ℕ, ∀ j k r, k₀ ≤ k → Nonempty (PaperShell s j k r η rates.δ) := by
  apply shell_family_of_regular_counts s rates
  intro A d D κ ν
  let _ := rates.prob
  choose shape mass cutoff hc hm hp windows using
    shell_window_data s A d D κ ν rates.lo rates.hi rates.fixed rates.moving
      rates.radii rates.support
  intro C₃ Y₃ hC₃ hY₃ D₁ φ hφ hiv hpos hnorm heig Θ Cₘ hΘ hΘ' hCₘ gm
    C₄ θ₄ Y₄ hC₄ hθ₄ hθ₄' hY₄ g4 C₆ B₆ θ₆ Y₆ hC₆ hB₆ hθ₆ hθ₆' hY₆ g6
    J₆ θ₇ R₇ hJ₆ hθ₇ hθ₇' hR₇ g7 L₇ μ hμ M₅ D₅ ρ₀ hD₅ hρ₀ hρ₀'
  obtain ⟨Ymin,r₅,ε₅,hmin,hr₅,hr₅',hε₅,he₅,ht₅,hr₅₀,rest⟩ :=
    shell_scale_selection s d rates.lo rates.hi g rates.pos rates.margin shape mass cutoff hc hm hp C₃ Y₃ hC₃ hY₃
      Θ Cₘ hΘ hΘ' hCₘ gm C₄ θ₄ Y₄ hC₄ hθ₄ hθ₄' hY₄ g4 C₆ B₆ θ₆ Y₆ hC₆ hB₆ hθ₆ hθ₆' hY₆ g6
      J₆ θ₇ R₇ hJ₆ hθ₇ hθ₇' hR₇ g7 μ D₅ ρ₀ hD₅ hρ₀ hρ₀'
  refine ⟨Ymin,r₅,ε₅,hmin,hr₅,hr₅',hε₅,he₅,ht₅,hr₅₀,?_⟩
  intro err c θ B₀ T₀ hc₀ hθ hθ' hb₀ ht₀ gt
  obtain ⟨J,p,K₉,ε,hε,hη,hη',hthreshold⟩ := rest c θ B₀ T₀ hc₀ hθ hθ' hb₀ ht₀ gt
  refine ⟨J,p,K₉,ε,hε,hη,hη',?_⟩
  intro C A₈ Z₈ D₈ hC hA₈ hZ₈ hD₈ A₉ B₉ C₉ Z₉ ha₉ hb₉ hc₉ hz₉
  obtain ⟨k₀,h⟩ := hthreshold C A₈ Z₈ D₈ hC hA₈ hZ₈ hD₈ A₉ B₉ C₉ Z₉ ha₉ hb₉ hc₉ hz₉
  refine ⟨k₀,?_⟩
  intro j k r hk targets N R
  obtain ⟨Y₁,Y₂,σ,scale,hs,X,U,Q,hu,w,hw,δ,hdata⟩ := h j k r hk
  obtain ⟨hy₁,hy₂,hj,hX,htent,hδ,hcut,hU,hMass,hErr,hcoset,hmain,hminor⟩ := hdata
  refine ⟨Y₁,Y₂,σ,scale,hs,X,U,Q,hu,w,hw,δ,hy₁,hy₂,hj,hX,htent,hδ,hcut,hU,hMass,hErr,hcoset,?_,hminor⟩
  obtain ⟨K,hK,hwK,h₁,h₂,hT₀,hprod,hscale,hsector,hgain⟩ := hmain
  refine ⟨K,80000,mass σ*Y₁^d,cutoff σ*Y₁^d*K^6,zero_lt_one.trans_le hK,by norm_num,
    mul_nonneg (hm σ).le (Real.rpow_nonneg (by linarith only [hy₁,hY₃]) _),hwK,?_,hsector,hgain⟩
  intro n hn _ p₀ _ hx hy
  obtain ⟨hlo,hhi⟩ := spin_shell_bounds hn
  exact windows σ T₀ Y₁ Y₂ ((2*N)^(1/100:ℝ)) X N K h₁ h₂ hT₀ (hY₃.trans_le hy₂)
    (by unfold N; positivity) (by linarith only [hX]) (by unfold N; positivity) hK hprod
    hscale n hlo hhi p₀ hx hy

/-- BK §§5–9. Joint estimate on [2^k, 2^(k+1)) for a fixed label and residue
modulo 24. The same constant and exponent work for all labels, residues and k.

H bounds the finite series for every spatial pair, including nonprimitive pairs.
For each pair, ε bounds the sum of absolute coset errors over the shell targets
in (6.6). Only primitive pairs contribute to the separated main term.
The minor-arc bound controls the energy of the truncated representation sum
multiplied by the Fourier series of the minor cutoff.

For the finitely many small shells the list can be empty, with Q = 1 and
multiplier 1. Enlarging the constant covers the resulting shortfall. -/
theorem shell_estimate_at (s : Seed) {g : ℚ} (rates : BKRateData g) :
    let η := (effectiveSaving g : ℝ)
    ∃ (F : Fin 4 → ℕ → Fin 24 → BoxEnsemble) (C : ℝ),
      0 < η ∧ η < 1 ∧ 0 < C ∧ ∀ j k r,
        let E := F j k r
        let W := E.window
        let A := shell (labelBends s j) k r
        let B := C * ((2 : ℝ)^k) ^ (1 - η)
        let K := realKernel W
        W.labels 3 = j ∧ ∃ (hw : W.width ≤ 1) (H ε M : ℝ), 0 ≤ H ∧ E.mass ≤ M ∧
          ε + H * (16 * E.mass) ≤ M ∧ 4 * (E.X : ℝ) * E.Y / E.U * M ≤ B ∧
          (∀ p ∈ E.box, ∀ n ∈ A, |pairSeries s W p n| ≤ H) ∧
          (∀ p ∈ E.box, (∑ n ∈ A, |majorAtPair s W p n -
            pairSeries s W p n * realAtPair s W K p n|) ≤ ε) ∧
          ((∑ n ∈ A, max 0 (2 - coordinateSeries s W n *
            ∑ p ∈ E.primitive, realAtPair s W K p n)) + E.primitive.card * ε ≤ B) ∧
          signalEnergy (minorSignal s W (minorMultiplier W hw)) ≤ B := by
  obtain ⟨hη,hη',k₀,h⟩ := paper_shells_at s rates
  apply shell_family_of_large s (effectiveSaving g : ℝ)
  refine ⟨76,k₀,hη,hη',by norm_num,?_⟩
  intro j k r hk A B
  obtain ⟨P⟩ := h j k r hk
  let N := (2:ℝ)^k
  let R := N^(effectiveSaving g : ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hr : 0 < R := by unfold R; positivity
  have hb : B = 76*N/R := by
    change 76*N^(1-(effectiveSaving g : ℝ)) = 76*N/N^(effectiveSaving g : ℝ)
    rw [Real.rpow_sub hn, Real.rpow_one, mul_div_assoc]
  rw [hb]
  refine ⟨P.E,R,P.δ,P.label,P.hw,hr.le,P.nonneg,P.even,P.localBound,P.cosets,
    P.main,P.error,P.tail,?_⟩
  let Z := minorSignal s P.E.window (minorMultiplier P.E.window P.hw)
  let D := P.ranges
  refine (farey_three_ranges Z D.M P.E.Q D.L D.order D.first D.middle D.last).trans ?_
  refine (add_le_add (add_le_add D.small D.medium) D.large).trans ?_
  change N/(3*R) + N/(3*R) + N/(3*R) ≤ 76*N/R
  rw [show N/(3*R) + N/(3*R) + N/(3*R) = N/R by field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith) hr.le

theorem shell_estimate (s : Seed) :
    ∃ (F : Fin 4 → ℕ → Fin 24 → BoxEnsemble) (η C : ℝ),
      0 < η ∧ η < 1 ∧ 0 < C ∧ ∀ j k r,
        let E := F j k r
        let W := E.window
        let A := shell (labelBends s j) k r
        let B := C * ((2 : ℝ)^k) ^ (1 - η)
        let K := realKernel W
        W.labels 3 = j ∧ ∃ (hw : W.width ≤ 1) (H ε M : ℝ), 0 ≤ H ∧ E.mass ≤ M ∧
          ε + H * (16 * E.mass) ≤ M ∧ 4 * (E.X : ℝ) * E.Y / E.U * M ≤ B ∧
          (∀ p ∈ E.box, ∀ n ∈ A, |pairSeries s W p n| ≤ H) ∧
          (∀ p ∈ E.box, (∑ n ∈ A, |majorAtPair s W p n -
            pairSeries s W p n * realAtPair s W K p n|) ≤ ε) ∧
          ((∑ n ∈ A, max 0 (2 - coordinateSeries s W n *
            ∑ p ∈ E.primitive, realAtPair s W K p n)) + E.primitive.card * ε ≤ B) ∧
          signalEnergy (minorSignal s W (minorMultiplier W hw)) ≤ B := by
  obtain ⟨g, ⟨rates⟩⟩ := exists_rate_data
  obtain ⟨F,C,h⟩ := shell_estimate_at s rates
  exact ⟨F,effectiveSaving g,C,h⟩

/-- BK §3. The four global estimates use a common family of weights and one exponent. -/
theorem analytic_estimate_at (s : Seed) {g : ℚ} (rates : BKRateData g) :
    let η := (effectiveSaving g : ℝ)
    ∃ (F : Fin 4 → Family) (C : ℝ), 0 < η ∧ η < 1 ∧ 0 < C ∧
      ∀ (j : Fin 4) (N : ℕ), 1 ≤ N →
        let W := selectWindow (F j)
        let A := candidates (labelBends s j) N
        let B := C * (N : ℝ) ^ (1 - η)
        (∑ n ∈ A, max 0 (2 - major s (W n) exactWeight n)) ≤ B ∧
        (∑ n ∈ A, |count s (W n) exactWeight n -
          count s (W n) (truncatedWeight (W n)) n|) ≤ B ∧
        (∑ n ∈ A, |major s (W n) exactWeight n -
          major s (W n) (truncatedWeight (W n)) n|) ≤ B ∧
        (∑ n ∈ A, minor s (W n) n ^ 2) ≤ B := by
  let η := (effectiveSaving g : ℝ)
  obtain ⟨F, C, hη, hη', hC, h⟩ := shell_estimate_at s rates
  refine analytic_estimate_of_shells s (fun j k r => (F j k r).window)
    η C hη hη' hC ?_
  intro j k r
  let E := F j k r
  let A := shell (labelBends s j) k r
  let B := C * ((2:ℝ)^k) ^ (1-η)
  let K := realKernel E.window
  obtain ⟨_, hw, H, ε, M, hH, hm, hM, hB, hρ, hd, hmain, he⟩ := h j k r
  have cmp := E.compare s A K (realKernel_nonneg E.window)
    (fun v => sum_realKernel_le E.window hw v A)
    (pairSeries s E.window) H ε B hH hρ hd (by
      simp_rw [E.separate_main s K]
      exact hmain)
  obtain ⟨hc, ht⟩ := E.transfers s A M B hm (fun p hp => (cmp.2 p hp).trans hM) hB
  exact ⟨cmp.1, hc, ht, (minor_square_bound s E.window hw A).trans he⟩

theorem analytic_estimate (s : Seed) :
    ∃ (F : Fin 4 → Family) (η C : ℝ), 0 < η ∧ η < 1 ∧ 0 < C ∧
      ∀ (j : Fin 4) (N : ℕ), 1 ≤ N →
        let W := selectWindow (F j)
        let A := candidates (labelBends s j) N
        let B := C * (N : ℝ) ^ (1 - η)
        (∑ n ∈ A, max 0 (2 - major s (W n) exactWeight n)) ≤ B ∧
        (∑ n ∈ A, |count s (W n) exactWeight n -
          count s (W n) (truncatedWeight (W n)) n|) ≤ B ∧
        (∑ n ∈ A, |major s (W n) exactWeight n -
          major s (W n) (truncatedWeight (W n)) n|) ≤ B ∧
        (∑ n ∈ A, minor s (W n) n ^ 2) ≤ B := by
  obtain ⟨g, ⟨rates⟩⟩ := exists_rate_data
  obtain ⟨F,C,h⟩ := analytic_estimate_at s rates
  exact ⟨F,effectiveSaving g,C,h⟩

/-- With the counting margins supplied, the same executable rational power
works for every primitive integral seed. -/
theorem exception_count_effective {g : ℚ} (rates : BKRateData g) (s : Seed) :
    let η := (effectiveSaving g : ℝ)
    ∃ C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ((exceptions (bends s) N).card : ℝ) ≤ C * (N : ℝ) ^ (1 - η) :=
  exception_count_of_label_estimates s _ (analytic_estimate_at s rates)

/-- BK density one in the integral Descartes orbit model.
`exists_rate_data` supplies the common rate for the four estimates. -/
theorem exception_count_power_saving (s : Seed) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ((exceptions (bends s) N).card : ℝ) ≤ C * (N : ℝ) ^ (1 - η) :=
  by
    obtain ⟨g, ⟨rates⟩⟩ := exists_rate_data
    exact ⟨effectiveSaving g, exception_count_effective rates s⟩

end Kontorovich.ApollonianLocalGlobal
