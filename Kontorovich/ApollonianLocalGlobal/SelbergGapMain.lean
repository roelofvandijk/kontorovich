module

public import Kontorovich.ApollonianLocalGlobal.SelbergGapSobolevBase
public import Kontorovich.ApollonianLocalGlobal.SelbergGapRellich
import Kontorovich.ApollonianLocalGlobal.SelbergGapData
import Kontorovich.ApollonianLocalGlobal.SelbergModeIntegral
import Kontorovich.ApollonianLocalGlobal.SelbergGapBessel
import Kontorovich.ApollonianLocalGlobal.SelbergModeGreen
import Kontorovich.ApollonianLocalGlobal.SelbergResolvent
import Mathlib.Tactic

/-! Selberg’s 3/16 theorem and the congruence expansion used in Appendix A. -/

@[expose] public section

namespace Kontorovich.ApollonianLocalGlobal

open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped BigOperators Classical ContDiff InnerProductSpace MatrixGroups Pointwise Real Topology

noncomputable section

/-- **Nonzero Fourier–Bessel mode**
Any real-valued `lam`-minimizer `u : SobH N` (`0 < lam < 3/16`, `‖u.1 0‖ = 1`) has a nonzero
`m`-th Fourier mode (`m ≥ 1`) at cusp `∞` (otherwise `Γ(N)`-invariance under `!![1, 0; N, 1]`
forces `u` constant, contradicting mean zero), and testing the Euler–Lagrange equation against
periodized Fourier test functions plus 1D du Bois-Reymond regularity produces a `C²` modified
Bessel solution `f` in `L²(Ioi 1, dt/t)` matching the `m`-th Fourier coefficient of `extendGamma`. -/
theorem exists_bessel_mode_of_minimizer (N : ℕ) [NeZero N] (h4 : 4 ∣ N)
    {lam : ℝ} (_hlam0 : 0 < lam) (hlam1 : lam < 3 / 16)
    (hray : ∀ x : SobH N, (1 + lam) * (⟪x, gramM N x⟫_ℂ).re ≤ ‖x‖ ^ 2)
    {u : SobH N} (hu : ‖u‖ ^ 2 ≤ (1 + lam) * (⟪u, gramM N u⟫_ℂ).re)
    (hu1 : (⟪u, gramM N u⟫_ℂ).re = 1) (hreal : starAmb N u.1 = u.1) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (f : ℝ → ℂ),
      (∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t) ∧
      (∀ t : ℝ, 0 < t → DifferentiableAt ℝ (deriv f) t) ∧
      (∀ t : ℝ, 0 < t → (t : ℂ) ^ 2 * deriv (deriv f) t + (t : ℂ) * deriv f t -
        ((t ^ 2 + (Real.sqrt (1 / 4 - lam)) ^ 2 : ℝ) : ℂ) * f t = 0) ∧
      IntegrableOn (fun t : ℝ => ‖f t‖ ^ 2 / t) (Ioi 1) ∧
      (∃ t : ℝ, 0 < t ∧ f t ≠ 0) ∧
      (∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
        (N : ℂ) * ((Real.sqrt y : ℝ) : ℂ) * f (2 * Real.pi * ((m : ℝ) / N) * y) =
          ∫ x in Ioc (0 : ℝ) N,
            (if hy : 0 < y then extendGamma N (u.1 0) ⟨⟨x, y⟩, hy⟩ else 0) *
              Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / N : ℝ) : ℂ) * (x : ℂ))) := by
  obtain ⟨m, hm, hnonzero⟩ := selberg_positive_mode_of_minimizer h4 u hu1 hreal
    (extendGamma_ae h4 _) (extendGamma_measurable h4 _) (extendGamma_invariant h4 _)
  have ha : 0 < 2 * Real.pi * ((m:ℝ) / N) := by
    have hm' : 0 < m := hm
    have hn : 0 < N := NeZero.pos N
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (div_pos (by exact_mod_cast hm') (by exact_mod_cast hn))
  have hU := selberg_mode_locallyIntegrable h4 u m
  refine ⟨m, hm, selberg_bessel_of_weak_mode ha hlam1 N hU ?_
    (selberg_mode_cusp_integrable h4 u m (inv_pos.mpr ha)) hnonzero⟩
  intro φ hφ hc hs
  exact selbergMode_distribution hU hφ hc hs
    (selbergMode_variation h4 hm hray hu hφ hc hs)

/-- The exponentially decaying Poincaré family. Compact Fourier tests give
the weak Laplacian identity for real exponents by dominated convergence.
Analytic continuation extends it to Re w > 1, where Bruhat unfolding
identifies the pairing with the Kloosterman expression. -/
theorem exists_poincare_data_for_mode (N m : ℕ) [NeZero N] (h4 : 4 ∣ N) (hm : 1 ≤ m) :
    ∃ (F : ℂ → SobH N) (L : ℂ → (SobH N →L[ℂ] ℂ)),
      DifferentiableOn ℂ F {w : ℂ | 0 < w.re} ∧
      DifferentiableOn ℂ L {w : ℂ | 0 < w.re} ∧
      (∀ s : ℝ, 0 < s → ∀ v : SobH N, L (s : ℂ) v = ⟪F (s : ℂ), v⟫_ℂ) ∧
      (∀ w : ℂ, 1 < w.re → ∃ P : SobH N,
        (1 - (1 + w * (1 - w)) • gramM N) P = (((4 * Real.pi * ((m : ℝ) / N) : ℝ) : ℂ) * w) • F w ∧
        L w P = selbergPoincareZeta N m w) ∧
      (∀ s : ℝ, 0 < s → ∀ v : SobH N,
        L (s : ℂ) v = ∫ y in Ioi (0 : ℝ),
          ((y ^ (s - 1) * Real.exp (-2 * Real.pi * ((m : ℝ) / N) * y) : ℝ) : ℂ) *
            ∫ x in Ioc (0 : ℝ) N,
              (if hy : 0 < y then extendGamma N (v.1 0) ⟨⟨x, y⟩, hy⟩ else 0) *
                Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / N : ℝ) : ℂ) * (x : ℂ))) := by
  obtain ⟨U,hU,hcoe⟩ := selbergPoincare_holomorphic (N := N) hm
  exact selbergPoincare_data_of_mass N m h4 U hU hcoe
    (fun s hs => selbergPoincare_absolute hm (by simp [hs]))
    (selberg_poincare_resolvent h4 hm U hU hcoe)

/-! ### Selberg’s spectral gap and congruence expansion -/

/-- Main Selberg spectral gap on principal congruence quotients `Γ(N) \ ℍ` for `4 ∣ N`. -/
theorem selberg_hasCongruenceSpectralGap (N : ℕ) [NeZero N] (h4 : 4 ∣ N) :
    HasCongruenceSpectralGap N (3 / 16) := by
  by_contra hnot
  obtain ⟨lam, hlam0_le, hlam1, hray, hmin⟩ :=
    exists_rayleigh_floor_of_not_spectral_gap N h4 hnot
  obtain ⟨hlam0, u, hu, hu1, hreal_u⟩ :=
    exists_real_rayleigh_minimizer N h4 hlam0_le hlam1 hray hmin
  obtain ⟨m, hm, f, hf1, hf2, hode, hL2, hne, hmode⟩ :=
    exists_bessel_mode_of_minimizer N h4 hlam0 hlam1 hray hu hu1 hreal_u
  obtain ⟨F, L, hF, hL, hreal, hpoinc, hunfold_gen⟩ :=
    exists_poincare_data_for_mode N m h4 hm
  set ν : ℝ := Real.sqrt (1 / 4 - lam)
  set s₁ : ℝ := 1 / 2 + ν
  have hs₁_pos : 0 < s₁ := by
    have := (selberg_spectral_param hlam0 hlam1).1
    dsimp [s₁, ν]; linarith
  have hunfold : L (s₁ : ℂ) u = (N : ℂ) * ∫ y in Ioi (0 : ℝ),
      ((y ^ ν * Real.exp (-2 * Real.pi * ((m : ℝ) / N) * y) : ℝ) : ℂ) *
        f (2 * Real.pi * ((m : ℝ) / N) * y) := by
    rw [hunfold_gen s₁ hs₁_pos u, ← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    rw [← ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hmode, ae_restrict_mem measurableSet_Ioi] with y hy_mode hy_pos
    have hy : 0 < y := hy_pos
    rw [← hy_mode]
    have hpow : y ^ (s₁ - 1) * Real.sqrt y = y ^ ν := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy]
      congr 1; dsimp [s₁]; ring
    have hpowC : ((y ^ (s₁ - 1) : ℝ) : ℂ) * ((Real.sqrt y : ℝ) : ℂ) = ((y ^ ν : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hpow]
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    linear_combination (Real.exp (-2 * Real.pi * ((m : ℝ) / N) * y) : ℂ) * (N : ℂ) *
      f (2 * Real.pi * ((m : ℝ) / N) * y) * hpowC
  exact selberg_no_exceptional_eigenfunction_below_3_16 N m hm (gramM N)
    gramM_herm gramM_nn hlam0 hlam1 hray F hF L hL hreal hpoinc u hu f hf1 hf2 hode hL2 hne hunfold

/-- Appendix A, (A.5). Selberg [44] at levels divisible by four supplies the
geometric gap. The comparison with finite quotients uses the induction
argument in SelbergGapLubotzky and the Rayleigh comparison in SelbergGapBrooks. -/
theorem selberg_brooks_congruence_gap
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (hH : (sl2CongruenceReduction 4).ker ≤ H)
    (S : Finset H) (hS : S.Nonempty) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set H) = ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (q : ℕ) [NeZero q], HasDirichletGap (sl2CongruenceGenerators H S q) δ :=
  selberg_brooks_congruence_gap_of_spectral_gap (3 / 16) (by norm_num)
    (fun N _ h4 => selberg_hasCongruenceSpectralGap N h4) H hH S hS hsymm hgen

end

end Kontorovich.ApollonianLocalGlobal
