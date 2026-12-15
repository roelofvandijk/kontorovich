module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Bruhat Decomposition, Kloosterman Sums, and Unfolded Series Convergence for `Γ(N)`

Develops the arithmetic and analytic side of Selberg's `1965` Poincaré-series argument for the
principal congruence subgroup `Γ(N) ≤ SL(2, ℤ)`:

1. **Bruhat / coset parametrization**: explicit characterization of left cosets `Γ_∞⁺(N) \ Γ(N)`
   via bottom rows `(c, d)` (`GammaNCoset N`) and lifting to `SL(2, ℤ)`.
2. **Congruence Kloosterman sums**: decomposition of the `Γ(N)` Kloosterman sum into an average
   of `N` standard Kloosterman sums `stdKloostermanSum` via discrete Fourier orthogonality on
   `ZMod N`.
3. **Height cancellation and absolute convergence for `Re(w) > 3/4`**: evaluation of the unfolded
   double-coset integral under `x = y * u - d / c` (cancelling the height power to `y^0 = 1`),
   polynomial divisor-count bound `τ(n) ≤ C_ε n^ε`, and absolute convergence and holomorphy of the
   Kloosterman series on `{w : ℂ | 3 / 4 < w.re}` conditional on Estermann–Weil's composite bound.
-/

@[expose] public section

namespace Kontorovich.ApollonianLocalGlobal

open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped BigOperators MatrixGroups Real Topology

noncomputable section

/-! ### 1. Cosets `Γ_∞⁺(N) \ Γ(N)` and Bottom-Row Lifting -/

/-- Bottom rows `(c, d)` of matrices in `CongruenceSubgroup.Gamma N`. -/
def GammaNCoset (N : ℕ) : Type :=
  {cd : ℤ × ℤ // (N : ℤ) ∣ cd.1 ∧ IsCoprime cd.1 cd.2 ∧ (cd.2 : ZMod N) = 1}

/-- The unipotent subgroup `⟨T^N⟩ ≤ SL(2, ℤ)` stabilizing `∞` inside `Γ(N)`. -/
def gammaInfPlus (N : ℕ) : Subgroup SL(2, ℤ) :=
  Subgroup.zpowers (ModularGroup.T ^ (N : ℤ))

theorem gammaInfPlus_le_gamma (N : ℕ) : gammaInfPlus N ≤ CongruenceSubgroup.Gamma N := by
  rw [gammaInfPlus, Subgroup.zpowers_le, CongruenceSubgroup.Gamma_mem, ModularGroup.coe_T_zpow]
  simp

/-- Explicit lift of a `GammaNCoset N` bottom row `(c, d)` to an element of `SL(2, ℤ)` lying in
`CongruenceSubgroup.Gamma N`. -/
def liftGammaNCoset (N : ℕ) (cd : GammaNCoset N) : SL(2, ℤ) :=
  let hcop : IsCoprime ((N : ℤ) * cd.1.1) cd.1.2 := by
    rcases cd.2.1 with ⟨k, hk⟩
    have hcd : IsCoprime cd.1.1 cd.1.2 := cd.2.2.1
    have hNd : IsCoprime (N : ℤ) cd.1.2 := by
      rcases hcd with ⟨x, y, hxy⟩
      refine ⟨x * k, y, ?_⟩
      rw [hk] at hxy
      linear_combination hxy
    exact hNd.mul_left hcd
  let b₀ := -hcop.choose
  let a := hcop.choose_spec.choose
  ⟨Matrix.of ![![a, (N : ℤ) * b₀], ![cd.1.1, cd.1.2]], by
    rw [Matrix.det_fin_two_of]
    have h := hcop.choose_spec.choose_spec
    dsimp [a, b₀]
    linear_combination h⟩

theorem liftGammaNCoset_bottom (N : ℕ) (cd : GammaNCoset N) :
    (liftGammaNCoset N cd : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = cd.1.1 ∧
      (liftGammaNCoset N cd : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = cd.1.2 := by
  simp [liftGammaNCoset]

theorem liftGammaNCoset_mem_gamma (N : ℕ) (cd : GammaNCoset N) :
    liftGammaNCoset N cd ∈ CongruenceSubgroup.Gamma N := by
  rw [CongruenceSubgroup.Gamma_mem]
  have h10 : ((liftGammaNCoset N cd 1 0 : ℤ) : ZMod N) = 0 := by
    simp only [liftGammaNCoset, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr cd.2.1
  have h11 : ((liftGammaNCoset N cd 1 1 : ℤ) : ZMod N) = 1 := by
    simp only [liftGammaNCoset, Matrix.of_apply, Matrix.cons_val_one]
    exact cd.2.2.2
  have h01 : ((liftGammaNCoset N cd 0 1 : ℤ) : ZMod N) = 0 := by
    simp [liftGammaNCoset]
  have hdet : ((liftGammaNCoset N cd).1.det : ZMod N) = 1 := by
    simp [(liftGammaNCoset N cd).property]
  rw [Matrix.det_fin_two] at hdet
  have h00 : ((liftGammaNCoset N cd 0 0 : ℤ) : ZMod N) = 1 := by
    simp only [Int.cast_sub, Int.cast_mul, h11, h01, h10, mul_one, mul_zero, sub_zero] at hdet
    exact hdet
  exact ⟨h00, h01, h10, h11⟩

theorem gamma_bottom_mem (N : ℕ) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma N) :
    (N : ℤ) ∣ γ 1 0 ∧ IsCoprime (γ 1 0) (γ 1 1) ∧ ((γ 1 1 : ℤ) : ZMod N) = 1 := by
  rw [CongruenceSubgroup.Gamma_mem] at hγ
  have hcop : IsCoprime (γ 1 0) (γ 1 1) := by
    refine ⟨-(γ 0 1), γ 0 0, ?_⟩
    have hdet := γ.property
    rw [Matrix.det_fin_two] at hdet
    linarith
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ.2.2.1, hcop, hγ.2.2.2⟩

theorem exists_T_pow_mul_iff_bottom_eq (N : ℕ) {γ₁ γ₂ : SL(2, ℤ)}
    (h₁ : γ₁ ∈ CongruenceSubgroup.Gamma N) (h₂ : γ₂ ∈ CongruenceSubgroup.Gamma N) :
    (∃ k : ℤ, γ₁ = ModularGroup.T ^ ((N : ℤ) * k) * γ₂) ↔
      (γ₁ 1 0 = γ₂ 1 0 ∧ γ₁ 1 1 = γ₂ 1 1) := by
  constructor
  · rintro ⟨k, rfl⟩
    simp
  · rintro ⟨hc, hd⟩
    have hmul : γ₁ * γ₂⁻¹ ∈ CongruenceSubgroup.Gamma N :=
      (CongruenceSubgroup.Gamma N).mul_mem h₁ ((CongruenceSubgroup.Gamma N).inv_mem h₂)
    have hinv : ((γ₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        Matrix.of ![![γ₂ 1 1, -γ₂ 0 1], ![-γ₂ 1 0, γ₂ 0 0]] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    have h10 : (γ₁ * γ₂⁻¹) 1 0 = 0 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hinv]
      simp [hc, hd]; ring
    have h11 : (γ₁ * γ₂⁻¹) 1 1 = 1 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hinv]
      have hdet := γ₂.property
      rw [Matrix.det_fin_two] at hdet
      simp [hc, hd]
      linarith
    have h00 : (γ₁ * γ₂⁻¹) 0 0 = 1 := by
      have hdet := (γ₁ * γ₂⁻¹).property
      rw [Matrix.det_fin_two, h10, h11] at hdet
      linarith
    have hN01 : (N : ℤ) ∣ (γ₁ * γ₂⁻¹) 0 1 := by
      rw [CongruenceSubgroup.Gamma_mem] at hmul
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmul.2.1
    rcases hN01 with ⟨k, hk⟩
    refine ⟨k, eq_mul_of_mul_inv_eq ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, h00, hk, h10, h11]

/-! ### 2. Congruence Kloosterman Sum and Fourier Decomposition -/

/-- Standard integer Kloosterman sum `S(a, b; c) = ∑_{α ∈ (ZMod c)ˣ} e((a α + b α⁻¹) / c)`
for `c ≥ 1` (`[NeZero c]`). -/
def stdKloostermanSum (a b : ℤ) (c : ℕ) [NeZero c] : ℂ :=
  ∑ α : (ZMod c)ˣ, ZMod.stdAddChar ((a : ZMod c) * (α : ZMod c) + (b : ZMod c) * (↑α⁻¹ : ZMod c))

/-- Congruence Kloosterman sum for `Γ(N)` at modulus `c ≥ 1` and sign `eps ∈ {1, -1}`
(`eps = 1` for `c > 0` and `eps = -1` for `c < 0`). -/
def gammaNKloostermanSum (N : ℕ) [NeZero N] (m n : ℤ) (c : ℕ) [NeZero c] (eps : ℤ) : ℂ :=
  ∑ d ∈ (Finset.univ : Finset (ZMod (N * c))ˣ).filter
      (fun d : (ZMod (N * c))ˣ =>
        ZMod.castHom (dvd_mul_right N c) (ZMod N) (d : ZMod (N * c)) = (eps : ZMod N)),
    ZMod.stdAddChar ((m : ZMod (N * c)) * (↑d⁻¹ : ZMod (N * c)) + (n : ZMod (N * c)) * (d : ZMod (N * c)))

/-- Express `gammaNKloostermanSum` as an average of `N` standard Kloosterman sums of modulus `N * c`
via discrete additive character orthogonality on `ZMod N`. -/
theorem gammaNKloostermanSum_eq_avg_stdKloostermanSum
    (N : ℕ) [NeZero N] (m n : ℤ) (c : ℕ) [NeZero c] (eps : ℤ) :
    gammaNKloostermanSum N m n c eps =
      (N : ℂ)⁻¹ * ∑ r : ZMod N,
        ZMod.stdAddChar (-(r * (eps : ZMod N))) *
          stdKloostermanSum (n + (r.val : ℤ) * (c : ℤ)) m (N * c) := by
  have hNc : NeZero (N * c) := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne c)⟩
  let proj := ZMod.castHom (dvd_mul_right N c) (ZMod N)
  have horth (d : (ZMod (N * c))ˣ) :
      (∑ r : ZMod N, ZMod.stdAddChar (r * (proj (d : ZMod (N * c)) - (eps : ZMod N)))) =
        if proj (d : ZMod (N * c)) = (eps : ZMod N) then (N : ℂ) else 0 := by
    have hsum := AddChar.sum_mulShift (proj (d : ZMod (N * c)) - (eps : ZMod N))
      (ZMod.isPrimitive_stdAddChar N)
    simp only [ZMod.card, sub_eq_zero] at hsum
    simpa [mul_comm] using hsum
  have hchar (r : ZMod N) (d : (ZMod (N * c))ˣ) :
      ZMod.stdAddChar (r * (proj (d : ZMod (N * c)) - (eps : ZMod N))) =
        ZMod.stdAddChar (-(r * (eps : ZMod N))) *
          ZMod.stdAddChar ((((r.val : ℤ) * (c : ℤ) : ℤ) : ZMod (N * c)) * (d : ZMod (N * c))) := by
    have h1 : r * (proj (d : ZMod (N * c)) - (eps : ZMod N)) =
        -(r * (eps : ZMod N)) + r * proj (d : ZMod (N * c)) := by ring
    rw [h1, AddChar.map_add_eq_mul]
    congr 1
    have hL : r * proj (d : ZMod (N * c)) =
        (((r.val * (d : ZMod (N * c)).val : ℕ) : ℤ) : ZMod N) := by
      conv_lhs =>
        rw [← ZMod.natCast_zmod_val r, ← ZMod.natCast_zmod_val (d : ZMod (N * c)), map_natCast]
      push_cast; rfl
    have hR : ((((r.val : ℤ) * (c : ℤ) : ℤ) : ZMod (N * c)) * (d : ZMod (N * c))) =
        (((r.val * c * (d : ZMod (N * c)).val : ℕ) : ℤ) : ZMod (N * c)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (d : ZMod (N * c))]
      push_cast; rfl
    rw [hL, hR, ← CircleMethod.stdExp_div_eq_stdAddChar, ← CircleMethod.stdExp_div_eq_stdAddChar]
    congr 1
    have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    push_cast
    field_simp [hN0, hc0]
  calc
    gammaNKloostermanSum N m n c eps
        = ∑ d : (ZMod (N * c))ˣ,
            (if proj (d : ZMod (N * c)) = (eps : ZMod N) then (1 : ℂ) else 0) *
              ZMod.stdAddChar ((m : ZMod (N * c)) * (↑d⁻¹ : ZMod (N * c)) +
                (n : ZMod (N * c)) * (d : ZMod (N * c))) := by
          rw [gammaNKloostermanSum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ => ?_
          split_ifs <;> simp
    _ = (N : ℂ)⁻¹ * ∑ d : (ZMod (N * c))ˣ,
          (∑ r : ZMod N, ZMod.stdAddChar (r * (proj (d : ZMod (N * c)) - (eps : ZMod N)))) *
            ZMod.stdAddChar ((m : ZMod (N * c)) * (↑d⁻¹ : ZMod (N * c)) +
              (n : ZMod (N * c)) * (d : ZMod (N * c))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [horth d]
          have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
          split_ifs <;> simp [hN0]
    _ = (N : ℂ)⁻¹ * ∑ r : ZMod N, ZMod.stdAddChar (-(r * (eps : ZMod N))) *
          stdKloostermanSum (n + (r.val : ℤ) * (c : ℤ)) m (N * c) := by
          congr 1
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [stdKloostermanSum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [hchar r d, mul_assoc, ← AddChar.map_add_eq_mul]
          congr 2
          push_cast
          ring

private lemma norm_stdAddChar_eq_one {q : ℕ} [NeZero q] (x : ZMod q) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast x.val, ← CircleMethod.stdExp_div_eq_stdAddChar]
  exact CircleMethod.norm_stdExp _

/-- Conditional Estermann–Weil composite bound for `gammaNKloostermanSum`: if `stdKloostermanSum`
satisfies Estermann's bound `τ(q) √(gcd(a, b, q)) √q`, then `gammaNKloostermanSum N m n c eps`
is bounded by `τ(N * c) √(m.natAbs) √(N * c)` for `m ≠ 0`. -/
theorem norm_gammaNKloostermanSum_le_of_bound
    (hkloost : ∀ q : ℕ, 1 ≤ q → ∀ a b : ℤ, [NeZero q] →
      ‖stdKloostermanSum a b q‖ ≤
        (q.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Int.gcd a b) q) * Real.sqrt q)
    (N : ℕ) [NeZero N] {m : ℤ} (hm : m ≠ 0) (n : ℤ) (c : ℕ) [NeZero c] (eps : ℤ) :
    ‖gammaNKloostermanSum N m n c eps‖ ≤
      ((N * c).divisors.card : ℝ) * Real.sqrt m.natAbs * Real.sqrt (N * c) := by
  have hNc : NeZero (N * c) := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne c)⟩
  have h1Nc : 1 ≤ N * c := Nat.pos_of_ne_zero hNc.out
  rw [gammaNKloostermanSum_eq_avg_stdKloostermanSum, norm_mul, norm_inv, Complex.norm_natCast]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum : ‖∑ r : ZMod N, ZMod.stdAddChar (-(r * (eps : ZMod N))) *
      stdKloostermanSum (n + (r.val : ℤ) * (c : ℤ)) m (N * c)‖ ≤
      (N : ℝ) * (((N * c).divisors.card : ℝ) * Real.sqrt m.natAbs * Real.sqrt (N * c)) := by
    calc
      _ ≤ ∑ r : ZMod N, ‖ZMod.stdAddChar (-(r * (eps : ZMod N))) *
          stdKloostermanSum (n + (r.val : ℤ) * (c : ℤ)) m (N * c)‖ := norm_sum_le _ _
      _ ≤ ∑ _r : ZMod N, (((N * c).divisors.card : ℝ) * Real.sqrt m.natAbs * Real.sqrt (N * c)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_mul, norm_stdAddChar_eq_one, one_mul]
          have hbd := hkloost (N * c) h1Nc (n + (r.val : ℤ) * (c : ℤ)) m
          have hgcd_le : Nat.gcd (Int.gcd (n + (r.val : ℤ) * (c : ℤ)) m) (N * c) ≤ m.natAbs := by
            refine (Nat.gcd_le_left _ ?_).trans ?_
            · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hm)
            · exact Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (Nat.gcd_dvd_right _ _)
          refine hbd.trans ?_
          have hsq : Real.sqrt (Nat.gcd (Int.gcd (n + (r.val : ℤ) * (c : ℤ)) m) (N * c)) ≤
              Real.sqrt m.natAbs := Real.sqrt_le_sqrt (by exact_mod_cast hgcd_le)
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
      _ = (N : ℝ) * _ := by simp [ZMod.card, nsmul_eq_mul]
  calc
    (N : ℝ)⁻¹ * ‖_‖ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * _) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
    _ = _ := by field_simp [hNpos.ne']

/-! ### 3. Height Cancellation (`x = y * u`), Divisor Growth, and Holomorphy for `Re(w) > 3/4` -/

/-- Unfolded double-coset archimedean integrand after substituting `x = y * u - d / c`. -/
def kloostermanArchIntegrand (α : ℝ) (c : ℕ) (w : ℂ) (y u : ℝ) : ℂ :=
  ((u ^ 2 + 1 : ℝ) : ℂ) ^ (-w) *
    Complex.exp (-2 * Real.pi * α * (y + 1 / ((c : ℝ) ^ 2 * y * (u ^ 2 + 1))) -
      2 * Real.pi * Complex.I * α * (y * u + u / ((c : ℝ) ^ 2 * y * (u ^ 2 + 1))))

/-- Unfolded double-coset archimedean integral after substituting `x = y * u - d / c`
so that `y^{w+1} * (Im (γ z))^w * dx dy / y^2` simplifies to `c^{-2w} * (u^2 + 1)^{-w} dy du`. -/
def kloostermanArchIntegral (α : ℝ) (c : ℕ) (w : ℂ) : ℂ :=
  ∫ y in Set.Ioi (0 : ℝ), ∫ u : ℝ, kloostermanArchIntegrand α c w y u

/-- Integrability of `u ↦ (u^2 + 1)^(-σ)` on `ℝ` for `1/2 < σ`. -/
theorem integrable_one_add_sq_rpow {σ : ℝ} (hσ : 1 / 2 < σ) :
    Integrable (fun u : ℝ => (u ^ 2 + 1) ^ (-σ)) := by
  have hc : Continuous (fun u : ℝ => (u ^ 2 + 1) ^ (-σ)) :=
    Continuous.rpow_const (by fun_prop) (fun u => Or.inl (by positivity))
  have h1 : IntegrableOn (fun u : ℝ => (u ^ 2 + 1) ^ (-σ)) (Icc (-1) 1) :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  have h2 : IntegrableOn (fun u : ℝ => (u ^ 2 + 1) ^ (-σ)) (Ioi 1) := by
    have hpow : IntegrableOn (fun u : ℝ => u ^ (-2 * σ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hpow.mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc
      (u ^ 2 + 1) ^ (-σ) ≤ (u ^ 2) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hu0) (by linarith) (by linarith)
      _ = u ^ (-2 * σ) := by
        rw [← Real.rpow_natCast_mul hu0.le]; norm_num
  have h3 : IntegrableOn (fun u : ℝ => (u ^ 2 + 1) ^ (-σ)) (Iio (-1)) := by
    have hpre : (Homeomorph.neg ℝ) ⁻¹' Iio (-1 : ℝ) = Ioi (1 : ℝ) := by
      ext u; simp [Homeomorph.coe_neg]
    have hmap : IntegrableOn (fun u : ℝ => (u ^ 2 + 1) ^ (-σ)) (Iio (-1))
        (Measure.map (Homeomorph.neg ℝ) volume) := by
      rw [(Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff, hpre]
      simpa [Function.comp_def, Homeomorph.coe_neg, neg_sq] using h2
    have hvol : Measure.map (Homeomorph.neg ℝ) (volume : Measure ℝ) = volume := by
      simp [Homeomorph.coe_neg]
    rwa [hvol] at hmap
  rw [← integrableOn_univ]
  have hunion : (Iio (-1 : ℝ) ∪ Icc (-1) 1) ∪ Ioi 1 = univ := by
    ext u
    simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    (expose_names; grind only)
  rw [← hunion]
  exact (h3.union h1).union h2

private lemma norm_kloostermanArchIntegrand_le {α : ℝ} (hα : 0 < α) {c : ℕ} (hc : 1 ≤ c)
    (w : ℂ) {y : ℝ} (hy : 0 < y) (u : ℝ) :
    ‖kloostermanArchIntegrand α c w y u‖ ≤ Real.exp (-2 * Real.pi * α * y) * (u ^ 2 + 1) ^ (-w.re) := by
  unfold kloostermanArchIntegrand
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.norm_exp, Complex.neg_re]
  have hexp_re :
      (-2 * (Real.pi : ℂ) * α * (y + 1 / ((c : ℝ) ^ 2 * y * (u ^ 2 + 1))) -
        2 * Real.pi * Complex.I * α * (y * u + u / ((c : ℝ) ^ 2 * y * (u ^ 2 + 1)))).re =
        -2 * Real.pi * α * (y + 1 / ((c : ℝ) ^ 2 * y * (u ^ 2 + 1))) := by
    have hsplit :
        (-2 * (Real.pi : ℂ) * α * (y + 1 / ((c : ℝ) ^ 2 * y * (u ^ 2 + 1))) -
          2 * Real.pi * Complex.I * α * (y * u + u / ((c : ℝ) ^ 2 * y * (u ^ 2 + 1)))) =
          ((-2 * Real.pi * α * (y + 1 / ((c : ℝ) ^ 2 * y * (u ^ 2 + 1))) : ℝ) : ℂ) +
            ((-2 * Real.pi * α * (y * u + u / ((c : ℝ) ^ 2 * y * (u ^ 2 + 1))) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsplit, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hexp_re]
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hdiv : 0 ≤ 1 / ((c : ℝ) ^ 2 * y * (u ^ 2 + 1)) := by positivity
  have h2pa : 0 ≤ 2 * Real.pi * α := by positivity
  have hre1 : -2 * Real.pi * α * (y + 1 / ((c : ℝ) ^ 2 * y * (u ^ 2 + 1))) ≤ -2 * Real.pi * α * y := by
    nlinarith
  have hexp : Real.exp (-2 * Real.pi * α * (y + 1 / ((c : ℝ) ^ 2 * y * (u ^ 2 + 1)))) ≤
      Real.exp (-2 * Real.pi * α * y) := Real.exp_le_exp.mpr hre1
  have hpow0 : 0 ≤ (u ^ 2 + 1) ^ (-w.re) := Real.rpow_nonneg (by positivity) _
  nlinarith

private lemma integrableOn_exp_neg_mul_Ioi_eval {a : ℝ} (ha : 0 < a) :
    (∫ y in Ioi (0 : ℝ), Real.exp (-a * y)) = a⁻¹ := by
  have hneg : -a < 0 := neg_lt_zero.mpr ha
  rw [integral_exp_mul_Ioi hneg 0, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

private lemma integrable_kloostermanArchIntegrand_prod {α : ℝ} (hα : 0 < α) {c : ℕ} (hc : 1 ≤ c)
    {w : ℂ} (hw : 1 / 2 < w.re) :
    Integrable (fun p : ℝ × ℝ => kloostermanArchIntegrand α c w p.1 p.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ => kloostermanArchIntegrand α c w p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
    intro ⟨y, u⟩ ⟨hy, _⟩
    have hy0 : y ≠ 0 := (mem_Ioi.mp hy).ne'
    have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : ((c : ℝ) ^ 2 * y * (u ^ 2 + 1) : ℂ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc0) hy0) (by positivity)
    have hpow : ContinuousAt (fun p : ℝ × ℝ => ((p.2 ^ 2 + 1 : ℝ) : ℂ) ^ (-w)) (y, u) := by
      refine ContinuousAt.cpow ?_ continuousAt_const (Or.inl ?_)
      · exact (Complex.continuous_ofReal.comp (by fun_prop)).continuousAt
      · rw [Complex.ofReal_re]; positivity
    have hexp : ContinuousAt (fun p : ℝ × ℝ =>
        Complex.exp (-2 * Real.pi * α * (p.1 + 1 / ((c : ℝ) ^ 2 * p.1 * (p.2 ^ 2 + 1))) -
          2 * Real.pi * Complex.I * α * (p.1 * p.2 + p.2 / ((c : ℝ) ^ 2 * p.1 * (p.2 ^ 2 + 1)))))
        (y, u) := by
      refine ContinuousAt.cexp ?_
      refine ContinuousAt.sub ?_ ?_ <;>
        exact ContinuousAt.mul continuousAt_const (ContinuousAt.add (by fun_prop)
          (ContinuousAt.div (by fun_prop) (by fun_prop) hden))
    exact (hpow.mul hexp).continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => kloostermanArchIntegrand α c w p.1 p.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
    have hmeas_set : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
      measurableSet_Ioi.prod MeasurableSet.univ
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => kloostermanArchIntegrand α c w p.1 p.2)
        (((volume.restrict (Ioi 0)).prod volume).restrict (Ioi (0 : ℝ) ×ˢ univ)) :=
      hcont.aestronglyMeasurable hmeas_set
    have hres : (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)).restrict
        (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) =
        ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) := by
      rw [← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Ioi,
        inter_self, Measure.restrict_univ]
    rwa [hres] at hm
  have hintY : IntegrableOn (fun y : ℝ => Real.exp (-2 * Real.pi * α * y)) (Ioi 0) := by
    have hneg : -2 * Real.pi * α < 0 := by
      have : 0 < 2 * Real.pi * α := by positivity
      linarith
    exact integrableOn_exp_mul_Ioi hneg 0
  have hintU : Integrable (fun u : ℝ => (u ^ 2 + 1) ^ (-w.re)) := integrable_one_add_sq_rpow hw
  have hprod : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * Real.pi * α * p.1) * (p.2 ^ 2 + 1) ^ (-w.re))
      ((volume.restrict (Ioi 0)).prod volume) :=
    hintY.integrable.mul_prod hintU
  refine hprod.mono' hmeas ?_
  have hmem : ∀ᵐ p ∂((volume.restrict (Ioi 0)).prod volume), p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mpr <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact Filter.Eventually.of_forall fun u => ⟨hy, mem_univ u⟩
  filter_upwards [hmem] with p hp
  exact norm_kloostermanArchIntegrand_le hα hc w hp.1 p.2

/-- Trivial uniform-in-`c` bound for `kloostermanArchIntegral` via height cancellation `y^0 = 1`. -/
theorem norm_kloostermanArchIntegral_le {α : ℝ} (hα : 0 < α) {c : ℕ} (hc : 1 ≤ c)
    {w : ℂ} (hw : 1 / 2 < w.re) :
    ‖kloostermanArchIntegral α c w‖ ≤
      (1 / (2 * Real.pi * α)) * ∫ u : ℝ, (u ^ 2 + 1) ^ (-w.re) := by
  have hintU : Integrable (fun u : ℝ => (u ^ 2 + 1) ^ (-w.re)) :=
    integrable_one_add_sq_rpow hw
  have hintY : IntegrableOn (fun y : ℝ => Real.exp (-2 * Real.pi * α * y)) (Ioi 0) := by
    have hneg : -2 * Real.pi * α < 0 := by
      have : 0 < 2 * Real.pi * α := by positivity
      linarith
    exact integrableOn_exp_mul_Ioi hneg 0
  have hintProd := integrable_kloostermanArchIntegrand_prod hα hc hw
  have hintOuter : Integrable (fun y : ℝ => ∫ u : ℝ, kloostermanArchIntegrand α c w y u)
      (volume.restrict (Ioi 0)) := hintProd.integral_prod_left
  have hintMaj : IntegrableOn (fun y : ℝ =>
      Real.exp (-2 * Real.pi * α * y) * ∫ u : ℝ, (u ^ 2 + 1) ^ (-w.re)) (Ioi 0) :=
    hintY.mul_const _
  calc
    ‖kloostermanArchIntegral α c w‖
        ≤ ∫ y in Ioi (0 : ℝ), ‖∫ u : ℝ, kloostermanArchIntegrand α c w y u‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ y in Ioi (0 : ℝ), Real.exp (-2 * Real.pi * α * y) * ∫ u : ℝ, (u ^ 2 + 1) ^ (-w.re) := by
          refine setIntegral_mono_on hintOuter.norm hintMaj measurableSet_Ioi fun y hy => ?_
          calc
            ‖∫ u : ℝ, kloostermanArchIntegrand α c w y u‖
                ≤ ∫ u : ℝ, ‖kloostermanArchIntegrand α c w y u‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ u : ℝ, Real.exp (-2 * Real.pi * α * y) * (u ^ 2 + 1) ^ (-w.re) := by
                  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                    (hintU.const_mul _) (Filter.Eventually.of_forall fun u =>
                      norm_kloostermanArchIntegrand_le hα hc w hy u)
            _ = Real.exp (-2 * Real.pi * α * y) * ∫ u : ℝ, (u ^ 2 + 1) ^ (-w.re) :=
                  integral_const_mul _ _
    _ = (∫ y in Ioi (0 : ℝ), Real.exp (-2 * Real.pi * α * y)) * ∫ u : ℝ, (u ^ 2 + 1) ^ (-w.re) := by
          rw [integral_mul_const]
    _ = (1 / (2 * Real.pi * α)) * ∫ u : ℝ, (u ^ 2 + 1) ^ (-w.re) := by
          have heq : (fun y : ℝ => Real.exp (-2 * Real.pi * α * y)) =
              fun y : ℝ => Real.exp (-(2 * Real.pi * α) * y) := by
            ext y; ring_nf
          rw [heq, integrableOn_exp_neg_mul_Ioi_eval (by positivity), one_div]

/-- Holomorphy of `kloostermanArchIntegral α c` on `{w : ℂ | 1 / 2 < w.re}`. -/
theorem differentiableOn_kloostermanArchIntegral {α : ℝ} (hα : 0 < α) {c : ℕ} (hc : 1 ≤ c) :
    DifferentiableOn ℂ (kloostermanArchIntegral α c) {w : ℂ | 1 / 2 < w.re} := by
  intro w₀ hw₀
  have hσ0 : 1 / 2 < w₀.re := hw₀
  let δ : ℝ := (w₀.re - 1 / 2) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let σ₁ : ℝ := w₀.re - δ
  have hσ₁ : 1 / 2 < σ₁ := by dsimp [σ₁, δ]; linarith
  have hσ₂ : 1 / 2 < σ₁ - δ := by dsimp [σ₁, δ]; linarith
  have hlog : ∀ u : ℝ, |Real.log (u ^ 2 + 1)| ≤ (δ⁻¹) * (u ^ 2 + 1) ^ δ := by
    intro u
    have hge1 : 1 ≤ u ^ 2 + 1 := by linarith [sq_nonneg u]
    rw [abs_of_nonneg (Real.log_nonneg hge1)]
    have h1 : δ * Real.log (u ^ 2 + 1) ≤ (u ^ 2 + 1) ^ δ := by
      have hexp := Real.add_one_le_exp (δ * Real.log (u ^ 2 + 1))
      have hpow : Real.exp (δ * Real.log (u ^ 2 + 1)) = (u ^ 2 + 1) ^ δ := by
        rw [mul_comm, Real.rpow_def_of_pos (by positivity)]
      linarith
    exact (le_div_iff₀' hδ).mpr h1 |>.trans_eq (by ring)
  let F : ℂ → ℝ × ℝ → ℂ := fun w p => kloostermanArchIntegrand α c w p.1 p.2
  let F' : ℂ → ℝ × ℝ → ℂ := fun w p =>
    -(Real.log (p.2 ^ 2 + 1) : ℂ) * kloostermanArchIntegrand α c w p.1 p.2
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioi 0)).prod volume
  let bound : ℝ × ℝ → ℝ := fun p =>
    δ⁻¹ * Real.exp (-2 * Real.pi * α * p.1) * (p.2 ^ 2 + 1) ^ (-(σ₁ - δ))
  have hintY : IntegrableOn (fun y : ℝ => Real.exp (-2 * Real.pi * α * y)) (Ioi 0) := by
    have hneg : -2 * Real.pi * α < 0 := by
      have : 0 < 2 * Real.pi * α := by positivity
      linarith
    exact integrableOn_exp_mul_Ioi hneg 0
  have hintBound : Integrable bound μ := by
    have hintU : Integrable (fun u : ℝ => (u ^ 2 + 1) ^ (-(σ₁ - δ))) :=
      integrable_one_add_sq_rpow hσ₂
    simpa [bound, mul_assoc] using (hintY.integrable.mul_prod hintU).const_mul δ⁻¹
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) μ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hσ0] with w hw
    exact (integrable_kloostermanArchIntegrand_prod hα hc hw).aestronglyMeasurable
  have hF_int : Integrable (F w₀) μ := integrable_kloostermanArchIntegrand_prod hα hc hσ0
  have hF'_meas : AEStronglyMeasurable (F' w₀) μ := by
    refine AEStronglyMeasurable.mul ?_ hF_int.aestronglyMeasurable
    exact (Complex.continuous_ofReal.measurable.comp
      (Real.measurable_log.comp ((measurable_snd.pow_const 2).add measurable_const))).neg.aestronglyMeasurable
  have h_bound : ∀ᵐ p ∂μ, ∀ w ∈ Metric.ball w₀ δ, ‖F' w p‖ ≤ bound p := by
    have hmem : ∀ᵐ p ∂μ, p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
      (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mpr <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact Filter.Eventually.of_forall fun u => ⟨hy, mem_univ u⟩
    filter_upwards [hmem] with p hp w hw
    have hw_re : σ₁ ≤ w.re := by
      have hdist : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
      have hlt : ‖w - w₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      linarith [(abs_le.mp (hdist.trans hlt.le)).1]
    have hp1 : 0 < p.1 := hp.1
    have hlog_bd := hlog p.2
    have hnorm := norm_kloostermanArchIntegrand_le hα hc w hp1 p.2
    have hpow_le : (p.2 ^ 2 + 1) ^ (-w.re) ≤ (p.2 ^ 2 + 1) ^ (-σ₁) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg p.2]) (by linarith)
    have hprod_pow : (p.2 ^ 2 + 1) ^ δ * (p.2 ^ 2 + 1) ^ (-σ₁) = (p.2 ^ 2 + 1) ^ (-(σ₁ - δ)) := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    calc
      ‖F' w p‖ = |Real.log (p.2 ^ 2 + 1)| * ‖kloostermanArchIntegrand α c w p.1 p.2‖ := by
          simp [F', Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (δ⁻¹ * (p.2 ^ 2 + 1) ^ δ) * (Real.exp (-2 * Real.pi * α * p.1) * (p.2 ^ 2 + 1) ^ (-w.re)) :=
          mul_le_mul hlog_bd hnorm (norm_nonneg _) (by positivity)
      _ ≤ (δ⁻¹ * (p.2 ^ 2 + 1) ^ δ) * (Real.exp (-2 * Real.pi * α * p.1) * (p.2 ^ 2 + 1) ^ (-σ₁)) := by
          gcongr
      _ = bound p := by
          dsimp [bound]
          calc
            δ⁻¹ * (p.2 ^ 2 + 1) ^ δ * (Real.exp (-2 * Real.pi * α * p.1) * (p.2 ^ 2 + 1) ^ (-σ₁))
                = δ⁻¹ * Real.exp (-2 * Real.pi * α * p.1) * ((p.2 ^ 2 + 1) ^ δ * (p.2 ^ 2 + 1) ^ (-σ₁)) := by ring
            _ = _ := by rw [hprod_pow]
  have h_diff : ∀ᵐ p ∂μ, ∀ w ∈ Metric.ball w₀ δ, HasDerivAt (F · p) (F' w p) w := by
    refine Filter.Eventually.of_forall fun p w _ => ?_
    have hpos : (0 : ℝ) < p.2 ^ 2 + 1 := by positivity
    have hcpow : HasDerivAt (fun z : ℂ => ((p.2 ^ 2 + 1 : ℝ) : ℂ) ^ (-z))
        (((p.2 ^ 2 + 1 : ℝ) : ℂ) ^ (-w) * Complex.log ((p.2 ^ 2 + 1 : ℝ) : ℂ) * (-1)) w := by
      have hneg : HasDerivAt (fun z : ℂ => -z) (-1) w := (hasDerivAt_id w).neg
      exact (HasDerivAt.const_cpow (by simpa using hneg)
        (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))).congr_deriv (by ring)
    have hlogc : Complex.log ((p.2 ^ 2 + 1 : ℝ) : ℂ) = (Real.log (p.2 ^ 2 + 1) : ℂ) :=
      (Complex.ofReal_log hpos.le).symm
    have hmul := hcpow.mul_const (Complex.exp (-2 * Real.pi * α * (p.1 + 1 / ((c : ℝ) ^ 2 * p.1 * (p.2 ^ 2 + 1))) -
      2 * Real.pi * Complex.I * α * (p.1 * p.2 + p.2 / ((c : ℝ) ^ 2 * p.1 * (p.2 ^ 2 + 1)))))
    refine hmul.congr_deriv ?_
    simp only [F', kloostermanArchIntegrand, hlogc]
    ring
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w₀ hδ) hF_meas hF_int hF'_meas h_bound hintBound h_diff).2
  have heq : (fun w => kloostermanArchIntegral α c w) =ᶠ[𝓝 w₀] fun w => ∫ p, F w p ∂μ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hσ0] with w hw
    symm
    exact MeasureTheory.integral_prod _ (integrable_kloostermanArchIntegrand_prod hα hc hw)
  exact ((hparam.congr_of_eventuallyEq heq).differentiableAt).differentiableWithinAt

/-- Change of variables `x = y * u - d / c` in a single off-diagonal `Γ(N)` double-coset integral,
showing exact height cancellation to `y^0 = 1`. -/
theorem integral_poincare_coset_eq {α : ℝ} (_hα : 0 < α) {w : ℂ} (_hw : 1 / 2 < w.re)
    {a b c_signed d : ℤ} (hc : c_signed ≠ 0) (hdet : a * d - b * c_signed = 1) (y : ℝ) (hy : 0 < y) :
    (∫ x : ℝ,
      ((y / ((c_signed : ℝ) ^ 2 * y ^ 2 + ((c_signed : ℝ) * x + d) ^ 2) : ℝ) : ℂ) ^ w *
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) *
          (((a : ℂ) * (x + y * Complex.I) + b) / ((c_signed : ℂ) * (x + y * Complex.I) + d))) *
      ((y : ℂ) ^ (w + 1) *
        Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (x - y * Complex.I))) /
      ((y : ℂ) ^ 2)) =
      ((c_signed.natAbs : ℝ) : ℂ) ^ (-2 * w) *
        CircleMethod.stdExp (α * ((a : ℝ) + d) / c_signed) *
        ∫ u : ℝ, kloostermanArchIntegrand α c_signed.natAbs w y u := by
  let c : ℕ := c_signed.natAbs
  have hc_pos : 0 < c := Int.natAbs_pos.mpr hc
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  have hcs_ne : (c_signed : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hcsC_ne : (c_signed : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hyC_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hc_sq : (c_signed : ℝ) ^ 2 = (c : ℝ) ^ 2 := by
    rw [← sq_abs (c_signed : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have hcC_sq : (c_signed : ℂ) ^ 2 = (c : ℂ) ^ 2 := by exact_mod_cast hc_sq
  let F : ℝ → ℂ := fun x =>
    ((y / ((c_signed : ℝ) ^ 2 * y ^ 2 + ((c_signed : ℝ) * x + d) ^ 2) : ℝ) : ℂ) ^ w *
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) *
        (((a : ℂ) * (x + y * Complex.I) + b) / ((c_signed : ℂ) * (x + y * Complex.I) + d))) *
      ((y : ℂ) ^ (w + 1) *
        Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (x - y * Complex.I))) /
      ((y : ℂ) ^ 2)
  have hshift : (∫ x : ℝ, F x) = ∫ t : ℝ, F (t - (d : ℝ) / c_signed) := by
    simpa [sub_eq_add_neg] using
      (MeasureTheory.integral_add_right_eq_self F (-((d : ℝ) / c_signed))).symm
  have hscale : (∫ t : ℝ, F (t - (d : ℝ) / c_signed)) =
      (y : ℝ) • ∫ u : ℝ, F (y * u - (d : ℝ) / c_signed) := by
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun t : ℝ => F (t - (d : ℝ) / c_signed)) y
    rw [hcomp, abs_of_pos (inv_pos.mpr hy), ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hy.ne', one_smul]
  have hpt (u : ℝ) :
      (y : ℂ) * F (y * u - (d : ℝ) / c_signed) =
        ((c : ℝ) : ℂ) ^ (-2 * w) * CircleMethod.stdExp (α * ((a : ℝ) + d) / c_signed) *
          kloostermanArchIntegrand α c w y u := by
    let x : ℝ := y * u - (d : ℝ) / c_signed
    have hx_lin : (c_signed : ℝ) * x + d = (c_signed : ℝ) * y * u := by
      dsimp [x]; field_simp [hcs_ne]; ring
    have hden_real : (c_signed : ℝ) ^ 2 * y ^ 2 + ((c_signed : ℝ) * x + d) ^ 2 =
        (c : ℝ) ^ 2 * y ^ 2 * (u ^ 2 + 1) := by
      rw [hx_lin, mul_pow, mul_pow, hc_sq]; ring
    have hratio : y / ((c_signed : ℝ) ^ 2 * y ^ 2 + ((c_signed : ℝ) * x + d) ^ 2) =
        ((c : ℝ) ^ 2 * y * (u ^ 2 + 1))⁻¹ := by
      rw [hden_real]; field_simp [hc_ne, hy.ne']
    have hcposR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
    have huposR : (0 : ℝ) < u ^ 2 + 1 := by positivity
    have hpow_fac : ((y : ℂ) * ((y / ((c_signed : ℝ) ^ 2 * y ^ 2 + ((c_signed : ℝ) * x + d) ^ 2) : ℝ) : ℂ) ^ w *
        (y : ℂ) ^ (w + 1)) / (y : ℂ) ^ 2 =
        ((c : ℝ) : ℂ) ^ (-2 * w) * ((u ^ 2 + 1 : ℝ) : ℂ) ^ (-w) := by
      rw [hratio]
      have hcC : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_ne
      have huC : ((u ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr huposR.ne'
      have hdenR_pos : 0 < (c : ℝ) ^ 2 * y * (u ^ 2 + 1) := by positivity
      have hdenC : ((((c : ℝ) ^ 2 * y * (u ^ 2 + 1))⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero hdenR_pos.ne')
      rw [Complex.cpow_def_of_ne_zero hdenC, Complex.cpow_def_of_ne_zero hyC_ne,
        Complex.cpow_def_of_ne_zero hcC, Complex.cpow_def_of_ne_zero huC]
      have hlog1 : Complex.log ((((c : ℝ) ^ 2 * y * (u ^ 2 + 1))⁻¹ : ℝ) : ℂ) =
          -((2 : ℂ) * (Real.log c : ℂ) + (Real.log y : ℂ) + (Real.log (u ^ 2 + 1) : ℂ)) := by
        rw [← Complex.ofReal_log (inv_pos.mpr hdenR_pos).le, Real.log_inv,
          Real.log_mul (by positivity) huposR.ne', Real.log_mul (by positivity) hy.ne',
          Real.log_pow]
        push_cast; ring
      have hlogY : Complex.log (y : ℂ) = (Real.log y : ℂ) := (Complex.ofReal_log hy.le).symm
      have hlogC : Complex.log ((c : ℝ) : ℂ) = (Real.log c : ℂ) := (Complex.ofReal_log hcposR.le).symm
      have hlogU : Complex.log ((u ^ 2 + 1 : ℝ) : ℂ) = (Real.log (u ^ 2 + 1) : ℂ) :=
        (Complex.ofReal_log huposR.le).symm
      rw [hlog1, hlogY, hlogC, hlogU]
      have hy_pow_eq : (y : ℂ) / (y : ℂ) ^ 2 = (y : ℂ) ^ (-1 : ℂ) := by
        rw [Complex.cpow_neg_one]; field_simp [hyC_ne]
      calc
        ((y : ℂ) * Complex.exp (-((2 * (Real.log c : ℂ) + Real.log y + Real.log (u ^ 2 + 1)) : ℂ) * w) *
            Complex.exp ((Real.log y : ℂ) * (w + 1))) / (y : ℂ) ^ 2
            = ((y : ℂ) / (y : ℂ) ^ 2) *
                (Complex.exp (-((2 * (Real.log c : ℂ) + Real.log y + Real.log (u ^ 2 + 1)) : ℂ) * w) *
                  Complex.exp ((Real.log y : ℂ) * (w + 1))) := by ring
        _ = Complex.exp ((Real.log y : ℂ) * (-1)) *
              (Complex.exp (-((2 * (Real.log c : ℂ) + Real.log y + Real.log (u ^ 2 + 1)) : ℂ) * w) *
                Complex.exp ((Real.log y : ℂ) * (w + 1))) := by
              rw [hy_pow_eq, Complex.cpow_def_of_ne_zero hyC_ne, hlogY]
        _ = Complex.exp ((Real.log c : ℂ) * (-2 * w)) *
              Complex.exp ((Real.log (u ^ 2 + 1) : ℂ) * (-w)) := by
              rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
              congr 1; ring
    have hexp_fac :
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) *
          (((a : ℂ) * (x + y * Complex.I) + b) / ((c_signed : ℂ) * (x + y * Complex.I) + d))) *
          Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (x - y * Complex.I)) =
          CircleMethod.stdExp (α * ((a : ℝ) + d) / c_signed) *
            Complex.exp (-2 * Real.pi * α * (y + 1 / ((c : ℝ) ^ 2 * y * (u ^ 2 + 1))) -
              2 * Real.pi * Complex.I * α * (y * u + u / ((c : ℝ) ^ 2 * y * (u ^ 2 + 1)))) := by
      have hz_den : (c_signed : ℂ) * (x + y * Complex.I) + d =
          (c_signed : ℂ) * y * (u + Complex.I) := by
        have hxC : (x : ℂ) = (y : ℂ) * u - (d : ℂ) / c_signed := by
          dsimp [x]; push_cast; rfl
        rw [hxC]; field_simp [hcsC_ne]; ring
      have hz_den_ne : (c_signed : ℂ) * (x + y * Complex.I) + d ≠ 0 := by
        rw [hz_den]
        refine mul_ne_zero (mul_ne_zero hcsC_ne hyC_ne) ?_
        intro h0
        have him := congrArg Complex.im h0
        simp at him
      have huI_ne : (u : ℂ) + Complex.I ≠ 0 := by
        intro h0; have him := congrArg Complex.im h0; simp at him
      have huC_ne : ((u ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr huposR.ne'
      have hc2y_ne : ((c : ℝ) : ℂ) ^ 2 * (y : ℂ) * ((u : ℂ) ^ 2 + 1) ≠ 0 := by
        have : ((c : ℝ) ^ 2 * y * (u ^ 2 + 1) : ℝ) ≠ 0 := by positivity
        exact_mod_cast this
      have hfrac : ((a : ℂ) * (x + y * Complex.I) + b) / ((c_signed : ℂ) * (x + y * Complex.I) + d) =
          (a : ℂ) / c_signed - ((u : ℂ) - Complex.I) / (((c : ℝ) ^ 2 * y * (u ^ 2 + 1) : ℝ) : ℂ) := by
        have hdetC : (a : ℂ) * d - b * c_signed = 1 := by exact_mod_cast hdet
        have h1 : ((a : ℂ) * (x + y * Complex.I) + b) / ((c_signed : ℂ) * (x + y * Complex.I) + d) =
            (a : ℂ) / c_signed - 1 / ((c_signed : ℂ) * ((c_signed : ℂ) * (x + y * Complex.I) + d)) := by
          rw [div_sub_div _ _ hcsC_ne (mul_ne_zero hcsC_ne hz_den_ne),
            div_eq_div_iff hz_den_ne (mul_ne_zero hcsC_ne (mul_ne_zero hcsC_ne hz_den_ne))]
          linear_combination -(c_signed : ℂ) * ((c_signed : ℂ) * (x + y * Complex.I) + d) * hdetC
        rw [h1, hz_den]
        have h2 : 1 / ((c_signed : ℂ) * ((c_signed : ℂ) * y * (u + Complex.I))) =
            ((u : ℂ) - Complex.I) / (((c : ℝ) ^ 2 * y * (u ^ 2 + 1) : ℝ) : ℂ) := by
          have hu_sq : ((u : ℂ) + Complex.I) * ((u : ℂ) - Complex.I) = (u : ℂ) ^ 2 + 1 := by
            linear_combination -Complex.I_sq
          push_cast
          rw [← hcC_sq]
          have hc2y_s_ne : (c_signed : ℂ) ^ 2 * (y : ℂ) * ((u : ℂ) ^ 2 + 1) ≠ 0 := by
            rw [hcC_sq]; exact hc2y_ne
          rw [div_eq_div_iff (mul_ne_zero hcsC_ne (mul_ne_zero (mul_ne_zero hcsC_ne hyC_ne) huI_ne)) hc2y_s_ne]
          linear_combination -(c_signed : ℂ) ^ 2 * (y : ℂ) * hu_sq
        rw [h2]
      rw [hfrac, CircleMethod.stdExp_def, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hxC : (x : ℂ) = (y : ℂ) * u - (d : ℂ) / c_signed := by
        dsimp [x]; push_cast; rfl
      rw [hxC]
      push_cast
      rw [← hcC_sq]
      have hu2C_ne : (u : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast huposR.ne'
      field_simp [hcsC_ne, hyC_ne, hu2C_ne]
      ring_nf
      simp only [Complex.I_sq]
      ring
    dsimp [F, kloostermanArchIntegrand]
    calc
      (y : ℂ) *
          (((y / ((c_signed : ℝ) ^ 2 * y ^ 2 + ((c_signed : ℝ) * x + d) ^ 2) : ℝ) : ℂ) ^ w *
            Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) *
              (((a : ℂ) * (x + y * Complex.I) + b) / ((c_signed : ℂ) * (x + y * Complex.I) + d))) *
            ((y : ℂ) ^ (w + 1) *
              Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (x - y * Complex.I))) /
            (y : ℂ) ^ 2)
          = (((y : ℂ) *
                ((y / ((c_signed : ℝ) ^ 2 * y ^ 2 + ((c_signed : ℝ) * x + d) ^ 2) : ℝ) : ℂ) ^ w *
                (y : ℂ) ^ (w + 1)) / (y : ℂ) ^ 2) *
              (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) *
                (((a : ℂ) * (x + y * Complex.I) + b) / ((c_signed : ℂ) * (x + y * Complex.I) + d))) *
                Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (x - y * Complex.I))) := by ring
      _ = (((c : ℝ) : ℂ) ^ (-2 * w) * ((u ^ 2 + 1 : ℝ) : ℂ) ^ (-w)) *
            (CircleMethod.stdExp (α * ((a : ℝ) + d) / c_signed) *
              Complex.exp (-2 * Real.pi * α * (y + 1 / ((c : ℝ) ^ 2 * y * (u ^ 2 + 1))) -
                2 * Real.pi * Complex.I * α * (y * u + u / ((c : ℝ) ^ 2 * y * (u ^ 2 + 1))))) := by
            rw [hpow_fac, hexp_fac]
      _ = _ := by dsimp [c]; ring
  rw [hshift, hscale, Complex.real_smul, ← integral_const_mul]
  calc
    (∫ u : ℝ, (y : ℂ) * F (y * u - (d : ℝ) / c_signed))
        = ∫ u : ℝ, ((c : ℝ) : ℂ) ^ (-2 * w) * CircleMethod.stdExp (α * ((a : ℝ) + d) / c_signed) *
            kloostermanArchIntegrand α c w y u := integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = _ := by dsimp [c]; exact integral_const_mul _ _

/-- Polynomial growth bound for the divisor counting function: for every `ε > 0`, there exists
`C > 0` such that `τ(n) ≤ C * n ^ ε` for all `n ≥ 1`. -/
theorem card_divisors_le_const_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let P : Finset ℕ := (Finset.range (Nat.ceil ((2 : ℝ) ^ (1 / ε)) + 2)).filter Nat.Prime
  let K : ℝ := 1 + 1 / (ε * Real.log 2)
  have hK1 : 1 ≤ K := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : 0 ≤ 1 / (ε * Real.log 2) := by positivity
    linarith
  have hprime_pow : ∀ p k : ℕ, p.Prime → 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((k : ℝ) * ε) ≤ if p ∈ P then K else 1 := by
    intro p k hp hk
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hpow_pos : 0 < (p : ℝ) ^ ((k : ℝ) * ε) := by positivity
    by_cases hbig : 2 ≤ (p : ℝ) ^ ε
    · have hkpow : (k + 1 : ℝ) ≤ (p : ℝ) ^ ((k : ℝ) * ε) := by
        have h2k : (k + 1 : ℕ) ≤ 2 ^ k := Nat.lt_two_pow_self
        have h2kR : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h2k
        have hpow_le : (2 : ℝ) ^ k ≤ ((p : ℝ) ^ ε) ^ k :=
          pow_le_pow_left₀ zero_le_two hbig k
        have hrpow : ((p : ℝ) ^ ε) ^ k = (p : ℝ) ^ ((k : ℝ) * ε) := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ ε) k, ← Real.rpow_mul (by positivity), mul_comm]
        simpa [hrpow] using h2kR.trans hpow_le
      have hdiv1 : ((k + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((k : ℝ) * ε) ≤ 1 :=
        (div_le_one hpow_pos).mpr (by simpa using hkpow)
      split_ifs
      · exact hdiv1.trans hK1
      · exact hdiv1
    · push Not at hbig
      have hpP : p ∈ P := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, hp⟩
        have hlt : (p : ℝ) < (2 : ℝ) ^ (1 / ε) := by
          calc
            (p : ℝ) = ((p : ℝ) ^ ε) ^ (1 / ε) := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hε.ne', Real.rpow_one]
            _ < (2 : ℝ) ^ (1 / ε) :=
              Real.rpow_lt_rpow (by positivity) hbig (by positivity)
        have hceil : (p : ℕ) < Nat.ceil ((2 : ℝ) ^ (1 / ε)) + 2 := by
          have h1 : (p : ℝ) < ((Nat.ceil ((2 : ℝ) ^ (1 / ε)) + 2 : ℕ) : ℝ) := by
            push_cast
            linarith [Nat.le_ceil ((2 : ℝ) ^ (1 / ε))]
          exact_mod_cast h1
        exact hceil
      simp only [hpP, ↓reduceIte]
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h2exp : 1 + (k : ℝ) * ε * Real.log 2 ≤ (p : ℝ) ^ ((k : ℝ) * ε) := by
        have h2le : (2 : ℝ) ^ ((k : ℝ) * ε) ≤ (p : ℝ) ^ ((k : ℝ) * ε) :=
          Real.rpow_le_rpow zero_le_two hp2 (by positivity)
        have hexp := Real.add_one_le_exp ((k : ℝ) * ε * Real.log 2)
        have hrpow : Real.exp ((k : ℝ) * ε * Real.log 2) = (2 : ℝ) ^ ((k : ℝ) * ε) := by
          rw [mul_comm ((k : ℝ) * ε) (Real.log 2), Real.rpow_def_of_pos zero_lt_two]
        linarith
      have hnum : ((k + 1 : ℕ) : ℝ) ≤ K * (1 + (k : ℝ) * ε * Real.log 2) := by
        dsimp [K]
        have h1 : (1 / (ε * Real.log 2)) * ((k : ℝ) * ε * Real.log 2) = (k : ℝ) := by
          field_simp [hε.ne', hlog2.ne']
        have hnn : 0 ≤ (k : ℝ) * ε * Real.log 2 + 1 / (ε * Real.log 2) := by positivity
        push_cast
        nlinarith
      rw [div_le_iff₀ hpow_pos]
      exact hnum.trans (mul_le_mul_of_nonneg_left h2exp (by linarith))
  have one_le_prod_real : ∀ {s : Finset ℕ} {f : ℕ → ℝ}, (∀ q ∈ s, 1 ≤ f q) → 1 ≤ ∏ q ∈ s, f q := by
    intro s f hf
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      have h1 := hf a (Finset.mem_cons_self a s)
      have h2 := ih fun q hq => hf q (Finset.mem_cons_of_mem hq)
      nlinarith
  have hmain : ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) / (n : ℝ) ^ ε ≤ ∏ p ∈ P, (if p ∣ n then K else 1) := by
    intro n hn
    induction n using Nat.recOnPrimeCoprime with
    | zero => omega
    | prime_pow p k hp =>
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [pow_zero, Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow,
            div_one]
          exact one_le_prod_real fun q _ => by split_ifs <;> linarith
        · have hle := hprime_pow p k hp (Nat.pos_of_ne_zero hk0)
          rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, Nat.cast_pow,
            ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
          have hprod : (if p ∈ P then K else 1) ≤ ∏ q ∈ P, if q ∣ p ^ k then K else 1 := by
            by_cases hpP : p ∈ P
            · simp only [hpP, ↓reduceIte]
              rw [← Finset.mul_prod_erase P (fun q => if q ∣ p ^ k then K else 1) hpP]
              simp only [dvd_pow_self p hk0, ↓reduceIte]
              exact le_mul_of_one_le_right (by linarith)
                (one_le_prod_real fun q _ => by split_ifs <;> linarith)
            · simp only [hpP, ↓reduceIte]
              exact one_le_prod_real fun q _ => by split_ifs <;> linarith
          exact hle.trans hprod
    | coprime q₁ q₂ hq₁ hq₂ hcop ih₁ ih₂ =>
        have h1 : 1 ≤ q₁ := by omega
        have h2 : 1 ≤ q₂ := by omega
        rw [hcop.card_divisors_mul, Nat.cast_mul, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg q₁) (Nat.cast_nonneg q₂), ← div_mul_div_comm]
        have hmul := mul_le_mul (ih₁ h1) (ih₂ h2) (by positivity) (by positivity)
        refine hmul.trans_eq ?_
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hpP => ?_
        have hp : p.Prime := (Finset.mem_filter.mp hpP).2
        by_cases hd₁ : p ∣ q₁ <;> by_cases hd₂ : p ∣ q₂
        · exact absurd (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd₁ hd₂ hcop) id
        · simp [hd₁, hd₂, hp.dvd_mul]
        · simp [hd₁, hd₂, hp.dvd_mul]
        · simp [hd₁, hd₂, hp.dvd_mul]
  refine ⟨K ^ P.card, by positivity, fun n hn => ?_⟩
  have hle := hmain n hn
  have hprod_le : (∏ p ∈ P, (if p ∣ n then K else 1)) ≤ K ^ P.card := by
    have hstep : ∀ s : Finset ℕ, (∏ p ∈ s, (if p ∣ n then K else 1)) ≤ K ^ s.card := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.card_cons, pow_succ']
        have h1 : (if a ∣ n then K else 1) ≤ K := by split_ifs <;> linarith
        have h2 : 0 ≤ ∏ p ∈ s, (if p ∣ n then K else 1) :=
          Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
        exact mul_le_mul h1 ih h2 (by linarith)
    exact hstep P
  have hpos : (0 : ℝ) < (n : ℝ) ^ ε := by positivity
  exact (div_le_iff₀ hpos).mp (hle.trans hprod_le)

/-- Off-diagonal Kloosterman series on `Γ(N)` (`c` running over positive multiples of `N`,
summing both `c_signed = +c` (`eps = 1`) and `c_signed = -c` (`eps = -1`)). -/
def kloostermanSeries (N m : ℕ) [NeZero N] (w : ℂ) : ℂ :=
  ∑' c : {c : ℕ // 1 ≤ c ∧ N ∣ c},
    letI : NeZero c.1 := ⟨by have := c.2.1; omega⟩
    ((c.1 : ℝ) : ℂ) ^ (-2 * w) *
      (gammaNKloostermanSum N m m c.1 1 + gammaNKloostermanSum N m m c.1 (-1)) *
      kloostermanArchIntegral ((m : ℝ) / N) c.1 w

/-- Absolute convergence and holomorphy of `kloostermanSeries N m` on `{w : ℂ | 3 / 4 < w.re}`,
conditional on Estermann–Weil's composite Kloosterman bound. -/
theorem differentiableOn_kloostermanSeries_of_bound
    (hkloost : ∀ q : ℕ, 1 ≤ q → ∀ a b : ℤ, [NeZero q] →
      ‖stdKloostermanSum a b q‖ ≤
        (q.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Int.gcd a b) q) * Real.sqrt q)
    (N m : ℕ) [NeZero N] (hm : 1 ≤ m) :
    DifferentiableOn ℂ (kloostermanSeries N m) {w : ℂ | 3 / 4 < w.re} := by
  intro w₀ hw₀
  let σ₀ : ℝ := (w₀.re + 3 / 4) / 2
  have hσ₀ : 3 / 4 < σ₀ := by dsimp [σ₀]; linarith [show 3 / 4 < w₀.re from hw₀]
  have hσ₀_lt : σ₀ < w₀.re := by dsimp [σ₀]; linarith [show 3 / 4 < w₀.re from hw₀]
  let U : Set ℂ := {w : ℂ | σ₀ < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hw₀U : w₀ ∈ U := hσ₀_lt
  let ε : ℝ := (σ₀ - 3 / 4) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨Cτ, hCτ, hdiv⟩ := card_divisors_le_const_mul_rpow hε
  let α : ℝ := (m : ℝ) / N
  have hα : 0 < α := div_pos (by exact_mod_cast hm) (Nat.cast_pos.mpr (NeZero.pos N))
  let Carch : ℝ := (1 / (2 * Real.pi * α)) * ∫ u : ℝ, (u ^ 2 + 1) ^ (-σ₀)
  have hCarch_nn : 0 ≤ Carch := by
    have : 0 ≤ ∫ u : ℝ, (u ^ 2 + 1) ^ (-σ₀) :=
      integral_nonneg fun u => Real.rpow_nonneg (by positivity) _
    positivity
  let Kconst : ℝ := 2 * Cτ * ((N : ℝ) ^ (ε + 1 / 2)) * Real.sqrt m * Carch
  let u : {c : ℕ // 1 ≤ c ∧ N ∣ c} → ℝ := fun c => Kconst * (c.1 : ℝ) ^ (ε + 1 / 2 - 2 * σ₀)
  have hexp_lt : ε + 1 / 2 - 2 * σ₀ < -1 := by dsimp [ε]; linarith
  have hu_summable : Summable u := by
    have hnat : Summable fun c : ℕ => Kconst * (c : ℝ) ^ (ε + 1 / 2 - 2 * σ₀) :=
      (Real.summable_nat_rpow.mpr hexp_lt).mul_left Kconst
    exact (hnat.comp_injective Subtype.coe_injective).congr fun c => rfl
  have hterm_diff (c : {c : ℕ // 1 ≤ c ∧ N ∣ c}) :
      DifferentiableOn ℂ (fun w : ℂ =>
        letI : NeZero c.1 := ⟨by have := c.2.1; omega⟩
        ((c.1 : ℝ) : ℂ) ^ (-2 * w) *
          (gammaNKloostermanSum N m m c.1 1 + gammaNKloostermanSum N m m c.1 (-1)) *
          kloostermanArchIntegral α c.1 w) U := by
    have hc1 : (1 : ℝ) ≤ (c.1 : ℝ) := by exact_mod_cast c.2.1
    have hcpow : DifferentiableOn ℂ (fun w : ℂ => ((c.1 : ℝ) : ℂ) ^ (-2 * w)) U := by
      intro w _
      exact (((hasDerivAt_id w).const_mul (-2 : ℂ)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))).differentiableAt.differentiableWithinAt
    have harch : DifferentiableOn ℂ (kloostermanArchIntegral α ↑c) U := (differentiableOn_kloostermanArchIntegral hα c.2.1).mono
      (fun w (hw : σ₀ < w.re) => by change 1 / 2 < w.re; linarith : U ⊆ {w : ℂ | 1 / 2 < w.re})
    exact (hcpow.mul_const _).mul harch
  have hterm_le (c : {c : ℕ // 1 ≤ c ∧ N ∣ c}) (w : ℂ) (hw : w ∈ U) :
      ‖letI : NeZero c.1 := ⟨by have := c.2.1; omega⟩
       ((c.1 : ℝ) : ℂ) ^ (-2 * w) *
         (gammaNKloostermanSum N m m c.1 1 + gammaNKloostermanSum N m m c.1 (-1)) *
         kloostermanArchIntegral α c.1 w‖ ≤ u c := by
    let _ : NeZero c.1 := ⟨by have := c.2.1; omega⟩
    have hwσ : σ₀ < w.re := hw
    have hc_pos : (0 : ℝ) < (c.1 : ℝ) := by exact_mod_cast c.2.1
    have hc_ge1 : (1 : ℝ) ≤ (c.1 : ℝ) := by exact_mod_cast c.2.1
    have h1 : ‖((c.1 : ℝ) : ℂ) ^ (-2 * w)‖ ≤ (c.1 : ℝ) ^ (-2 * σ₀) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hc_pos]
      refine Real.rpow_le_rpow_of_exponent_le hc_ge1 ?_
      simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero, neg_mul]
      linarith
    have hm_ne : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hbd1 := norm_gammaNKloostermanSum_le_of_bound hkloost N hm_ne (m : ℤ) c.1 1
    have hbd2 := norm_gammaNKloostermanSum_le_of_bound hkloost N hm_ne (m : ℤ) c.1 (-1)
    have hNc_ge1 : 1 ≤ N * c.1 := Nat.mul_pos (NeZero.pos N) c.2.1
    have htau := hdiv (N * c.1) hNc_ge1
    have hNc_rpow : ((N * c.1 : ℕ) : ℝ) ^ ε = (N : ℝ) ^ ε * (c.1 : ℝ) ^ ε := by
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg N) (Nat.cast_nonneg c.1)]
    have hNc_sqrt : Real.sqrt (N * c.1) = Real.sqrt N * Real.sqrt c.1 :=
      Real.sqrt_mul (Nat.cast_nonneg N) _
    have hkl : ‖gammaNKloostermanSum N m m c.1 1 + gammaNKloostermanSum N m m c.1 (-1)‖ ≤
        2 * Cτ * ((N : ℝ) ^ (ε + 1 / 2)) * Real.sqrt m * (c.1 : ℝ) ^ (ε + 1 / 2) := by
      have hsqN : (N : ℝ) ^ ε * Real.sqrt N = (N : ℝ) ^ (ε + 1 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (Nat.cast_pos.mpr (NeZero.pos N))]
      have hsqC : (c.1 : ℝ) ^ ε * Real.sqrt c.1 = (c.1 : ℝ) ^ (ε + 1 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc_pos]
      have hbd_each : (((N * c.1).divisors.card : ℝ) * Real.sqrt ((m : ℤ).natAbs) * Real.sqrt (N * c.1)) ≤
          Cτ * ((N : ℝ) ^ (ε + 1 / 2)) * Real.sqrt m * (c.1 : ℝ) ^ (ε + 1 / 2) := by
        rw [Int.natAbs_natCast, hNc_sqrt]
        calc
          _ ≤ (Cτ * ((N * c.1 : ℕ) : ℝ) ^ ε) * Real.sqrt m * (Real.sqrt N * Real.sqrt c.1) := by
                gcongr
          _ = Cτ * ((N : ℝ) ^ ε * Real.sqrt N) * Real.sqrt m * ((c.1 : ℝ) ^ ε * Real.sqrt c.1) := by
                rw [hNc_rpow]; ring
          _ = _ := by rw [hsqN, hsqC]
      calc
        _ ≤ ‖gammaNKloostermanSum N m m c.1 1‖ + ‖gammaNKloostermanSum N m m c.1 (-1)‖ :=
            norm_add_le _ _
        _ ≤ _ := by linarith
    have harch : ‖kloostermanArchIntegral α c.1 w‖ ≤ Carch := by
      have hbd := norm_kloostermanArchIntegral_le hα c.2.1 (by linarith : 1 / 2 < w.re)
      refine hbd.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (by positivity) _)
        (integrable_one_add_sq_rpow (by linarith)) (Filter.Eventually.of_forall fun x => ?_)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg x]) (by linarith)
    rw [norm_mul, norm_mul]
    calc
      ‖((c.1 : ℝ) : ℂ) ^ (-2 * w)‖ *
          ‖gammaNKloostermanSum N m m c.1 1 + gammaNKloostermanSum N m m c.1 (-1)‖ *
          ‖kloostermanArchIntegral α c.1 w‖
          ≤ (c.1 : ℝ) ^ (-2 * σ₀) *
              (2 * Cτ * ((N : ℝ) ^ (ε + 1 / 2)) * Real.sqrt m * (c.1 : ℝ) ^ (ε + 1 / 2)) * Carch := by
            exact mul_le_mul (mul_le_mul h1 hkl (norm_nonneg _) (by positivity))
              harch (norm_nonneg _) (by positivity)
      _ = Kconst * ((c.1 : ℝ) ^ (ε + 1 / 2) * (c.1 : ℝ) ^ (-2 * σ₀)) := by
            dsimp [Kconst]; ring
      _ = u c := by
            dsimp [u]
            rw [← Real.rpow_add hc_pos]
            ring_nf
  have hdiffU : DifferentiableOn ℂ (kloostermanSeries N m) U :=
    Complex.differentiableOn_tsum_of_summable_norm hu_summable hterm_diff hU_open hterm_le
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hw₀U)).differentiableWithinAt

end

end Kontorovich.ApollonianLocalGlobal
