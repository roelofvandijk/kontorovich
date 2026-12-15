module

public import Kontorovich.ApollonianLocalGlobal.PoissonSplit
public import Kontorovich.ApollonianLocalGlobal.QuadraticNonstationary
public import Kontorovich.ApollonianLocalGlobal.MinorDilation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! BK Lemma 7.1, (7.4)–(7.5) with the cutoff and shifted quadratic phase.
For odd u the first coordinate is parametrized with spacing 2u, so its
cutoff and the first two quadratic coefficients are pulled back together. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open CircleMethod
open scoped FourierTransform ContDiff

/-- The smooth weight in the Poisson formula before the Fourier character. -/
def minorPoissonAmplitude (χ : OscillatoryPlane → ℂ) (X A B C β : ℝ)
    (z : OscillatoryPlane) : ℂ :=
  χ (X⁻¹ • z) * stdExp (β * (A * z 0 ^ 2 + 2 * B * z 0 * z 1 + C * z 1 ^ 2))

private theorem minorPoissonAmplitude_smooth (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (X A B C β : ℝ) :
    ContDiff ℝ ∞ (minorPoissonAmplitude χ X A B C β) := by
  have h₀ : ContDiff ℝ ∞ fun z : OscillatoryPlane ↦ z 0 :=
    (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).contDiff
  have h₁ : ContDiff ℝ ∞ fun z : OscillatoryPlane ↦ z 1 :=
    (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).contDiff
  have hQ : ContDiff ℝ ∞ fun z : OscillatoryPlane ↦
      β * (A * z 0 ^ 2 + 2 * B * z 0 * z 1 + C * z 1 ^ 2) := by fun_prop
  have hcast : ContDiff ℝ ∞ fun z : OscillatoryPlane ↦
      ((β * (A * z 0 ^ 2 + 2 * B * z 0 * z 1 + C * z 1 ^ 2) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hQ
  have hscale : ContDiff ℝ ∞ fun z : OscillatoryPlane ↦ X⁻¹ • z := by fun_prop
  unfold minorPoissonAmplitude
  simp_rw [stdExp_def]
  exact (hχ.comp hscale).mul (contDiff_const.mul hcast).cexp

private theorem minorPoissonAmplitude_compact (χ : OscillatoryPlane → ℂ)
    (hχ : HasCompactSupport χ) (X A B C β : ℝ) (hX : X ≠ 0) :
    HasCompactSupport (minorPoissonAmplitude χ X A B C β) := by
  exact (hχ.comp_smul (inv_ne_zero hX)).mul_right

private theorem minorPoissonAmplitude_fourier (χ : OscillatoryPlane → ℂ)
    (X A B C β : ℝ) (ξ : OscillatoryPlane) :
    𝓕 (minorPoissonAmplitude χ X A B C β) ξ = bkQuadraticIntegral χ X A B C β ξ := by
  unfold minorPoissonAmplitude
  simpa only [stdExp_def] using (bkQuadraticIntegral_eq_fourier χ X A B C β ξ).symm

private theorem minorPoisson_rational_phase (q r u : ℕ) [NeZero q] (A B C x y : ℤ) :
    let q₀ := minorDenominator q u
    letI : NeZero q₀ := minorDenominator_neZero q u
    let u₀ := u^2 / (u^2).gcd q
    stdExp (((r : ℝ) / q) *
      (minorLatticeQuadratic A B C ((u : ℤ)*x) ((u : ℤ)*y) : ℝ)) =
      ZMod.stdAddChar (quadPhase A B C ((r*u₀ : ℕ) : ZMod q₀) 0 0 (x, y)) := by
  dsimp only
  let g := (u^2).gcd q
  let q₀ := minorDenominator q u
  let u₀ := u^2 / g
  let _ : NeZero q₀ := minorDenominator_neZero q u
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  have hq : g * q₀ = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hu : g * u₀ = u^2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hqR : (g : ℝ) * (q₀ : ℝ) = (q : ℝ) := by exact_mod_cast hq
  have huR : (g : ℝ) * (u₀ : ℝ) = (u : ℝ)^2 := by exact_mod_cast hu
  have hratio : (r : ℝ)/q * (u : ℝ)^2 = (r : ℝ)*u₀/q₀ := by
    rw [← hqR, ← huR]
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
    have hq₀R : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q₀)
    field_simp
  let k := minorLatticeQuadratic A B C x y
  have hk : minorLatticeQuadratic A B C ((u : ℤ)*x) ((u : ℤ)*y) = (u : ℤ)^2 * k := by
    dsimp [k, minorLatticeQuadratic]
    ring
  change _ = ZMod.stdAddChar (quadPhase A B C ((r*u₀ : ℕ) : ZMod q₀) 0 0 (x, y))
  have hmod : quadPhase A B C ((r*u₀ : ℕ) : ZMod q₀) 0 0 (x, y) =
      ((r*u₀ : ℕ) : ZMod q₀) * (k : ZMod q₀) := by
    simp [quadPhase, k, minorLatticeQuadratic]
  rw [hk, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← mul_assoc, hratio, hmod]
  calc
    _ = stdExp (((((r*u₀ : ℕ) : ℤ) * k : ℤ) : ℝ) / q₀) := by
      congr 1
      push_cast
      ring
    _ = _ := by rw [stdExp_div_eq_stdAddChar, Int.cast_mul, Int.cast_natCast]

/-- BK Lemma 7.1, (7.4)–(7.5) applied after the parity reparametrization. The cutoff
is specified on the reparametrized coordinates. For the paper's cutoff
Υ(x/X)Υ(y/X), take χ(z) = Υ(s z₀)Υ(z₁) with s = minorFirstScale u. -/
private theorem minor_poisson_bk (q r u : ℕ) [NeZero q] (hu : 0 < u)
    (A B C a : ℤ) (X β : ℝ) (hX : 0 < X)
    (χ : OscillatoryPlane → ℂ) (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ) :
    let q₀ := minorDenominator q u
    letI : NeZero q₀ := minorDenominator_neZero q u
    let u₀ := u^2 / (u^2).gcd q
    let s := minorFirstScale u
    (∑' t : Fin 2 → ℤ, χ (X⁻¹ • ((u : ℝ) • integerCoordinates t)) *
      stdExp (((r : ℝ)/q + β) *
        ((minorLatticeQuadratic A B C ((u : ℤ)*s*t 0) ((u : ℤ)*t 1) - a : ℤ) : ℝ))) =
      (stdExp (-(((r : ℝ)/q + β) * a)) * ((u : ℂ)^2)⁻¹) *
        ∑' n : Fin 2 → ℤ,
          bkQuadraticIntegral χ X ((A * s^2 : ℤ) : ℝ) ((B * s : ℤ) : ℝ) C β
            ((u * (q₀ : ℝ))⁻¹ • integerCoordinates n) *
          complete q₀ (A * s^2) (B * s) C ((r*u₀ : ℕ) : ZMod q₀) (n 0) (n 1) := by
  dsimp only
  let q₀ := minorDenominator q u
  let u₀ := u^2 / (u^2).gcd q
  let _ : NeZero q₀ := minorDenominator_neZero q u
  let s := minorFirstScale u
  let A' := A * s^2
  let B' := B * s
  let F := minorPoissonAmplitude χ X (A' : ℝ) (B' : ℝ) C β
  let W (t : Fin 2 → ℤ) :=
    ZMod.stdAddChar (quadPhase A' B' C ((r*u₀ : ℕ) : ZMod q₀) 0 0 (t 0, t 1)) *
      F ((u : ℝ) • integerCoordinates t)
  let S := stdExp (-(((r : ℝ)/q + β) * a))
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  have H := poisson_signal_bk A' B' C ((r*u₀ : ℕ) : ZMod q₀) F
    (minorPoissonAmplitude_smooth χ hχ X _ _ _ β)
    (minorPoissonAmplitude_compact χ hcompact X _ _ _ β hX.ne') u hu'
  change (∑' t, W t) = _ at H
  have hterm (t : Fin 2 → ℤ) :
      χ (X⁻¹ • ((u : ℝ) • integerCoordinates t)) *
        stdExp (((r : ℝ)/q + β) *
          ((minorLatticeQuadratic A B C ((u : ℤ)*s*t 0) ((u : ℤ)*t 1) - a : ℤ) : ℝ)) =
        S * W t := by
    have hpoly : minorLatticeQuadratic A B C ((u : ℤ)*s*t 0) ((u : ℤ)*t 1) =
        minorLatticeQuadratic A' B' C ((u : ℤ)*t 0) ((u : ℤ)*t 1) := by
      dsimp [A', B', minorLatticeQuadratic]
      ring
    let K := minorLatticeQuadratic A' B' C ((u : ℤ)*t 0) ((u : ℤ)*t 1)
    have hQ : β * (K : ℝ) = β * ((A' : ℝ) * (((u : ℝ) • integerCoordinates t) 0)^2 +
        2 * (B' : ℝ) * (((u : ℝ) • integerCoordinates t) 0) *
          (((u : ℝ) • integerCoordinates t) 1) +
        (C : ℝ) * (((u : ℝ) • integerCoordinates t) 1)^2) := by
      simp only [K, minorLatticeQuadratic, Int.cast_add, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat, Int.cast_natCast, PiLp.smul_apply, smul_eq_mul, integerCoordinates]
    have hphase := minorPoisson_rational_phase q r u A' B' C (t 0) (t 1)
    change stdExp (((r : ℝ)/q) * (K : ℝ)) = _ at hphase
    rw [hpoly, Int.cast_sub, mul_sub, sub_eq_add_neg, stdExp_add, add_mul, stdExp_add, hphase, hQ]
    dsimp only [W, S, F, minorPoissonAmplitude]
    ring
  trans ∑' t, S * W t
  · exact tsum_congr hterm
  rw [tsum_mul_left, H, ← mul_assoc]
  (simp only [F, minorPoissonAmplitude_fourier, Complex.ofReal_natCast]; dsimp only [Kontorovich.ApollonianLocalGlobal.integerCoordinates])

/-- One archimedean coefficient in the Poisson formula, including its
Jacobian. The integral is in the coordinates parametrizing the lattice. -/
def minorPoissonWeight (χ : OscillatoryPlane → ℂ) (X : ℝ)
    (q₀ u : ℕ) (A B C : ℤ) (β : ℝ) (n : Fin 2 → ℤ) : ℂ :=
  ((u : ℂ)^2)⁻¹ *
    bkQuadraticIntegral χ X ((A * (minorFirstScale u)^2 : ℤ) : ℝ)
      ((B * minorFirstScale u : ℤ) : ℝ) C β ((u * (q₀ : ℝ))⁻¹ • integerCoordinates n)

/-- Poisson expansion in the same terms used by the paired square.
The local unit comes from the gcd reduction of the outer denominator. -/
theorem minor_poisson_completed_terms {c : ℕ} [NeZero c] (u : ℕ) (hu : 0 < u)
    (A B C a : ℤ) (X β : ℝ) (hX : 0 < X)
    (χ : OscillatoryPlane → ℂ) (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ)
    (r : (ZMod c)ˣ)
    (h : minorDenominator c u ∣ c) (U : (ZMod (minorDenominator c u))ˣ)
    (hU : (U : ZMod (minorDenominator c u)) = ((u^2 / (u^2).gcd c : ℕ) : ZMod _)) :
    let q₀ := minorDenominator c u
    letI : NeZero q₀ := minorDenominator_neZero c u
    (∑' t : Fin 2 → ℤ, χ (X⁻¹ • ((u : ℝ) • integerCoordinates t)) *
      stdExp ((((r : ZMod c).val : ℝ)/c + β) *
        ((minorLatticeQuadratic A B C ((u : ℤ)*minorFirstScale u*t 0) ((u : ℤ)*t 1) - a : ℤ) : ℝ))) =
      ∑' n : Fin 2 → ℤ, minorCompletedTerm h U β a
        (PhaseData.ofMinor u A B C (n 0, n 1)) (minorPoissonWeight χ X q₀ u A B C β n) r := by
  dsimp only
  let q₀ := minorDenominator c u
  let _ : NeZero q₀ := minorDenominator_neZero c u
  let v := (r : ZMod c).val
  have hv : (v : ZMod c) = (r : ZMod c) := ZMod.natCast_zmod_val _
  have hv₀ : (ZMod.unitsMap h r : ZMod q₀) = (v : ZMod q₀) := by
    change ZMod.castHom h (ZMod q₀) (r : ZMod c) = _
    rw [← hv, map_natCast]
  have hunit : ((ZMod.unitsMap h r * U : (ZMod q₀)ˣ) : ZMod q₀) =
      ((v * (u^2 / (u^2).gcd c) : ℕ) : ZMod q₀) := by
    rw [Units.val_mul, hv₀, hU, Nat.cast_mul]
  have hshift :
      stdExp (-(((v : ℝ)/c + β) * a)) =
        ZMod.stdAddChar (-(a : ZMod c) * (r : ZMod c)) * stdExp (-β * a) := by
    let k : ℤ := -a * (v : ℤ)
    have hk : (k : ZMod c) = -(a : ZMod c) * (r : ZMod c) := by
      simp [k, hv]
    rw [← hk, ← stdExp_div_eq_stdAddChar, ← stdExp_add]
    congr 1
    push_cast [k]
    ring
  have H := minor_poisson_bk c v u hu A B C a X β hX χ hχ hcompact
  rw [hshift] at H
  refine H.trans ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold minorCompletedTerm minorPoissonWeight PhaseData.ofMinor PhaseData.sum
  rw [hunit]
  ring

/-- Exact paired square for any retained Poisson frequencies and form
occurrences. Integer frequencies with the same residue remain distinct. -/
theorem minor_poisson_square_open {c : ℕ} [NeZero c] (u : ℕ) (X β : ℝ) {ι : Type*}
    (I : Finset (ι × (Fin 2 → ℤ))) (A B C a : ι → ℤ) (χ : ι → OscillatoryPlane → ℂ)
    (h : minorDenominator c u ∣ c) (U : (ZMod (minorDenominator c u))ˣ) :
    let q₀ := minorDenominator c u
    letI : NeZero q₀ := minorDenominator_neZero c u
    let f (i : ι × (Fin 2 → ℤ)) := PhaseData.ofMinor u (A i.1) (B i.1) (C i.1) (i.2 0, i.2 1)
    let L (i : ι × (Fin 2 → ℤ)) := minorPoissonWeight (χ i.1) X q₀ u (A i.1) (B i.1) (C i.1) β i.2
    ((∑ r : (ZMod c)ˣ, ‖∑ i ∈ I, minorCompletedTerm h U β (a i.1) (f i) (L i) r‖^2 : ℝ) : ℂ) =
      ∑ i ∈ I, ∑ j ∈ I, (L i * star (L j) * stdExp (β * ((a j.1-a i.1 : ℤ) : ℝ))) *
        pairedAt h (f i) (f j) U (a j.1-a i.1) := by
  let _ : NeZero (minorDenominator c u) := minorDenominator_neZero c u
  dsimp only
  exact minor_square_open h U β I (fun i => a i.1)
    (fun i => PhaseData.ofMinor u (A i.1) (B i.1) (C i.1) (i.2 0, i.2 1))
    (fun i => minorPoissonWeight (χ i.1) X (minorDenominator c u) u (A i.1) (B i.1) (C i.1) β i.2)

/-- The paired square in terms of the original forms. A retained frequency
has at most two undilated preimages, by `minorPreimages_card`. -/
private theorem minor_poisson_square_preimages {c : ℕ} [NeZero c] (u : ℕ) (X β : ℝ) {ι : Type*}
    (I : Finset (ι × (Fin 2 → ℤ))) (A B C a : ι → ℤ) (χ : ι → OscillatoryPlane → ℂ)
    (h : minorDenominator c u ∣ c) (U : (ZMod (minorDenominator c u))ˣ) :
    let q₀ := minorDenominator c u
    letI : NeZero q₀ := minorDenominator_neZero c u
    let v (i : ι × (Fin 2 → ℤ)) : ZMod q₀ × ZMod q₀ := (i.2 0, i.2 1)
    let L (i : ι × (Fin 2 → ℤ)) := minorPoissonWeight (χ i.1) X q₀ u (A i.1) (B i.1) (C i.1) β i.2
    ((∑ r : (ZMod c)ˣ, ‖∑ i ∈ I, minorCompletedTerm h U β (a i.1)
        (PhaseData.ofMinor u (A i.1) (B i.1) (C i.1) (v i)) (L i) r‖^2 : ℝ) : ℂ) =
      ∑ i ∈ I, ∑ j ∈ I, (L i * star (L j) * stdExp (β * ((a j.1-a i.1 : ℤ) : ℝ))) *
        (∑ w ∈ minorPreimages u (v i), ∑ w' ∈ minorPreimages u (v j),
          pairedAt h (minorOriginal (A i.1) (B i.1) (C i.1) w)
            (minorOriginal (A j.1) (B j.1) (C j.1) w') U (a j.1-a i.1)) := by
  let _ : NeZero (minorDenominator c u) := minorDenominator_neZero c u
  dsimp only
  rw [minor_poisson_square_open u X β I A B C a χ h U]
  simp_rw [minor_paired_preimages]

private theorem summable_norm_minorPoissonWeight (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ) (X : ℝ) (hX : 0 < X)
    (q₀ u : ℕ) (hq₀ : 0 < q₀) (hu : 0 < u) (A B C : ℤ) (β : ℝ) :
    Summable fun n : Fin 2 → ℤ ↦ ‖minorPoissonWeight χ X q₀ u A B C β n‖ := by
  let F := minorPoissonAmplitude χ X (↑(A * minorFirstScale u ^ 2) : ℝ)
    (↑(B * minorFirstScale u) : ℝ) C β
  have hc : HasCompactSupport F := minorPoissonAmplitude_compact χ hcompact X _ _ _ β hX.ne'
  have hs : ContDiff ℝ ∞ F := minorPoissonAmplitude_smooth χ hχ X _ _ _ β
  have hp : 0 < (u : ℝ) * (q₀ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr hq₀)
  have h : Summable (fun n : Fin 2 → ℤ ↦ ‖𝓕 F (((u : ℝ) * (q₀ : ℝ))⁻¹ • integerCoordinates n)‖) :=
    summable_norm_fourier_integer_coordinates (hc.toSchwartzMap hs) _ hp
  refine (h.mul_left ‖((u : ℂ)^2)⁻¹‖).congr fun n => ?_
  rw [minorPoissonWeight, norm_mul, ← minorPoissonAmplitude_fourier]

/-- Truncating the Poisson series costs at most the sum of the discarded
archimedean coefficients. This estimate holds at each reduced numerator. -/
theorem minor_poisson_tail_le {c q₀ : ℕ} [NeZero c] [NeZero q₀]
    (χ : OscillatoryPlane → ℂ) (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ)
    (X : ℝ) (hX : 0 < X) (u : ℕ) (hu : 0 < u) (A B C a : ℤ) (β : ℝ)
    (h : q₀ ∣ c) (U : (ZMod q₀)ˣ) (r : (ZMod c)ˣ) (J : Finset (Fin 2 → ℤ)) :
    let L := minorPoissonWeight χ X q₀ u A B C β
    let G (n : Fin 2 → ℤ) := minorCompletedTerm h U β a
      (PhaseData.ofMinor u A B C (n 0, n 1)) (L n) r
    ‖(∑' n, G n) - ∑ n ∈ J, G n‖ ≤ ∑' n : {n // n ∉ J}, ‖L n‖ := by
  dsimp only
  let L := minorPoissonWeight χ X q₀ u A B C β
  let G (n : Fin 2 → ℤ) := minorCompletedTerm h U β a
    (PhaseData.ofMinor u A B C (n 0, n 1)) (L n) r
  change ‖(∑' n, G n) - ∑ n ∈ J, G n‖ ≤ ∑' n : {n // n ∉ J}, ‖L n‖
  have hL : Summable fun n => ‖L n‖ :=
    summable_norm_minorPoissonWeight χ hχ hcompact X hX q₀ u (NeZero.pos _) hu A B C β
  have hbound (n : Fin 2 → ℤ) : ‖G n‖ ≤ ‖L n‖ := by
    let f : PhaseData q₀ := PhaseData.ofMinor u A B C (n 0, n 1)
    let w := ZMod.unitsMap h r * U
    have hc : ‖f.sum w‖ ≤ 1 := by
      unfold PhaseData.sum complete
      rw [norm_div, norm_pow, Complex.norm_natCast, div_le_one (pow_pos (Nat.cast_pos.mpr (NeZero.pos q₀)) 2)]
      exact (norm_sum_le _ _).trans_eq (by simp [ZMod.stdAddChar_apply, Circle.norm_coe,
        Fintype.card_prod, ZMod.card, pow_two])
    have hβ : ‖stdExp (-β * a)‖ = 1 := by
      simp [stdExp_def, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    change ‖minorCompletedTerm h U β a f (L n) r‖ ≤ _
    unfold minorCompletedTerm
    simp only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, hβ, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hc
  have hG : Summable fun n => ‖G n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hL
  rw [← hG.of_norm.sum_add_tsum_subtype_compl J, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm (hG.subtype _)).trans
    ((hG.subtype _).tsum_le_tsum (fun n => hbound n) (hL.subtype _))

end Kontorovich.ApollonianLocalGlobal
