module

public import Kontorovich.ApollonianLocalGlobal.MinorCompletion
public import Kontorovich.ApollonianLocalGlobal.PrimePaired
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! BK (9.3)–(9.4). The real and modular shift phases both have sign
`a' - a` once the second summand is conjugated. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open CircleMethod
open scoped BigOperators

variable {q c : ℕ} [NeZero q] [NeZero c] {ι : Type*}

/-- A completed summand as in (9.3), for one form and one frequency pair. -/
def minorCompletedTerm (h : q ∣ c) (U : (ZMod q)ˣ) (β : ℝ)
    (a : ℤ) (f : PhaseData q) (L : ℂ) (r : (ZMod c)ˣ) : ℂ :=
  ZMod.stdAddChar (-(a : ZMod c) * (r : ZMod c)) * stdExp (-β * a) *
    L * f.sum (ZMod.unitsMap h r * U)

/-- Pair the real and modular shift phases while opening the square. -/
private theorem minorCompletedTerm_mul_star (h : q ∣ c) (U : (ZMod q)ˣ) (β : ℝ)
    (a a' : ℤ) (f g : PhaseData q) (L L' : ℂ) (r : (ZMod c)ˣ) :
    minorCompletedTerm h U β a f L r * star (minorCompletedTerm h U β a' g L' r) =
      (L * star L' * stdExp (β * ((a'-a : ℤ) : ℝ))) *
        (f.sum (ZMod.unitsMap h r * U) * star (g.sum (ZMod.unitsMap h r * U)) *
          ZMod.stdAddChar (((a'-a : ℤ) : ZMod c) * (r : ZMod c))) := by
  let χ := ZMod.stdAddChar (N := c)
  have hc : χ (-(a : ZMod c) * (r : ZMod c)) *
      star (χ (-(a' : ZMod c) * (r : ZMod c))) =
      χ (((a'-a : ℤ) : ZMod c) * (r : ZMod c)) := by
    change χ (-(a : ZMod c) * (r : ZMod c)) *
      (starRingEnd ℂ) (χ (-(a' : ZMod c) * (r : ZMod c))) = _
    rw [← AddChar.map_neg_eq_conj, ← χ.map_add_eq_mul]
    congr 1
    push_cast
    ring
  have hβ : stdExp (-β * a) * star (stdExp (-β * a')) =
      stdExp (β * ((a'-a : ℤ) : ℝ)) := by
    rw [star_stdExp, ← stdExp_add]
    congr 1
    push_cast
    ring
  unfold minorCompletedTerm
  simp only [star_mul]
  calc
    _ = L * star L' * (stdExp (-β*a) * star (stdExp (-β*a'))) *
        (f.sum (ZMod.unitsMap h r * U) * star (g.sum (ZMod.unitsMap h r * U)) *
          (χ (-(a : ZMod c) * (r : ZMod c)) * star (χ (-(a' : ZMod c) * (r : ZMod c))))) := by
      dsimp only [χ]
      ring
    _ = _ := by rw [hc, hβ]

/-- Exact opening of the square and sum over reduced numerators in (9.4).
The index can retain every form occurrence and every frequency pair. -/
theorem minor_square_open (h : q ∣ c) (U : (ZMod q)ˣ) (β : ℝ)
    (I : Finset ι) (a : ι → ℤ) (f : ι → PhaseData q) (L : ι → ℂ) :
    ((∑ r : (ZMod c)ˣ, ‖∑ i ∈ I, minorCompletedTerm h U β (a i) (f i) (L i) r‖^2 : ℝ) : ℂ) =
      ∑ i ∈ I, ∑ j ∈ I, (L i * star (L j) * stdExp (β * ((a j-a i : ℤ) : ℝ))) *
        pairedAt h (f i) (f j) U (a j-a i) := by
  classical
  have hnorm (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * star z := (Complex.ofReal_pow ‖z‖ 2).trans ((Complex.mul_conj' z).symm)
  simp only [Complex.ofReal_sum, hnorm, star_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum, minorCompletedTerm_mul_star]
  unfold pairedAt
  simp_rw [Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := I)]

/-- Cauchy–Schwarz in the Möbius divisor, as used in (9.3). -/
theorem minor_divisor_cauchy (D : Finset ι) (U : ℕ) (hD : D.card ≤ U)
    (μ : ι → ℂ) (hμ : ∀ i ∈ D, ‖μ i‖ ≤ 1) (F : ι → ℂ) :
    ‖∑ i ∈ D, μ i * F i‖^2 ≤ (U : ℝ) * ∑ i ∈ D, ‖F i‖^2 := by
  have hnorm : ‖∑ i ∈ D, μ i * F i‖ ≤ ∑ i ∈ D, ‖F i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hμ i hi))
  have hs : (∑ i ∈ D, ‖F i‖)^2 ≤ (D.card : ℝ) * ∑ i ∈ D, ‖F i‖^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℝ)) (fun i => ‖F i‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hD)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

/-- The shifted lattice signal for one occurrence of a form in (9.3). -/
def minorShiftedLatticeTerm (u : ℕ) (A B C a : ℤ) (θ : ℝ)
    (s t : Finset ℤ) (W : ℤ → ℤ → ℂ) : ℂ :=
  ∑ x ∈ s, ∑ y ∈ t,
    let b := (u : ℤ) * minorFirstScale u * x
    let d := (u : ℤ) * y
    W b d * stdExp (θ * ((minorLatticeQuadratic A B C b d - a : ℤ) : ℝ))

/-- Insert (9.2) into one shifted summand of (9.3). -/
private theorem minorShiftedLatticeTerm_completion (u : ℕ) (A B C a : ℤ) (β : ℝ)
    (s t : Finset ℤ) (W : ℤ → ℤ → ℂ) (r : (ZMod c)ˣ)
    (h : minorDenominator c u ∣ c) (U : (ZMod (minorDenominator c u))ˣ)
    (hU : (U : ZMod (minorDenominator c u)) = ((u^2 / (u^2).gcd c : ℕ) : ZMod _)) :
    let q₀ := minorDenominator c u
    letI : NeZero q₀ := minorDenominator_neZero c u
    minorShiftedLatticeTerm u A B C a (((r : ZMod c).val : ℝ)/c + β) s t W =
      ∑ v : ZMod q₀ × ZMod q₀, minorCompletedTerm h U β a (PhaseData.ofMinor u A B C v)
        (minorFourierWeight s t (minorWeight u A B C β W) v) r := by
  dsimp only
  let q₀ := minorDenominator c u
  let _ : NeZero q₀ := minorDenominator_neZero c u
  let n := (r : ZMod c).val
  have hn : (n : ZMod c) = (r : ZMod c) := ZMod.natCast_zmod_val _
  have hn₀ : (ZMod.unitsMap h r : ZMod q₀) = (n : ZMod q₀) := by
    change ZMod.castHom h (ZMod q₀) (r : ZMod c) = _
    rw [← hn, map_natCast]
  obtain ⟨ρ, hρ, hcomp⟩ := minor_completion c n u (ZMod.val_coe_unit_coprime r) A B C β s t W
  have hunit : ρ = ZMod.unitsMap h r * U := by
    apply Units.ext
    rw [Units.val_mul, hρ, hn₀, hU, Nat.cast_mul]
  have hshift :
      stdExp (((n : ℝ)/c + β) * -(a : ℝ)) =
        ZMod.stdAddChar (-(a : ZMod c) * (r : ZMod c)) * stdExp (-β * a) := by
    let k : ℤ := -a * (n : ℤ)
    have hk : (k : ZMod c) = -(a : ZMod c) * (r : ZMod c) := by
      simp [k, hn]
    rw [← hk, ← stdExp_div_eq_stdAddChar, ← stdExp_add]
    congr 1
    push_cast [k]
    ring
  calc
    _ = (ZMod.stdAddChar (-(a : ZMod c) * (r : ZMod c)) * stdExp (-β * a)) *
        (∑ x ∈ s, ∑ y ∈ t,
          let b := (u : ℤ) * minorFirstScale u * x
          let d := (u : ℤ) * y
          W b d * stdExp (((n : ℝ)/c + β) * (minorLatticeQuadratic A B C b d : ℝ))) := by
      unfold minorShiftedLatticeTerm
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Int.cast_sub, mul_sub, sub_eq_add_neg, ← mul_neg, stdExp_add, hshift]
      ring
    _ = _ := by
      rw [hcomp, hunit]
      simp only [Finset.mul_sum, minorCompletedTerm, mul_assoc]

/-- Sum (9.4) over the shifted lattice signals, with arbitrary form
weights and a finite index preserving multiplicity. -/
private theorem minor_lattice_square_open (u : ℕ) (β : ℝ) (s t : Finset ℤ)
    (I : Finset ι) (A B C a : ι → ℤ) (W : ι → ℤ → ℤ → ℂ)
    (h : minorDenominator c u ∣ c) (U : (ZMod (minorDenominator c u))ˣ)
    (hU : (U : ZMod (minorDenominator c u)) = ((u^2 / (u^2).gcd c : ℕ) : ZMod _)) :
    let q₀ := minorDenominator c u
    letI : NeZero q₀ := minorDenominator_neZero c u
    let L (i : ι) (v : ZMod q₀ × ZMod q₀) :=
      minorFourierWeight s t (minorWeight u (A i) (B i) (C i) β (W i)) v
    let f (i : ι) (v : ZMod q₀ × ZMod q₀) := PhaseData.ofMinor u (A i) (B i) (C i) v
    ((∑ r : (ZMod c)ˣ, ‖∑ i ∈ I, minorShiftedLatticeTerm u (A i) (B i) (C i) (a i)
        (((r : ZMod c).val : ℝ)/c + β) s t (W i)‖^2 : ℝ) : ℂ) =
      ∑ i ∈ I, ∑ v : ZMod q₀ × ZMod q₀, ∑ j ∈ I, ∑ w : ZMod q₀ × ZMod q₀,
        (L i v * star (L j w) * stdExp (β * ((a j-a i : ℤ) : ℝ))) *
          pairedAt h (f i v) (f j w) U (a j-a i) := by
  classical
  let _ : NeZero (minorDenominator c u) := minorDenominator_neZero c u
  dsimp only
  simp_rw [minorShiftedLatticeTerm_completion u _ _ _ _ β s t _ _ h U hU]
  simpa only [Finset.product_eq_sprod, Finset.sum_product] using minor_square_open h U β
    (I.product (Finset.univ : Finset (ZMod (minorDenominator c u) × ZMod (minorDenominator c u))))
    (fun p => a p.1) (fun p => PhaseData.ofMinor u (A p.1) (B p.1) (C p.1) p.2)
    (fun p => minorFourierWeight s t (minorWeight u (A p.1) (B p.1) (C p.1) β (W p.1)) p.2)

/-- The divisor and unit used in (9.3)–(9.4) are furnished by the gcd
reduction for every positive outer modulus. -/
theorem minor_conductor_unit (c u : ℕ) [NeZero c] :
    minorDenominator c u ∣ c ∧
      ∃ U : (ZMod (minorDenominator c u))ˣ,
        (U : ZMod (minorDenominator c u)) = ((u^2 / (u^2).gcd c : ℕ) : ZMod _) := by
  let g := (u^2).gcd c
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos c)
  have hc : g * minorDenominator c u = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  refine ⟨⟨g, by rw [mul_comm, hc]⟩, ?_⟩
  exact (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_div_gcd_div_gcd hg)

end Kontorovich.ApollonianLocalGlobal
