module

public import Kontorovich.ApollonianLocalGlobal.Paired
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

/-! BK (9.1)–(9.2). Finite Fourier completion for arbitrary complex weights
on a box of integer lattice points. The signs in the two linear phases are opposite. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open CircleMethod
open scoped BigOperators

variable {q : ℕ} [NeZero q]

theorem completion_orthogonality (u : ZMod q × ZMod q) :
    (∑ z : ZMod q × ZMod q, ZMod.stdAddChar (u.1*z.1 + u.2*z.2)) =
      if u = 0 then (q : ℂ)^2 else 0 := by
  let χ := ZMod.stdAddChar (N := q)
  have ho (a : ZMod q) :
      (∑ z : ZMod q, χ (a * z)) = if a = 0 then (q:ℂ) else 0 := by
    let ψ := χ.mulShift a
    have hz : ψ = 0 ↔ a = 0 := by
      constructor
      · intro h
        exact ZMod.injective_stdAddChar (by simpa [ψ,χ] using DFunLike.congr_fun h (1:ZMod q))
      · rintro rfl
        simp [ψ, AddChar.one_eq_zero]
    change (∑ z, ψ z) = _
    rw [ψ.sum_eq_ite, ZMod.card]
    simp only [hz]
  change (∑ z : ZMod q × ZMod q, χ (u.1*z.1 + u.2*z.2)) = _
  rw [Fintype.sum_prod_type]
  simp only [χ.map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ho,
    Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  split_ifs <;> simp_all [pow_two]

/-- Fourier inversion of the quadratic phase using the normalized sum (5.25). -/
theorem PhaseData.completion (f : PhaseData q) (r : (ZMod q)ˣ)
    (z : ZMod q × ZMod q) :
    ZMod.stdAddChar ((r : ZMod q) * f.Q z) =
      ∑ v : ZMod q × ZMod q, ({ f with n := v.1, m := v.2 }).sum r *
        ZMod.stdAddChar (-(v.1*z.1 + v.2*z.2)) := by
  classical
  let χ := ZMod.stdAddChar (N := q)
  let c : ℂ := (q : ℂ)^2
  have hc : c ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hphase (v w : ZMod q × ZMod q) :
      χ (quadPhase f.A f.B f.C r v.1 v.2 w) * χ (-(v.1*z.1 + v.2*z.2)) =
        χ ((r : ZMod q) * f.Q w) * χ ((w-z).1*v.1 + (w-z).2*v.2) := by
    rw [← χ.map_add_eq_mul, ← χ.map_add_eq_mul]
    congr 1
    simp only [quadPhase, PhaseData.Q, Prod.fst_sub, Prod.snd_sub]
    ring
  change χ ((r : ZMod q) * f.Q z) =
    ∑ v : ZMod q × ZMod q, (∑ w : ZMod q × ZMod q,
      χ (quadPhase f.A f.B f.C r v.1 v.2 w)) / c * χ (-(v.1*z.1 + v.2*z.2))
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul, hphase, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_comm]
  have horth (w : ZMod q × ZMod q) :
      (∑ v : ZMod q × ZMod q, χ ((w-z).1*v.1 + (w-z).2*v.2)) =
        if w = z then c else 0 := by
    simpa only [sub_eq_zero] using completion_orthogonality (w-z)
  simp_rw [← Finset.mul_sum, horth]
  simp [mul_ite, hc]

/-- The lattice Fourier weight in (9.1), acting on the weight that already
contains the archimedean quadratic phase. -/
def minorFourierWeight (s t : Finset ℤ) (W : ℤ → ℤ → ℂ)
    (v : ZMod q × ZMod q) : ℂ :=
  ∑ x ∈ s, ∑ y ∈ t, W x y *
    ZMod.stdAddChar (-(v.1*(x : ZMod q) + v.2*(y : ZMod q)))

/-- The finite completion identity (9.2), before inserting the explicit
archimedean phase into the lattice weight. -/
private theorem PhaseData.lattice_completion (f : PhaseData q) (r : (ZMod q)ˣ)
    (s t : Finset ℤ) (W : ℤ → ℤ → ℂ) :
    (∑ x ∈ s, ∑ y ∈ t, W x y * ZMod.stdAddChar ((r : ZMod q) * f.Q (x, y))) =
      ∑ v : ZMod q × ZMod q, minorFourierWeight s t W v *
        ({ f with n := v.1, m := v.2 }).sum r := by
  classical
  simp_rw [f.completion r, Finset.mul_sum]
  unfold minorFourierWeight
  simp_rw [Finset.sum_comm (s := t) (t := Finset.univ)]
  rw [Finset.sum_comm (s := s) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro v hv
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  ring

/-- The first coordinate has spacing `u` for even `u` and `2u` for odd `u`. -/
def minorFirstScale (u : ℕ) : ℤ := if 2 ∣ u then 1 else 2

/-- The integer quadratic form evaluated at the physical lattice point. -/
def minorLatticeQuadratic (A B C x y : ℤ) : ℤ :=
  A*x^2 + 2*B*x*y + C*y^2

/-- The modular quadratic form after reparametrizing the parity of the first
lattice coordinate. For odd `u` the coefficients are `4A, 2B, C`. -/
def PhaseData.ofMinor (u : ℕ) (A B C : ℤ) (v : ZMod q × ZMod q) : PhaseData q :=
  ⟨A * (minorFirstScale u)^2, B * minorFirstScale u, C, v.1, v.2⟩

/-- The reduced denominator of `u²/q` in §7. -/
def minorDenominator (q u : ℕ) : ℕ := q / (u^2).gcd q

theorem minorDenominator_neZero (q u : ℕ) [NeZero q] :
    NeZero (minorDenominator q u) := by
  let g := (u^2).gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  have hgq : g ≤ q := Nat.le_of_dvd (NeZero.pos q) (Nat.gcd_dvd_right _ _)
  exact ⟨(Nat.div_pos hgq hg).ne'⟩

/-- BK (9.1) with arbitrary complex weights at the physical lattice points.
The negative modular frequency represents `e(-(nx+my)/q₀)`. -/
def minorWeight (u : ℕ) (A B C : ℤ) (β : ℝ) (W : ℤ → ℤ → ℂ) (x y : ℤ) : ℂ :=
  let a := (u : ℤ) * minorFirstScale u * x
  let b := (u : ℤ) * y
  W a b * stdExp (β * (minorLatticeQuadratic A B C a b : ℝ))

/-- BK (9.2) with the reduced denominator and numerator supplied by
`gcd(u²,q)`. Both parities are included in the box parameterization. -/
theorem minor_completion (q r u : ℕ) [NeZero q] (hr : r.Coprime q)
    (A B C : ℤ) (β : ℝ) (s t : Finset ℤ) (W : ℤ → ℤ → ℂ) :
    let q₀ := minorDenominator q u
    letI : NeZero q₀ := minorDenominator_neZero q u
    let u₀ := u^2 / (u^2).gcd q
    ∃ ρ : (ZMod q₀)ˣ, (ρ : ZMod q₀) = ((r*u₀ : ℕ) : ZMod q₀) ∧
      (∑ x ∈ s, ∑ y ∈ t,
        let a := (u : ℤ) * minorFirstScale u * x
        let b := (u : ℤ) * y
        W a b * stdExp (((r : ℝ)/q + β) * (minorLatticeQuadratic A B C a b : ℝ))) =
      ∑ v : ZMod q₀ × ZMod q₀,
        minorFourierWeight s t (minorWeight u A B C β W) v *
          (PhaseData.ofMinor u A B C v).sum ρ := by
  classical
  dsimp only
  let g := (u^2).gcd q
  let q₀ := minorDenominator q u
  let u₀ := u^2 / g
  let _ : NeZero q₀ := minorDenominator_neZero q u
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  have hq : g * q₀ = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hu : g * u₀ = u^2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hcop : u₀.Coprime q₀ := Nat.coprime_div_gcd_div_gcd hg
  have hdvd : q₀ ∣ q := ⟨g, by rw [mul_comm, hq]⟩
  have hr₀ : (r*u₀).Coprime q₀ := (hr.coprime_dvd_right hdvd).mul_left hcop
  obtain ⟨ρ, hρ⟩ := (ZMod.isUnit_iff_coprime (r*u₀) q₀).mpr hr₀
  refine ⟨ρ, hρ, ?_⟩
  let f : PhaseData q₀ := PhaseData.ofMinor u A B C (0, 0)
  have hqR : (g : ℝ) * (q₀ : ℝ) = (q : ℝ) := by exact_mod_cast hq
  have huR : (g : ℝ) * (u₀ : ℝ) = (u : ℝ)^2 := by exact_mod_cast hu
  have hratio : (r : ℝ)/q * (u : ℝ)^2 = (r : ℝ)*u₀/q₀ := by
    rw [← hqR, ← huR]
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
    have hq₀R : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q₀)
    field_simp
  have hchar (x y : ℤ) :
      stdExp ((r : ℝ)/q *
        (minorLatticeQuadratic A B C ((u : ℤ) * minorFirstScale u * x) ((u : ℤ)*y) : ℝ)) =
        ZMod.stdAddChar ((ρ : ZMod q₀) * f.Q (x, y)) := by
    let k := minorLatticeQuadratic A B C (minorFirstScale u*x) y
    have hk : minorLatticeQuadratic A B C ((u : ℤ) * minorFirstScale u * x) ((u : ℤ)*y) =
        (u : ℤ)^2 * k := by
      dsimp [k, minorLatticeQuadratic]
      ring
    have hmod : f.Q (x,y) = (k : ZMod q₀) := by
      simp only [f, PhaseData.ofMinor, PhaseData.Q, k, minorLatticeQuadratic,
        Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      ring
    rw [hk, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← mul_assoc, hratio, hρ, hmod]
    calc
      _ = stdExp (((((r*u₀ : ℕ) : ℤ) * k : ℤ) : ℝ) / q₀) := by
        congr 1
        push_cast
        ring
      _ = _ := by rw [stdExp_div_eq_stdAddChar, Int.cast_mul, Int.cast_natCast]
  trans ∑ x ∈ s, ∑ y ∈ t, minorWeight u A B C β W x y *
    ZMod.stdAddChar ((ρ : ZMod q₀) * f.Q (x,y))
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    dsimp only [minorWeight]
    rw [add_mul, stdExp_add, hchar]
    ring
  · exact f.lattice_completion ρ s t _

/-- The residue-class frequency written with the representatives used in (9.1). -/
private theorem minorFourierWeight_eq_stdExp (s t : Finset ℤ) (W : ℤ → ℤ → ℂ)
    (v : ZMod q × ZMod q) :
    minorFourierWeight s t W v =
      ∑ x ∈ s, ∑ y ∈ t, W x y *
        stdExp (-(((v.1.val : ℝ) * x + (v.2.val : ℝ) * y) / q)) := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  let k : ℤ := -((v.1.val : ℤ)*x + (v.2.val : ℤ)*y)
  have hk : (k : ZMod q) = -(v.1*(x : ZMod q) + v.2*(y : ZMod q)) := by
    simp [k]
  rw [← hk, ← stdExp_div_eq_stdAddChar]
  congr 1
  push_cast [k]
  ring

end Kontorovich.ApollonianLocalGlobal
