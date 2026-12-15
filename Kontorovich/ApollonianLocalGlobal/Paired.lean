module

public import Kontorovich.ApollonianLocalGlobal.PolarSupport
import Mathlib.Algebra.Group.Units.Equiv

/-! BK §5.2. Complete the paired sum without choosing an invertible diagonal
entry. At odd modulus a singular polar map causes either exact vanishing or
an inverse phase. No division by the determinant is used. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

structure PhaseData (q : ℕ) where
  A : ℤ
  B : ℤ
  C : ℤ
  n : ZMod q
  m : ZMod q

variable {q : ℕ} [NeZero q]

namespace PhaseData

def Q (f : PhaseData q) (z : ZMod q × ZMod q) : ZMod q :=
  f.A * z.1 ^ 2 + 2 * f.B * z.1 * z.2 + f.C * z.2 ^ 2

def grad (f : PhaseData q) (z : ZMod q × ZMod q) : ZMod q × ZMod q :=
  (2 * (f.A * z.1 + f.B * z.2), 2 * (f.B * z.1 + f.C * z.2))

def dual (f : PhaseData q) : ZMod q :=
  f.C * f.n ^ 2 - 2 * f.B * f.n * f.m + f.A * f.m ^ 2

def det (f : PhaseData q) : ℤ := f.A * f.C - f.B ^ 2

def sum (f : PhaseData q) (r : (ZMod q)ˣ) : ℂ :=
  complete q f.A f.B f.C r f.n f.m

def hom (f : PhaseData q) (r : (ZMod q)ˣ) : ℂ :=
  complete q f.A f.B f.C r 0 0

omit [NeZero q] in
/-- Dual value with the factor four and the sign of the middle term retained. -/
private theorem dual_eq (f : PhaseData q) (y : ZMod q × ZMod q) (h : f.grad y = (f.n,f.m)) :
    f.dual = 4 * (f.det : ZMod q) * f.Q y := by
  obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp h
  change (f.grad y).1 = f.n at h₁
  change (f.grad y).2 = f.m at h₂
  rw [dual, ← h₁, ← h₂]
  simp only [grad, det, Q, Int.cast_sub, Int.cast_mul, Int.cast_pow]
  ring

private theorem orth (u : ZMod q × ZMod q) :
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

/-- Character orthogonality turns annihilation of the radical into exact
solvability. This is valid for composite moduli and singular matrices. -/
private theorem exists_center (f : PhaseData q) (htwo : IsUnit (2 : ZMod q))
    (r : (ZMod q)ˣ) (hne : f.sum r ≠ 0) : ∃ y, f.grad y = (f.n,f.m) := by
  let χ := ZMod.stdAddChar (N := q)
  let L (w : ZMod q × ZMod q) := f.n * w.1 + f.m * w.2
  have annihilates (w : ZMod q × ZMod q) (hw : f.grad w = 0) : L w = 0 := by
    have h₁ := congrArg Prod.fst hw
    have h₂ := congrArg Prod.snd hw
    simp only [grad,Prod.fst_zero,Prod.snd_zero] at h₁ h₂
    have hz := phase_eq_zero_of_complete_ne_zero q f.A f.B f.C r f.n f.m w h₁ h₂ hne
    have hQ : f.Q w = 0 := by
      apply htwo.mul_right_inj.mp
      unfold Q
      linear_combination w.1 * h₁ + w.2 * h₂
    change (r : ZMod q) * f.Q w + f.n * w.1 + f.m * w.2 = 0 at hz
    simpa only [hQ,mul_zero,zero_add,L] using hz
  let S (y w : ZMod q × ZMod q) :=
    χ (((f.grad y).1 - f.n) * w.1 + ((f.grad y).2 - f.m) * w.2)
  have columns (w : ZMod q × ZMod q) :
      (∑ y, S y w) = if f.grad w = 0 then (q:ℂ)^2 else 0 := by
    have hS (y : ZMod q × ZMod q) : S y w =
        χ (-L w) * χ ((f.grad w).1 * y.1 + (f.grad w).2 * y.2) := by
      rw [← χ.map_add_eq_mul]
      unfold S
      congr 1
      simp only [grad, L]
      ring
    simp_rw [hS]
    rw [← Finset.mul_sum, orth]
    split
    · rename_i h
      rw [annihilates w h, neg_zero, AddChar.map_zero_eq_one, one_mul]
    · rw [mul_zero]
  by_contra! h
  have rows (y : ZMod q × ZMod q) : (∑ w, S y w) = 0 := by
    change (∑ w : ZMod q × ZMod q, χ (((f.grad y - (f.n,f.m)).1) * w.1 +
      (f.grad y - (f.n,f.m)).2 * w.2)) = 0
    exact (orth (f.grad y - (f.n,f.m))).trans (ite_eq_right (sub_ne_zero.mpr (h y)))
  have he := Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := S)
  simp_rw [rows, columns] at he
  let K := Finset.univ.filter (fun w => f.grad w = 0)
  have hK : 0 < K.card := Finset.card_pos.mpr ⟨0, by simp [K, grad]⟩
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [Finset.sum_const_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at he
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hK.ne') (pow_ne_zero 2 hq)) he.symm

/-- Completing the square gives an inverse phase even when the determinant
is a zero divisor. The center is independent of the unit numerator. -/
private theorem sum_eq_hom (f : PhaseData q) (y : ZMod q × ZMod q)
    (hy : f.grad y = (f.n,f.m)) (r : (ZMod q)ˣ) :
    f.sum r = ZMod.stdAddChar (-(f.Q y) * (↑(r⁻¹) : ZMod q)) * f.hom r := by
  let t : ZMod q := ↑(r⁻¹)
  have hr : (r:ZMod q) * t = 1 := r.mul_inv
  let z₀ := (t * y.1, t * y.2)
  let χ := ZMod.stdAddChar (N := q)
  let G := quadPhase (q := q) f.A f.B f.C r 0 0
  have hphase (z : ZMod q × ZMod q) :
      quadPhase f.A f.B f.C (r:ZMod q) f.n f.m z =
        -(f.Q y) * t + G (z + z₀) := by
    have h₁ : (f.grad y).1 = f.n := congrArg Prod.fst hy
    have h₂ : (f.grad y).2 = f.m := congrArg Prod.snd hy
    rw [← h₁, ← h₂]
    simp only [grad, Q, G, quadPhase, Prod.fst_add, Prod.snd_add, z₀]
    linear_combination -(2 * (f.A : ZMod q) * y.1 * z.1 + 2 * f.B * y.2 * z.1 +
      2 * f.B * y.1 * z.2 + 2 * f.C * y.2 * z.2 +
      t * (f.A * y.1 ^ 2 + 2 * f.B * y.1 * y.2 + f.C * y.2 ^ 2)) * hr
  have he : (∑ z, χ (G (z + z₀))) = ∑ z, χ (G z) :=
    Fintype.sum_equiv (Equiv.addRight z₀) _ _ (fun _ => rfl)
  unfold sum hom complete
  simp_rw [hphase, ZMod.stdAddChar.map_add_eq_mul]
  rw [← Finset.mul_sum, he, mul_div_assoc]

/-- Squaring a unit changes variables simultaneously in the two coordinates. -/
private theorem hom_mul_sq (f : PhaseData q) (r u : (ZMod q)ˣ) :
    f.hom (r*u^2) = f.hom r := by
  unfold hom complete
  congr 1
  refine Fintype.sum_equiv (Equiv.prodCongr u.mulLeft u.mulLeft) _ _ ?_
  intro z
  change ZMod.stdAddChar (quadPhase f.A f.B f.C (↑(r*u^2) : ZMod q) 0 0 z) =
    ZMod.stdAddChar (quadPhase f.A f.B f.C (r:ZMod q) 0 0 (u.val*z.1,u.val*z.2))
  congr 1
  simp only [quadPhase, Units.val_mul, Units.val_pow_eq_pow_val]
  ring

end PhaseData

/-- BK (5.30) with q = q₀. Retain the sign a' − a, the unit u₀ and all four
frequencies. -/
def paired (f g : PhaseData q) (u : (ZMod q)ˣ) (a : ZMod q) : ℂ :=
  ∑ r : (ZMod q)ˣ, f.sum (r*u) * star (g.sum (r*u)) * ZMod.stdAddChar (a * (r : ZMod q))

def pairWeight (f g : PhaseData q) (u r : (ZMod q)ˣ) : ℂ :=
  f.hom (r*u) * star (g.hom (r*u))

theorem pairWeight_mul_sq (f g : PhaseData q) (u r v : (ZMod q)ˣ) :
    pairWeight f g u (r*v^2) = pairWeight f g u r := by
  unfold pairWeight
  rw [mul_right_comm r (v^2), f.hom_mul_sq, g.hom_mul_sq]

/-- The nonzero paired sum is a weighted Kloosterman sum. The amplitude
is invariant on square classes, independent of all four frequencies. -/
theorem paired_reduction (f g : PhaseData q) (u : (ZMod q)ˣ)
    (a : ZMod q) (htwo : IsUnit (2 : ZMod q)) (hne : paired f g u a ≠ 0) :
    ∃ b : ZMod q,
      paired f g u a = ∑ r : (ZMod q)ˣ, pairWeight f g u r *
        ZMod.stdAddChar (a * (r : ZMod q) + b * (↑(r⁻¹) : ZMod q)) ∧
      (f.det = g.det → 4 * (f.det : ZMod q) * (u : ZMod q) * b = g.dual - f.dual) := by
  unfold paired at hne
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hf : f.sum (r*u) ≠ 0 := by intro h; simp [h] at hr
  have hg : g.sum (r*u) ≠ 0 := by intro h; simp [h] at hr
  obtain ⟨y,hy⟩ := f.exists_center htwo _ hf
  obtain ⟨z,hz⟩ := g.exists_center htwo _ hg
  refine ⟨(g.Q z - f.Q y) * (↑(u⁻¹) : ZMod q), ?_, ?_⟩
  · refine Finset.sum_congr rfl fun x _ => ?_
    let χ := ZMod.stdAddChar (N := q)
    rw [f.sum_eq_hom y hy, g.sum_eq_hom z hz, star_mul,
      ← starRingEnd_apply]; ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); erw [← AddChar.map_neg_eq_conj])
    have he : a * (x : ZMod q) + (g.Q z - f.Q y) * (↑(u⁻¹) : ZMod q) * (↑(x⁻¹) : ZMod q) =
        -(f.Q y) * (↑((x*u)⁻¹) : ZMod q) +
        (-(-(g.Q z) * (↑((x*u)⁻¹) : ZMod q))) + a * (x : ZMod q) := by
      rw [mul_inv_rev, Units.val_mul]
      ring
    rw [he, ZMod.stdAddChar.map_add_eq_mul, ZMod.stdAddChar.map_add_eq_mul]
    unfold pairWeight
    simp only [starRingEnd_apply]
    ring
  · intro hdet
    rw [g.dual_eq z hz, f.dual_eq y hy, ← hdet]
    linear_combination 4 * (f.det : ZMod q) * (g.Q z - f.Q y) * u.mul_inv

end Kontorovich.ApollonianLocalGlobal
