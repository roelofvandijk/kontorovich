module

public import Kontorovich.ApollonianLocalGlobal.Conductor
public import Kontorovich.ApollonianLocalGlobal.DyadicStationary
import Mathlib.RingTheory.Nilpotent.Basic

noncomputable section
@[expose] public section

namespace Kontorovich.ApollonianLocalGlobal

namespace PhaseData

variable {q : ℕ} [NeZero q]

/-- The undoubled symmetric matrix acting on a residue vector. -/
def matrixAction (f : PhaseData q) (z : ZMod q × ZMod q) : ZMod q × ZMod q :=
  (f.A * z.1 + f.B * z.2, f.B * z.1 + f.C * z.2)

private theorem dot_orth (u : ZMod q × ZMod q) :
    (∑ z : ZMod q × ZMod q, ZMod.stdAddChar (u.1*z.1 + u.2*z.2)) =
      if u = 0 then (q : ℂ)^2 else 0 := by
  let χ := ZMod.stdAddChar (N := q)
  have ho (a : ZMod q) :
      (∑ z : ZMod q, χ (a * z)) = if a = 0 then (q : ℂ) else 0 := by
    let ψ := χ.mulShift a
    have hz : ψ = 0 ↔ a = 0 := by
      constructor
      · intro h
        exact ZMod.injective_stdAddChar (by simpa [ψ, χ] using DFunLike.congr_fun h (1 : ZMod q))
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

/-- Nonvanishing gives an undoubled center, including when a doubled center
does not exist. This keeps the linear obstruction at modulus two. -/
private theorem exists_matrix_center (f : PhaseData q) (r : (ZMod q)ˣ) (hne : f.sum r ≠ 0) :
    ∃ y, f.matrixAction y = (f.n, f.m) := by
  let χ := ZMod.stdAddChar (N := q)
  let L (w : ZMod q × ZMod q) := f.n * w.1 + f.m * w.2
  have annihilates (w : ZMod q × ZMod q) (hw : f.matrixAction w = 0) : L w = 0 := by
    have h₁ := congrArg Prod.fst hw
    have h₂ := congrArg Prod.snd hw
    simp only [matrixAction, Prod.fst_zero, Prod.snd_zero] at h₁ h₂
    have hz := phase_eq_zero_of_complete_ne_zero q f.A f.B f.C r f.n f.m w
      (by rw [h₁, mul_zero]) (by rw [h₂, mul_zero]) hne
    have hQ : f.Q w = 0 := by
      unfold Q
      linear_combination w.1 * h₁ + w.2 * h₂
    change (r : ZMod q) * f.Q w + f.n * w.1 + f.m * w.2 = 0 at hz
    simpa only [hQ, mul_zero, zero_add, L] using hz
  let S (y w : ZMod q × ZMod q) :=
    χ (((f.matrixAction y).1 - f.n) * w.1 + ((f.matrixAction y).2 - f.m) * w.2)
  have columns (w : ZMod q × ZMod q) :
      (∑ y, S y w) = if f.matrixAction w = 0 then (q : ℂ)^2 else 0 := by
    have hS (y : ZMod q × ZMod q) : S y w =
        χ (-L w) * χ ((f.matrixAction w).1 * y.1 + (f.matrixAction w).2 * y.2) := by
      rw [← χ.map_add_eq_mul]
      unfold S
      congr 1
      simp only [matrixAction, L]
      ring
    simp_rw [hS]
    rw [← Finset.mul_sum, dot_orth]
    split
    · rename_i h
      rw [annihilates w h, neg_zero, AddChar.map_zero_eq_one, one_mul]
    · rw [mul_zero]
  by_contra! h
  have rows (y : ZMod q × ZMod q) : (∑ w, S y w) = 0 := by
    change (∑ w : ZMod q × ZMod q, χ (((f.matrixAction y - (f.n,f.m)).1) * w.1 +
      (f.matrixAction y - (f.n,f.m)).2 * w.2)) = 0
    exact (dot_orth (f.matrixAction y - (f.n,f.m))).trans (ite_eq_right (sub_ne_zero.mpr (h y)))
  have he := Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := S)
  simp_rw [rows, columns] at he
  let K := Finset.univ.filter (fun w => f.matrixAction w = 0)
  have hK : 0 < K.card := Finset.card_pos.mpr ⟨0, by simp [K, matrixAction]⟩
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [Finset.sum_const_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at he
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hK.ne') (pow_ne_zero 2 hq)) he.symm

/-- Changing the numerator by a unit square and using the undoubled center
isolates a phase with no modular division by two. -/
private theorem sum_mul_sq_of_matrix_center (f : PhaseData q) (y : ZMod q × ZMod q)
    (hy : f.matrixAction y = (f.n, f.m)) (r v : (ZMod q)ˣ) (s : ZMod q)
    (hs : ((v⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 + 2*s) :
    f.sum (r*v^2) = ZMod.stdAddChar (-(f.Q y) * (↑(r⁻¹) : ZMod q) * (s+s^2)) * f.sum r := by
  let t : ZMod q := ↑(r⁻¹)
  let V : ZMod q := v
  let L (z : ZMod q × ZMod q) := f.n*z.1 + f.m*z.2
  have hr : (r : ZMod q) * t = 1 := r.mul_inv
  have hv : V + 2*s*V = 1 := by
    calc
      _ = V * (1 + 2*s) := by ring
      _ = 1 := by rw [← hs]; exact v.mul_inv
  have hy₁ : (f.matrixAction y).1 = f.n := congrArg Prod.fst hy
  have hy₂ : (f.matrixAction y).2 = f.m := congrArg Prod.snd hy
  let z₀ : ZMod q × ZMod q := (t*s*y.1,t*s*y.2)
  let e := (Equiv.prodCongr v.mulLeft v.mulLeft).trans (Equiv.addRight z₀)
  let χ := ZMod.stdAddChar (N := q)
  let G := quadPhase (q := q) f.A f.B f.C r f.n f.m
  have hphase (z : ZMod q × ZMod q) :
      quadPhase f.A f.B f.C (↑(r*v^2) : ZMod q) f.n f.m z =
        -(f.Q y) * t * (s+s^2) + G (e z) := by
    change quadPhase f.A f.B f.C (↑(r*v^2) : ZMod q) f.n f.m z =
      -(f.Q y) * t * (s+s^2) + G (V*z.1+t*s*y.1, V*z.2+t*s*y.2)
    dsimp only [G]
    rw [← hy₁, ← hy₂]
    simp only [quadPhase, Q, matrixAction, Units.val_mul, Units.val_pow_eq_pow_val, V] at ⊢ hv
    linear_combination -(((f.A : ZMod q)*y.1+f.B*y.2)*z.1 + (f.B*y.1+f.C*y.2)*z.2) * hv -
      (2*s*(v : ZMod q)*(((f.A : ZMod q)*y.1+f.B*y.2)*z.1 + (f.B*y.1+f.C*y.2)*z.2) +
        t*s^2*((f.A : ZMod q)*y.1^2+2*f.B*y.1*y.2+f.C*y.2^2)) * hr
  have he : (∑ z, χ (G (e z))) = ∑ z, χ (G z) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  unfold sum complete
  simp_rw [hphase, ZMod.stdAddChar.map_add_eq_mul]
  rw [← Finset.mul_sum, he, mul_div_assoc]

end PhaseData

variable {q c : ℕ} [NeZero q] [NeZero c]

private theorem scaled_char_ring (h : q ∣ c) (d : ℕ) (hd : d*q = c) (x : ZMod c) :
    ZMod.stdAddChar ((d : ZMod c) * x) = ZMod.stdAddChar (ZMod.castHom h (ZMod q) x) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  simpa only [Int.cast_mul, Int.cast_natCast, map_intCast, map_one, Units.val_one, mul_one] using
    scaled_shift_char h d hd a (1 : (ZMod c)ˣ)

/-- The adjusted amplitude lives at the enlarged modulus, where the factor
four in the square-completion identity can be put into the character. -/
def PhaseData.liftedWeight (f : PhaseData q) (h : q ∣ c) (K : ZMod c) (r : (ZMod c)ˣ) : ℂ :=
  ZMod.stdAddChar (K * (↑(r⁻¹) : ZMod c)) * f.sum (ZMod.unitsMap h r)

private theorem PhaseData.liftedWeight_mul_sq (f : PhaseData q) (h : q ∣ c) (d : ℕ)
    (hd : 4*d*q = c) (K : ZMod c) (y : ZMod q × ZMod q)
    (hy : f.matrixAction y = (f.n, f.m)) (hK : ZMod.castHom h (ZMod q) K = f.Q y)
    (r v : (ZMod c)ˣ) (s : ZMod c) (hs : ((v⁻¹ : (ZMod c)ˣ) : ZMod c) = 1+2*s) :
    f.liftedWeight h ((d : ZMod c)*K) (r*v^2) = f.liftedWeight h ((d : ZMod c)*K) r := by
  let σ := ZMod.castHom h (ZMod q)
  let u := ZMod.unitsMap h r
  let w := ZMod.unitsMap h v
  have huv : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = σ ((r⁻¹ : (ZMod c)ˣ) : ZMod c) := by
    rw [show u⁻¹ = ZMod.unitsMap h r⁻¹ from ((ZMod.unitsMap h).map_inv r).symm]
    rfl
  have hs' : ((w⁻¹ : (ZMod q)ˣ) : ZMod q) = 1+2*σ s := by
    rw [show w⁻¹ = ZMod.unitsMap h v⁻¹ from ((ZMod.unitsMap h).map_inv v).symm]
    change σ ((v⁻¹ : (ZMod c)ˣ) : ZMod c) = _
    rw [hs, map_add, map_one, map_mul, map_ofNat]
  have hchar :
      ZMod.stdAddChar (-(f.Q y) * (↑(u⁻¹) : ZMod q) * (σ s + (σ s)^2)) =
        ZMod.stdAddChar (-((4*d : ℕ) : ZMod c) * K * (↑(r⁻¹) : ZMod c) * (s+s^2)) := by
    rw [show -((4*d : ℕ) : ZMod c) * K * (↑(r⁻¹) : ZMod c) * (s+s^2) =
        ((4*d : ℕ) : ZMod c) * (-(K * (↑(r⁻¹) : ZMod c) * (s+s^2))) by ring,
      scaled_char_ring h (4*d) hd, huv]
    congr 1
    simp only [map_neg, map_mul, map_add, map_pow, hK]
    change -(f.Q y) * σ (↑r⁻¹ : ZMod c) * (σ s + σ s^2) =
      -(f.Q y * σ (↑r⁻¹ : ZMod c) * (σ s + σ s^2))
    ring
  unfold liftedWeight
  rw [(ZMod.unitsMap h).map_mul, (ZMod.unitsMap h).map_pow,
    f.sum_mul_sq_of_matrix_center y hy u w (σ s) hs', hchar,
    ← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 1
  rw [mul_inv_rev, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val, hs]
  push_cast
  ring

private theorem odd_unit_has_half {j : ℕ} (hj : 0 < j) (v : (ZMod (2^j))ˣ) :
    ∃ s : ZMod (2^j), (v : ZMod (2^j)) = 1 + 2*s := by
  have : NeZero (2^j) := ⟨by positivity⟩
  have hOdd := Nat.coprime_two_right.mp
    ((ZMod.val_coe_unit_coprime v).coprime_dvd_right (dvd_pow_self 2 hj.ne'))
  obtain ⟨s, hs⟩ := hOdd
  refine ⟨s, ?_⟩
  rw [← ZMod.natCast_zmod_val (v : ZMod (2^j)), hs]
  push_cast
  ring

private theorem isUnit_two_mul_add_one {j : ℕ} (z : ZMod (2^j)) : IsUnit (2*z+1) := by
  apply IsNilpotent.isUnit_add_one
  use j
  have hz : (2 : ZMod (2^j))^j = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^j)
  rw [mul_pow, hz, zero_mul]

private theorem sq_unit_eq_one_add_eight {j : ℕ} (z : ZMod (2^j)) :
    ∃ s : (ZMod (2^j))ˣ, (s : ZMod (2^j))^2 = 1+8*z := by
  let F (x : ZMod (2^j)) := 2*x^2+x
  have hinj : Function.Injective F := by
    intro x y he
    have he' : (x-y)*(2*(x+y)+1) = 0 := by dsimp [F] at he; linear_combination he
    exact sub_eq_zero.mp ((isUnit_two_mul_add_one (x+y)).mul_left_injective (by simpa using he'))
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj z
  let U := (isUnit_two_mul_add_one (2*x)).unit
  refine ⟨U, ?_⟩
  rw [(isUnit_two_mul_add_one (2*x)).unit_spec]
  dsimp [F] at hx
  linear_combination 8*hx

private theorem dyadic_unit_square {j : ℕ} [NeZero (2^j)] (h : 8 ∣ 2^j)
    (u : (ZMod (2^j))ˣ) (hu : ZMod.unitsMap h u = 1) : IsSquare u := by
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective (u : ZMod (2^j))
  have hx8 : (x : ZMod 8) = 1 := by
    rw [← ZMod.cast_intCast h x, hx, ← ZMod.unitsMap_val h u, hu, Units.val_one]
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x-1) 8).1
    (by simpa only [Int.cast_sub, Int.cast_one] using sub_eq_zero.mpr hx8)
  obtain ⟨s, hs⟩ := sq_unit_eq_one_add_eight (z : ZMod (2^j))
  refine ⟨s, Units.ext ?_⟩
  rw [← hx, Units.val_mul, ← pow_two, hs]
  have hz' := congrArg (fun z : ℤ ↦ (z : ZMod (2^j))) hz
  push_cast at hz'
  linear_combination hz'

/-- Square-invariant weights on dyadic units descend modulo eight. -/
private theorem dyadic_weight_descends {j : ℕ} [NeZero (2^j)] (h : 8 ∣ 2^j)
    (w : (ZMod (2^j))ˣ → ℂ) (hs : ∀ x u, w (x*u^2) = w x) :
    ∃ wt : (ZMod 8)ˣ → ℂ, ∀ x, wt (ZMod.unitsMap h x) = w x := by
  choose lift hl using ZMod.unitsMap_surjective h
  refine ⟨fun z => w (lift z), ?_⟩
  intro x
  let y := lift (ZMod.unitsMap h x)
  have he : ZMod.unitsMap h (y / x) = 1 := by
    rw [map_div, show ZMod.unitsMap h y = _ from hl _]; erw [div_self']
  obtain ⟨v,hv⟩ := dyadic_unit_square h (y/x) he
  have hy : y = x * v^2 := by rw [sq, ← hv, mul_comm, div_mul_cancel]
  change w y = w x
  rw [hy, hs]

private theorem gcd_twice_le (q : ℕ) [NeZero q] (Δ : ℤ) :
    Int.gcd (q : ℤ) (2*Δ) ≤ 2*Int.gcd (q : ℤ) Δ := by
  have hg : q.gcd (2*Δ.natAbs) ∣ (2*q).gcd (2*Δ.natAbs) :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_left q 2)) (Nat.gcd_dvd_right _ _)
  rw [Nat.gcd_mul_left] at hg
  have hp : 0 < 2 * q.gcd Δ.natAbs := Nat.mul_pos (by decide)
    (Nat.gcd_pos_of_pos_left _ (NeZero.pos q))
  (have h_simpa_ := (Nat.le_of_dvd hp hg); simp [Int.gcd_def] at h_simpa_ ⊢)
  grind only

private theorem card_doubled_polar_le (q : ℕ) [NeZero q] (A B C : ℤ)
    (hprim : Int.gcd (Int.gcd A B : ℤ) C = 1) :
    Fintype.card {z : ZMod q × ZMod q // sharpPolar A B C z} ≤
      4 * Int.gcd (q : ℤ) (A*C-B^2) := by
  let Δ := A*C-B^2
  obtain ⟨u,v,x,y,h⟩ := sharpUnitPivot A B C hprim q (NeZero.ne q)
  let a : ZMod q := u*A+v*B
  let b : ZMod q := u*B+v*C
  have hp : a*x+b*y=1 := by
    dsimp [a,b]
    linear_combination h
  let T := {w : ZMod q // ((2 : ℤ) : ZMod q)*w=0} × {w : ZMod q // ((2*Δ : ℤ) : ZMod q)*w=0}
  let f (z : {z : ZMod q × ZMod q // sharpPolar A B C z}) : T :=
    (⟨a*z.1.1 + b*z.1.2, by
      have h₁ := z.2.1
      have h₂ := z.2.2
      simp only [a,b,Int.cast_ofNat]
      linear_combination u*h₁ + v*h₂⟩,
      ⟨x*z.1.2-y*z.1.1, by
        have h₁ := z.2.1
        have h₂ := z.2.2
        simp only [Δ,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Int.cast_pow]
        linear_combination (x*(A : ZMod q)+y*B)*h₂ - (x*(B : ZMod q)+y*C)*h₁⟩)
  have hinj : Function.Injective f := by
    intro z w he
    have h₁ : a*z.1.1+b*z.1.2 = a*w.1.1+b*w.1.2 := congrArg (fun z : T => z.1.val) he
    have h₂ : x*z.1.2-y*z.1.1 = x*w.1.2-y*w.1.1 := congrArg (fun z : T => z.2.val) he
    have e₁ (t : ZMod q × ZMod q) :
        x*(a*t.1+b*t.2)-b*(x*t.2-y*t.1) = t.1 := by linear_combination t.1*hp
    have e₂ (t : ZMod q × ZMod q) :
        y*(a*t.1+b*t.2)+a*(x*t.2-y*t.1) = t.2 := by linear_combination t.2*hp
    apply Subtype.ext
    exact Prod.ext (by rw [← e₁ z.1, ← e₁ w.1, h₁, h₂])
      (by rw [← e₂ z.1, ← e₂ w.1, h₁, h₂])
  have hg : Int.gcd (q : ℤ) 2 ≤ 2 := by
    exact Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (q : ℤ) 2))
  refine (Fintype.card_le_of_injective f hinj).trans ?_
  dsimp only [T]
  rw [Fintype.card_prod]
  calc
    _ ≤ 2 * (2 * Int.gcd (q : ℤ) Δ) := Nat.mul_le_mul
      ((card_delta_kernel_le q 2).trans hg) ((card_delta_kernel_le q (2*Δ)).trans (gcd_twice_le q Δ))
    _ = _ := by ring

/-- The two torsion coordinates cost at most four in the squared complete sum. -/
theorem PhaseData.norm_sum_le_twice_amplitude (f : PhaseData q) (r : (ZMod q)ˣ)
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1) : ‖f.sum r‖ ≤ 2*f.amplitude := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) f.amplitude_nonneg)
  have h := sharp_norm_complete_sq_le_of_card q f.A f.B f.C r f.n f.m r.isUnit _
    (card_doubled_polar_le q f.A f.B f.C hf)
  rw [mul_pow, amplitude, div_pow, Real.sq_sqrt (by positivity)]
  simp only [sum, det]
  push_cast at h
  convert h using 1
  ring

private theorem sum_eq_liftedWeight (f : PhaseData q) (h : q ∣ c) (K : ZMod c) (r : (ZMod c)ˣ) :
    f.sum (ZMod.unitsMap h r) =
      ZMod.stdAddChar (-(K * (↑(r⁻¹) : ZMod c))) * f.liftedWeight h K r := by
  rw [PhaseData.liftedWeight, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one, one_mul]

private theorem star_standard (x : ZMod c) : star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [← starRingEnd_apply, ← AddChar.map_neg_eq_conj]

omit [NeZero q] in
private theorem PhaseData.dual_eq_of_matrix_center (f : PhaseData q) (y : ZMod q × ZMod q)
    (hy : f.matrixAction y = (f.n, f.m)) :
    f.dual = (f.det : ZMod q) * f.Q y := by
  have hn := congrArg Prod.fst hy
  have hm := congrArg Prod.snd hy
  change (f.matrixAction y).1 = f.n at hn
  change (f.matrixAction y).2 = f.m at hm
  rw [PhaseData.dual, ← hn, ← hm]
  simp only [PhaseData.matrixAction, PhaseData.det, PhaseData.Q, Int.cast_sub, Int.cast_mul, Int.cast_pow]
  ring

/-- The dyadic reduction retains the inverse frequency modulo the inner modulus
in the equal-determinant case. -/
theorem pairedAt_eq_weighted_dyadic_with_dual {j : ℕ} (h : q ∣ 2^(j+1)) (d : ℕ)
    (hd : d*q = 2^(j+1)) (f g : PhaseData q) (u : (ZMod q)ˣ) (a : ℤ)
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (hg : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1)
    (hne : pairedAt h f g u a ≠ 0) :
    ∃ (wt : (ZMod 8)ˣ → ℂ) (b : ℤ),
      (∀ r, ‖wt r‖ ≤ (2*f.amplitude)*(2*g.amplitude)) ∧
      ((4 : ℂ) * pairedAt h f g u a =
        weightedKloosterman 8 (2^(j+3)) (pow_dvd_pow 2 (by omega : 3 ≤ j+3)) wt (4*a) b) ∧
      (f.det = g.det →
        (f.det : ZMod q) * (u : ZMod q) * (b : ZMod q) =
          (d : ZMod q) * (g.dual - f.dual)) := by
  let c := 2^(j+1)
  let C := 2^(j+3)
  have hc4 : 4*c = C := by dsimp [c,C]; rw [show (4:ℕ)=2^2 by decide, ← pow_add, show 2+(j+1)=j+3 by omega]
  have hcC : c ∣ C := ⟨4, by rw [←hc4,mul_comm]⟩
  have hqC := h.trans hcC
  have h4d : 4*d*q = C := by rw [mul_assoc, hd, hc4]
  have h8 : 8 ∣ C := pow_dvd_pow 2 (by omega : 3 ≤ j+3)
  obtain ⟨U,hU⟩ := ZMod.unitsMap_surjective hqC u
  unfold pairedAt at hne
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hfn : f.sum (ZMod.unitsMap h r*u) ≠ 0 := by intro hz; simp [hz] at hr
  have hgn : g.sum (ZMod.unitsMap h r*u) ≠ 0 := by intro hz; simp [hz] at hr
  obtain ⟨y,hy⟩ := f.exists_matrix_center _ hfn
  obtain ⟨z,hz⟩ := g.exists_matrix_center _ hgn
  let Y : ZMod C := (f.Q y).val
  let Z : ZMod C := (g.Q z).val
  have hY : ZMod.castHom hqC (ZMod q) Y = f.Q y :=
    (ZMod.cast_natCast hqC (f.Q y).val).trans (ZMod.natCast_zmod_val _)
  have hZ : ZMod.castHom hqC (ZMod q) Z = g.Q z :=
    (ZMod.cast_natCast hqC (g.Q z).val).trans (ZMod.natCast_zmod_val _)
  let W (r : (ZMod C)ˣ) := f.liftedWeight hqC ((d : ZMod C)*Y) (r*U) *
    star (g.liftedWeight hqC ((d : ZMod C)*Z) (r*U))
  have hW (r v : (ZMod C)ˣ) : W (r*v^2) = W r := by
    obtain ⟨s,hs⟩ := odd_unit_has_half (by omega : 0 < j+3) v⁻¹
    unfold W
    rw [mul_right_comm r (v^2), f.liftedWeight_mul_sq hqC d h4d Y y hy hY (r*U) v s hs,
      g.liftedWeight_mul_sq hqC d h4d Z z hz hZ (r*U) v s hs]
  obtain ⟨wt,hwt⟩ := dyadic_weight_descends h8 W hW
  have hbound (r : (ZMod C)ˣ) : ‖W r‖ ≤ (2*f.amplitude)*(2*g.amplitude) := by
    simp only [W, PhaseData.liftedWeight, norm_mul, norm_star, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
    exact mul_le_mul (f.norm_sum_le_twice_amplitude _ hf) (g.norm_sum_le_twice_amplitude _ hg)
      (norm_nonneg _) (mul_nonneg (by norm_num) f.amplitude_nonneg)
  let B : ZMod C := (d : ZMod C)*(Z-Y)*(↑(U⁻¹) : ZMod C)
  refine ⟨wt, (B.val : ℤ), ?_, ?_, ?_⟩
  · intro r
    obtain ⟨x,rfl⟩ := ZMod.unitsMap_surjective h8 r
    rw [hwt]
    exact hbound x
  rotate_left
  · intro hdet
    let σ := ZMod.castHom hqC (ZMod q)
    have hB : ((B.val : ℤ) : ZMod C) = B := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hbc : ((B.val : ℤ) : ZMod q) = σ B := by rw [← map_intCast σ, hB]
    have hu : σ (↑(U⁻¹) : ZMod C) = (↑(u⁻¹) : ZMod q) := by
      rw [← hU, ← map_inv]
      rfl
    have hmul : (u : ZMod q) * (↑(u⁻¹) : ZMod q) = 1 := u.mul_inv
    have hphase : σ B = (d : ZMod q) * (g.Q z - f.Q y) * (↑(u⁻¹) : ZMod q) := by
      unfold B
      simp only [map_mul, map_natCast, map_sub, hY, hZ, hu, σ]
    rw [hbc, hphase, f.dual_eq_of_matrix_center y hy, g.dual_eq_of_matrix_center z hz, ← hdet]
    linear_combination (f.det : ZMod q) * (d : ZMod q) * (g.Q z - f.Q y) * hmul
  let F (r : (ZMod c)ˣ) := f.sum (ZMod.unitsMap h r*u) * star (g.sum (ZMod.unitsMap h r*u)) *
    ZMod.stdAddChar ((a : ZMod c)*(r : ZMod c))
  have htot : C.totient = 4*c.totient := by
    dsimp [c,C]
    rw [show j+3 = (j+2)+1 by omega, Nat.totient_prime_pow_succ Nat.prime_two,
      Nat.totient_prime_pow_succ Nat.prime_two, show j+2 = 2+j by omega, pow_add]
    ring
  have havg : (∑ r : (ZMod C)ˣ, F (ZMod.unitsMap hcC r)) = 4 * pairedAt h f g u a := by
    apply mul_left_cancel₀ (a := (c.totient : ℂ))
    · exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by dsimp [c]; positivity)).ne'
    rw [unit_average_project hcC F, htot, Nat.cast_mul, Nat.cast_ofNat]
    change 4*(c.totient : ℂ)*pairedAt h f g u a = (c.totient : ℂ)*(4*pairedAt h f g u a)
    ring
  rw [← havg, weightedKloosterman]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hm : ZMod.unitsMap h (ZMod.unitsMap hcC r)*u = ZMod.unitsMap hqC (r*U) := by
    rw [map_mul, hU]
    exact congrArg (· * u) (DFunLike.congr_fun (ZMod.unitsMap_comp h hcC) r)
  change F (ZMod.unitsMap hcC r) = wt (ZMod.unitsMap h8 r) * _
  unfold F
  rw [hm, sum_eq_liftedWeight f hqC ((d : ZMod C)*Y) (r*U),
    sum_eq_liftedWeight g hqC ((d : ZMod C)*Z) (r*U), star_mul, star_standard, hwt,
    ← scaled_shift_char hcC 4 hc4 a r]
  have hb : ((B.val : ℤ) : ZMod C) = B := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hb]
  have hphase : (((4*a : ℤ) : ZMod C) * (r : ZMod C) + B * (↑(r⁻¹) : ZMod C)) =
      -((d : ZMod C)*Y*(↑((r*U)⁻¹) : ZMod C)) +
      -(-((d : ZMod C)*Z*(↑((r*U)⁻¹) : ZMod C))) + (((4*a : ℤ) : ZMod C)*(r : ZMod C)) := by
    rw [mul_inv_rev, Units.val_mul]
    dsimp [B]
    ring
  rw [hphase, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  unfold W
  ring

/-- The dyadic paired sum is a mod-eight weighted Kloosterman sum at four
times the outer modulus, with signed frequency `4*a`. -/
private theorem pairedAt_eq_weighted_dyadic {j : ℕ} (h : q ∣ 2^(j+1)) (d : ℕ)
    (hd : d*q = 2^(j+1)) (f g : PhaseData q) (u : (ZMod q)ˣ) (a : ℤ)
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (hg : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1)
    (hne : pairedAt h f g u a ≠ 0) :
    ∃ (wt : (ZMod 8)ˣ → ℂ) (b : ℤ),
      (∀ r, ‖wt r‖ ≤ (2*f.amplitude)*(2*g.amplitude)) ∧
      (4 : ℂ) * pairedAt h f g u a =
        weightedKloosterman 8 (2^(j+3)) (pow_dvd_pow 2 (by omega : 3 ≤ j+3)) wt (4*a) b := by
  obtain ⟨wt,b,hw,he,_⟩ := pairedAt_eq_weighted_dyadic_with_dual h d hd f g u a hf hg hne
  exact ⟨wt,b,hw,he⟩

/-- The dyadic factor in BK Lemma 5.7, with the original outer frequency
and both determinant gcds retained. -/
theorem pairedAt_dyadic_power {j : ℕ} (h : q ∣ 2^(j+1)) (d : ℕ)
    (hd : d*q = 2^(j+1)) (f g : PhaseData q) (u : (ZMod q)ˣ) (a : ℤ)
    (hf : Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 1)
    (hg : Int.gcd (Int.gcd g.A g.B : ℤ) g.C = 1) :
    ‖pairedAt h f g u a‖^4 ≤ ((2*f.amplitude)*(2*g.amplitude))^4 *
      (256 * ((2^(j+1) : ℕ) : ℝ)^3 * (Nat.gcd (2^(j+1)) a.natAbs : ℝ)) := by
  by_cases hn : pairedAt h f g u a = 0
  · rw [hn, norm_zero, zero_pow (by decide : 4 ≠ 0)]
    positivity
  obtain ⟨wt,b,hwt,he⟩ := pairedAt_eq_weighted_dyadic h d hd f g u a hf hg hn
  let M := (2*f.amplitude)*(2*g.amplitude)
  have hM : 0 < M := by
    unfold M PhaseData.amplitude
    have hf' : 0 < (Int.gcd (q:ℤ) f.det : ℝ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left f.det.natAbs (NeZero.pos q)
    have hg' : 0 < (Int.gcd (q:ℤ) g.det : ℝ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left g.det.natAbs (NeZero.pos q)
    have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    exact mul_pos (mul_pos (by norm_num) (div_pos (Real.sqrt_pos.2 hf') hq))
      (mul_pos (by norm_num) (div_pos (Real.sqrt_pos.2 hg') hq))
  let w (r : (ZMod 8)ˣ) := wt r / (M : ℂ)
  have hw (r : (ZMod 8)ˣ) : ‖w r‖ ≤ 1 := by
    unfold w
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
    exact (div_le_one hM).2 (hwt r)
  have h8 : 8 ∣ 2^(j+3) := pow_dvd_pow 2 (by omega : 3 ≤ j+3)
  have hsum : (4 : ℂ)*pairedAt h f g u a =
      (M : ℂ)*weightedKloosterman 8 (2^(j+3)) h8 w (4*a) b := by
    rw [he, weightedKloosterman, weightedKloosterman, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    unfold w
    rw [← mul_assoc, mul_div_cancel₀ _ hMc]
  have hk := weighted_dyadic_gcd_fourth w hw j h8 (4*a) b
  have hc : (2^(j+3) : ℕ) = 4*2^(j+1) := by
    rw [show j+3 = 2+(j+1) by omega, pow_add]
    norm_num
  have hgcd : Nat.gcd (2^(j+3)) (4*a).natAbs = 4 * Nat.gcd (2^(j+1)) a.natAbs := by
    rw [hc, Int.natAbs_mul, show (4:ℤ).natAbs=4 by decide, Nat.gcd_mul_left]
  let K := weightedKloosterman 8 (2^(j+3)) h8 w (4*a) b
  change ‖K‖^4 ≤ _ at hk
  rw [hgcd, hc, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hk
  have hpow := congrArg (fun z : ℂ => ‖z‖^4) hsum
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, Complex.norm_ofNat, mul_pow] at hpow
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4^4)
  calc
    _ = M^4 * ‖weightedKloosterman 8 (2^(j+3)) h8 w (4*a) b‖^4 := hpow
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)
    _ = _ := by dsimp [M]; ring

end Kontorovich.ApollonianLocalGlobal
