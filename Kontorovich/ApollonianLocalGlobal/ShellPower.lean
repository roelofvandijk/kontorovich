module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

/-- A nonnegative quantity bounded above by a power of the shell scale. -/
structure ShellUp (T x e : ℝ) : Prop where
  nn : 0 ≤ x
  le : x ≤ T^e

/-- A quantity bounded below by a power of the shell scale. -/
structure ShellLo (T x e : ℝ) : Prop where
  le : T^e ≤ x

variable {T x y e f : ℝ}

theorem ShellUp.mul (hx : ShellUp T x e) (hy : ShellUp T y f) (ht : 1 ≤ T) :
    ShellUp T (x*y) (e+f) := by
  refine ⟨mul_nonneg hx.nn hy.nn, ?_⟩
  rw [Real.rpow_add (zero_lt_one.trans_le ht)]
  exact mul_le_mul hx.le hy.le hy.nn (Real.rpow_nonneg (zero_le_one.trans ht) e)

theorem ShellLo.mul (hx : ShellLo T x e) (hy : ShellLo T y f) (ht : 1 ≤ T) :
    ShellLo T (x*y) (e+f) := by
  refine ⟨?_⟩
  rw [Real.rpow_add (zero_lt_one.trans_le ht)]
  have h := zero_le_one.trans ht
  exact mul_le_mul hx.le hy.le (Real.rpow_nonneg h f) ((Real.rpow_nonneg h e).trans hx.le)

theorem ShellUp.div (hx : ShellUp T x e) (hy : ShellLo T y f) (ht : 1 ≤ T) :
    ShellUp T (x/y) (e-f) := by
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) f
  refine ⟨div_nonneg hx.nn (hp.le.trans hy.le), ?_⟩
  rw [Real.rpow_sub (zero_lt_one.trans_le ht)]
  exact div_le_div₀ (Real.rpow_nonneg (zero_le_one.trans ht) e) hx.le hp hy.le

theorem ShellLo.div (hx : ShellLo T x e) (hy : ShellUp T y f) (hy' : 0 < y)
    (ht : 1 ≤ T) : ShellLo T (x/y) (e-f) := by
  refine ⟨?_⟩
  rw [Real.rpow_sub (zero_lt_one.trans_le ht)]
  exact div_le_div₀ ((Real.rpow_nonneg (zero_le_one.trans ht) e).trans hx.le) hx.le hy' hy.le

theorem ShellUp.pow (hx : ShellUp T x e) (n : ℕ) (ht : 1 ≤ T) :
    ShellUp T (x^n) (e*n) := by
  refine ⟨pow_nonneg hx.nn n, ?_⟩
  rw [Real.rpow_mul_natCast (zero_le_one.trans ht)]
  exact pow_le_pow_left₀ hx.nn hx.le n

theorem ShellLo.pow (hx : ShellLo T x e) (n : ℕ) (ht : 1 ≤ T) :
    ShellLo T (x^n) (e*n) := by
  refine ⟨?_⟩
  rw [Real.rpow_mul_natCast (zero_le_one.trans ht)]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans ht) e) hx.le n

theorem ShellUp.rpow (hx : ShellUp T x e) {a : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ T) :
    ShellUp T (x^a) (e*a) := by
  refine ⟨Real.rpow_nonneg hx.nn a, ?_⟩
  rw [Real.rpow_mul (zero_le_one.trans ht)]
  exact Real.rpow_le_rpow hx.nn hx.le ha

theorem ShellLo.rpow (hx : ShellLo T x e) {a : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ T) :
    ShellLo T (x^a) (e*a) := by
  refine ⟨?_⟩
  rw [Real.rpow_mul (zero_le_one.trans ht)]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans ht) e) hx.le ha

theorem ShellUp.add (hx : ShellUp T x e) (hy : ShellUp T y f) {d : ℝ}
    (hd : 2 ≤ T^d) (ht : 1 ≤ T) : ShellUp T (x+y) (max e f+d) := by
  refine ⟨add_nonneg hx.nn hy.nn, ?_⟩
  rw [Real.rpow_add (zero_lt_one.trans_le ht)]
  calc
    x + y ≤ T ^ max e f + T ^ max e f :=
      add_le_add (hx.le.trans (Real.rpow_le_rpow_of_exponent_le ht (le_max_left e f)))
        (hy.le.trans (Real.rpow_le_rpow_of_exponent_le ht (le_max_right e f)))
    _ = T ^ max e f * 2 := (mul_two _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg (zero_le_one.trans ht) _)

theorem ShellUp.trans (hx : ShellUp T x e) (hy : ShellLo T y f)
    (ht : 1 ≤ T) (hef : e ≤ f) : x ≤ y := by
  exact hx.le.trans ((Real.rpow_le_rpow_of_exponent_le ht hef).trans hy.le)

theorem ShellUp.weaken (hx : ShellUp T x e) (ht : 1 ≤ T) {f : ℝ} (hef : e ≤ f) :
    ShellUp T x f := by
  exact ⟨hx.nn, hx.le.trans (Real.rpow_le_rpow_of_exponent_le ht hef)⟩

theorem ShellLo.weaken (hx : ShellLo T x e) (ht : 1 ≤ T) {f : ℝ} (hef : f ≤ e) :
    ShellLo T x f := by
  exact ⟨(Real.rpow_le_rpow_of_exponent_le ht hef).trans hx.le⟩

theorem ShellUp.ceil (hx : ShellUp T x e) {d : ℝ} (hd : 2 ≤ T^d)
    (ht : 1 ≤ T) (he : 0 ≤ e) : ShellUp T (⌈x⌉₊:ℝ) (e+d) := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  rw [Real.rpow_add (zero_lt_one.trans_le ht)]
  calc
    (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx.nn).le
    _ ≤ T ^ e + T ^ e := add_le_add hx.le (Real.one_le_rpow ht he)
    _ = T ^ e * 2 := (mul_two _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg (zero_le_one.trans ht) e)

end Kontorovich.ApollonianLocalGlobal
