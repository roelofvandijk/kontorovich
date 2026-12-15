module
public import Kontorovich.ApollonianLocalGlobal.ShellPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! BK (3.3)–(3.5). Bounds for the factor counts and rounded shell cutoffs. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem shell_volume_scale (T δ f d C D ε : ℝ) (J : ℕ)
    (ht : 1 < T) (hd : 0 < d) (hTd : 2 ≤ T^d) (hδ : 1 < δ)
    (hf : 0 < f) (_hf' : f < 1/2) (_hC : 0 < C) (_hD : 0 < D)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hJ : 1 ≤ J)
    (hJu : ShellUp T (J:ℝ) d) (hDu : ShellUp T D d) (hCu : ShellUp T (16*C) d)
    (hCCu : ShellUp T (16*C*C) d) (hCCu' : ShellUp T (64*16*C*C) d) :
    let A₁ := 16*(C*(T^f)^δ)
    let A₂ := C*(T^(1-f))^δ
    let Q := ⌈(J:ℝ)*T⌉₊
    0 < Q ∧ ShellLo T (Q:ℝ) 1 ∧ ShellUp T (Q:ℝ) (1+2*d) ∧
      ShellUp T (D*(Q:ℝ)^ε) (ε+3*d) ∧ ShellUp T (64*A₁*A₂) (δ+d) ∧
      ShellUp T (⌈A₁*A₂⌉₊:ℝ) (δ+2*d) ∧ ShellUp T (⌈A₁⌉₊:ℝ) (δ*f+2*d) := by
  intro A₁ A₂ Q
  have hT : 0 < T := by linarith
  have hδp : 0 < δ := by linarith
  have power (e : ℝ) : ShellUp T (T^e) e := ⟨Real.rpow_nonneg hT.le e, le_rfl⟩
  have hJp : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hQl : ShellLo T (Q:ℝ) 1 := by
    refine ⟨?_⟩
    rw [Real.rpow_one]
    exact (le_mul_of_one_le_left hT.le hJp).trans (Nat.le_ceil _)
  have hQpos : 0 < Q := Nat.cast_pos.mp (hT.trans_le (by simpa only [Real.rpow_one] using hQl.le))
  have hQraw : ShellUp T ((J:ℝ)*T) (1+d) := by
    simpa only [Real.rpow_one, add_comm d 1] using hJu.mul (power 1) ht.le
  have hQu : ShellUp T (Q:ℝ) (1+2*d) := by
    convert hQraw.ceil hTd ht.le (by linarith) using 1
    ring
  have hDq : ShellUp T (D*(Q:ℝ)^ε) (ε+3*d) := by
    refine (hDu.mul (hQu.rpow hε.le ht.le) ht.le).weaken ht.le ?_
    nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hε')]
  have hA₁ : A₁ = (16*C)*T^(δ*f) := by
    dsimp [A₁]
    rw [← Real.rpow_mul hT.le, mul_comm f δ]
    ring
  have hA₂ : A₂ = C*T^(δ*(1-f)) := by
    dsimp [A₂]
    rw [← Real.rpow_mul hT.le, mul_comm (1-f) δ]
  have hprod (c : ℝ) : c*A₁*A₂ = c*16*C*C*T^δ := by
    rw [hA₁,hA₂]
    calc
      _ = c*16*C*C*(T^(δ*f)*T^(δ*(1-f))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hT, show δ*f + δ*(1-f) = δ by ring]
  have h64 : ShellUp T (64*A₁*A₂) (δ+d) := by
    simpa only [hprod, add_comm d δ] using hCCu'.mul (power δ) ht.le
  have h12 : ShellUp T (A₁*A₂) (δ+d) := by
    rw [← one_mul A₁, hprod, one_mul]
    simpa only [add_comm d δ] using hCCu.mul (power δ) ht.le
  have h1 : ShellUp T A₁ (δ*f+d) := by
    simpa only [hA₁, add_comm d (δ*f)] using hCu.mul (power (δ*f)) ht.le
  refine ⟨hQpos, hQl, hQu, hDq, h64, ?_, ?_⟩
  · convert h12.ceil hTd ht.le (by positivity) using 1
    ring
  · convert h1.ceil hTd ht.le (by positivity) using 1
    ring

end Kontorovich.ApollonianLocalGlobal
