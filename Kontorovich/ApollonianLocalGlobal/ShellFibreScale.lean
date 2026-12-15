module

public import Kontorovich.ApollonianLocalGlobal.BendFibres
public import Kontorovich.ApollonianLocalGlobal.SpinGeometry
import Mathlib.Algebra.Order.Floor.Semiring

/-! Integral bounds for the spin coordinates used in the shell fibre estimate. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem shell_fibre_scale (s : Seed) :
    ∃ (B : ℝ) (K₀ : ℕ), 1 ≤ B ∧ total s.bend ≤ K₀ ∧
      (∀ i, |bendPair s.bend (bendProbe i)| ≤ K₀) ∧
      ∀ Y₁ Y₂ T : ℝ, 1 ≤ Y₁ → 1 ≤ Y₂ → Y₁*Y₂ = T →
        ∃ U₁ U₂ : ℕ, (U₁ : ℝ) ≤ B*Y₁ ∧ 400*(U₁ : ℝ)*U₂ ≤ K₀*T ∧
          (∀ l, 6*spinSize (Pi.single l 1) * (2*Y₁) ≤ U₁) ∧
          (∀ v : Quad, v = 1 ∨ (∃ i, v = bendProbe i) →
            24*spinSize v * (2*Y₂) ≤ U₂) := by
  let L : ℝ := ∑ i : Fin 4, spinSize (Pi.single i 1)
  let R : ℝ := ∑ i : Fin 4, spinSize (bendProbe i)
  let M := L + spinSize 1 + R
  let A := 48*M
  let B := A+1
  let N := ⌈400*B*B⌉₊
  let P := ∑ i : Fin 4, (bendPair s.bend (bendProbe i)).natAbs
  let K := N + (total s.bend).natAbs + P
  have hn (v : Quad) : 0 ≤ spinSize v := by
    unfold spinSize
    positivity
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => hn _
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => hn _
  have hM : 0 ≤ M := add_nonneg (add_nonneg hL (hn _)) hR
  have hA : 0 ≤ A := mul_nonneg (by norm_num) hM
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hb₁ (i : Fin 4) : spinSize (Pi.single i 1) ≤ M := by
    have h : spinSize (Pi.single i 1) ≤ L :=
      Finset.single_le_sum (f := fun i : Fin 4 => spinSize (Pi.single i 1))
        (fun _ _ => hn _) (Finset.mem_univ _)
    dsimp [M]
    linarith only [h, hn (1 : Quad), hR]
  have hb₂ (v : Quad) (hv : v = 1 ∨ (∃ i, v = bendProbe i)) : spinSize v ≤ M := by
    rcases hv with rfl | ⟨i,rfl⟩
    · dsimp [M]; linarith only [hL, hR]
    · have h : spinSize (bendProbe i) ≤ R :=
        Finset.single_le_sum (f := fun i => spinSize (bendProbe i))
          (fun _ _ => hn _) (Finset.mem_univ _)
      dsimp [M]
      linarith only [h, hL, hn (1 : Quad)]
  have hK : 400*B*B ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [K]; omega))
  refine ⟨B,K,hB,?_,?_,?_⟩
  · have hs : (total s.bend).natAbs ≤ K := by dsimp [K]; omega
    exact (le_abs_self _).trans (by simpa only [Int.natCast_natAbs] using
      (Nat.cast_le.mpr hs : ((total s.bend).natAbs : ℤ) ≤ K))
  · intro i
    have hp : (bendPair s.bend (bendProbe i)).natAbs ≤ P :=
      Finset.single_le_sum (f := fun i => (bendPair s.bend (bendProbe i)).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hk : (bendPair s.bend (bendProbe i)).natAbs ≤ K := by dsimp [K]; omega
    simpa only [Int.natCast_natAbs] using
      (Nat.cast_le.mpr hk : ((bendPair s.bend (bendProbe i)).natAbs : ℤ) ≤ K)
  · intro Y₁ Y₂ T hY₁ hY₂ hT
    have hceil (Y : ℝ) (hY : 1 ≤ Y) : (⌈A*Y⌉₊ : ℝ) ≤ B*Y :=
      (Nat.ceil_lt_add_one (mul_nonneg hA (zero_le_one.trans hY))).le.trans (by
        dsimp [B]
        linarith only [hY])
    refine ⟨⌈A*Y₁⌉₊,⌈A*Y₂⌉₊, hceil _ hY₁, ?_, ?_, ?_⟩
    · calc
        _ ≤ 400*(B*Y₁)*(B*Y₂) := by gcongr <;> first | exact hceil _ hY₁ | exact hceil _ hY₂
        _ = (400*B*B)*T := by rw [← hT]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hK (hT ▸ mul_nonneg (zero_le_one.trans hY₁) (zero_le_one.trans hY₂))
    · intro l
      refine le_trans ?_ (Nat.le_ceil (A*Y₁))
      have h : 12*spinSize (Pi.single l 1) ≤ A := by dsimp [A]; linarith only [hb₁ l, hn (Pi.single l 1)]
      nlinarith only [mul_le_mul_of_nonneg_right h (zero_le_one.trans hY₁)]
    · intro v hv
      refine le_trans ?_ (Nat.le_ceil (A*Y₂))
      have h : 48*spinSize v ≤ A := by dsimp [A]; linarith only [hb₂ v hv]
      nlinarith only [mul_le_mul_of_nonneg_right h (zero_le_one.trans hY₂)]

end Kontorovich.ApollonianLocalGlobal
