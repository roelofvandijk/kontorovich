module
public import Kontorovich.ApollonianLocalGlobal.SpinInnerApprox
public import Kontorovich.ApollonianLocalGlobal.SpinRadialWindow
public import Kontorovich.ApollonianLocalGlobal.Dyadic

/-! BK (5.23). Use the leading form at the two cap centers to choose a radial interval inside the strict window. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical

open scoped Matrix.Norms.Frobenius Matrix

def spinInnerSlope (s : Seed) (σ : Equiv.Perm (Fin 4)) (a : bkAppendixGroup) (p : ℕ × ℕ)
    (x y : BisectorSphere) :=
  linearValue (2*(p.1:ℝ)) p.2 (spinInnerQuad s a x y ∘ σ)

theorem spin_shell_bounds {B : Set ℤ} {k : ℕ} {r : Fin 24} {n : ℕ} (h : n ∈ shell B k r) :
    (2:ℝ)^k ≤ n ∧ (n:ℝ) ≤ 2*2^k := by
  obtain ⟨hn,he,_⟩ := mem_filter.mp h
  have hh := mem_Icc.mp (mem_filter.mp hn).1
  have hl : 2^k ≤ n := by
    rw [← he]
    exact Nat.log2_self_le (by omega)
  have hu : n ≤ 2*2^k := by rw [← pow_succ']; omega
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem spin_inner_interval (A : BisectorCartan) (s : Seed) (σ : Equiv.Perm (Fin 4))
    (a : bkAppendixGroup) (p : ℕ × ℕ) (x y : BisectorSphere)
    (Y T N n K F r : ℝ) (hy : 2 < Y) (ht : 0 < T) (hn : 0 < N)
    (hn₁ : N ≤ n) (hn₂ : n ≤ 2*N) (hk : 1 ≤ K) (hf : 1 ≤ F) (hr : 0 < r)
    (he : spinBendScale s a * (32+256*r*Y) ≤ T/100)
    (he' : (2*(2*(p.1:ℝ))^2 + 4*(2*(p.1:ℝ))*p.2 + 2*(p.2:ℝ)^2 + 1) *
      (spinBendScale s a * (32+256*r*Y)) ≤ N/K)
    (hb : T/50 < Y*spinInnerQuad s a x y (σ 0))
    (hp : 0 < spinInnerSlope s σ a p x y)
    (hl : (1+1/F)*Y ≤ n/spinInnerSlope s σ a p x y)
    (hu : n/spinInnerSlope s σ a p x y ≤ (2-1/F)*Y) :
    ∃ l b : ℝ, Y ≤ l ∧ l + Y/(8*F*K) ≤ b ∧ b ≤ 2*Y ∧
      ∀ g : BisectorSL2, bisectorFrobeniusSq g ∈ Set.Ico l b →
        dist (A.left g) x ≤ 2*r → dist (A.right g) y ≤ 2*r →
        T/100 < spinCutBend s σ a g ∧ |spinCellValue s σ p (spinEmbed a * g) - n| < 2*N/K := by
  obtain ⟨l,b,h₁,h₂,h₃,h₄⟩ := spin_radial_window hn hn₁ hn₂ hp hf hk hl hu
  refine ⟨l,b,h₁,h₂,h₃,?_⟩
  intro g hg hx hz
  have hlow := h₁.trans hg.1
  have hhigh := hg.2.trans_le h₃
  have hpos := hy.trans_le hlow
  have herr : spinBendScale s a * (32+128*r*bisectorFrobeniusSq g) ≤
      spinBendScale s a * (32+256*r*Y) :=
    mul_le_mul_of_nonneg_left (by linarith only [mul_lt_mul_of_pos_left hhigh hr])
      (spinBendScale_nonneg _ _)
  have hv : 0 < spinInnerQuad s a x y (σ 0) := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ Y) h]
  constructor
  · have hh := (abs_le.mp ((spin_inner_quad_approx A s a x y hr g hpos hx hz (σ 0)).trans
      (herr.trans he))).1
    unfold spinCutBend
    linarith only [hh,hb,mul_le_mul_of_nonneg_right hlow hv.le]
  · exact h₄ _ hg _ ((spin_inner_value_approx A s a x y hr g hpos hx hz σ p).trans
      ((mul_le_mul_of_nonneg_left herr (by positivity)).trans he'))

end Kontorovich.ApollonianLocalGlobal
