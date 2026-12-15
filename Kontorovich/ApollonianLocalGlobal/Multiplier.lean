module

public import Kontorovich.ApollonianLocalGlobal.Parseval
public import Kontorovich.ApollonianLocalGlobal.SincMass
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Construct the minor multiplier from the exact Fourier coefficients.
The sinc mass bound gives absolute convergence, even at the zero frequency. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open AddCircle CircleMethod

def minorCoeff (W : Window) (k : ℤ) : ℂ :=
  (((if k = 0 then 1 else 0) - majorKernel W (-k) : ℝ) : ℂ)

theorem summable_minorCoeff (W : Window) (hw : W.width ≤ 1) :
    Summable (fun k : ℤ => ‖minorCoeff W k‖) := by
  let L : ℝ := ∑ q ∈ Finset.Ico 1 W.Q,
    ∑ _a ∈ (Finset.range q).filter (Nat.Coprime · q), (1:ℝ)
  have hl : 0 ≤ L := by unfold L; positivity
  have point (k : ℤ) : ‖minorCoeff W k‖ ≤
      (if k = 0 then 1 else 0) + realKernel W (-k) * L := by
    rw [minorCoeff, Complex.norm_real, Real.norm_eq_abs]
    apply (abs_sub _ _).trans
    apply add_le_add
    · split <;> simp
    rw [majorKernel_eq_realKernel_mul, abs_mul, abs_of_nonneg (realKernel_nonneg _ _)]
    apply mul_le_mul_of_nonneg_left _ (realKernel_nonneg W _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    exact (Complex.abs_re_le_norm _).trans_eq (norm_stdExp _)
  apply summable_of_sum_le (c := 1 + 16 * L) (fun _ => norm_nonneg _)
  intro S
  refine (Finset.sum_le_sum (fun k _ => point k)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  apply add_le_add
  · rw [Finset.sum_ite_eq']
    split <;> norm_num
  apply mul_le_mul_of_nonneg_right _ hl
  obtain ⟨v,hv⟩ := S.finite_toSet.bddBelow
  let f (k : ℤ) := (k - v).toNat
  have hf (k : ℤ) (hk : k ∈ S) : (f k : ℤ) = k - v :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hv hk))
  have hi : Set.InjOn f (↑S : Set ℤ) := by
    intro x hx y hy he
    have := congrArg (fun z : ℕ => (z : ℤ)) he
    rw [hf x hx, hf y hy] at this
    omega
  have hm := sum_realKernel_le W hw (-v) (S.image f)
  rw [Finset.sum_image hi] at hm
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun k hk =>
    congrArg (realKernel W) (show -k = -v - (f k : ℤ) by rw [hf k hk]; omega))) hm

def minorMultiplier (W : Window) (hw : W.width ≤ 1) : Signal :=
  ⟨fun x => ∑' k : ℤ, fourier k x • minorCoeff W k, by
    refine continuous_tsum (f := fun k : ℤ => fun x : AddCircle (1:ℝ) =>
      fourier k x • minorCoeff W k) (fun _ => by fun_prop)
      (summable_minorCoeff W hw) ?_
    intro k x
    simp only [norm_smul, fourier_apply, Circle.norm_coe, one_mul, le_refl]⟩

private theorem minorMultiplier_coeff (W : Window) (hw : W.width ≤ 1) (k : ℤ) :
    (fourierCoeff (⇑(minorMultiplier W hw)) k).re =
      (if k = 0 then 1 else 0) - majorKernel W (-k) := by
  have h : fourierCoeff (⇑(minorMultiplier W hw)) = minorCoeff W :=
    fourierCoeff_tsum_fourier_smul (summable_minorCoeff W hw)
  rw [h, minorCoeff, Complex.ofReal_re]

theorem minor_square_bound (s : Seed) (W : Window) (hw : W.width ≤ 1) (A : Finset ℕ) :
    (∑ n ∈ A, minor s W n ^ 2) ≤ signalEnergy (minorSignal s W (minorMultiplier W hw)) :=
  minor_square_le_energy s W _ (minorMultiplier_coeff W hw) A

end Kontorovich.ApollonianLocalGlobal
