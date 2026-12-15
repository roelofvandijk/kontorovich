module

public import Kontorovich.ApollonianLocalGlobal.MixingAlmostL2Moments
public import Kontorovich.ApollonianLocalGlobal.MixingIrreducible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cowling–Haagerup–Howe, *Almost L² matrix coefficients*, Theorem 1
at the borderline Frobenius decay on `SL₂(ℂ)`. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set Function MeasureTheory
open scoped InnerProductSpace Pointwise

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private def bkAlmostL2Pair (ρ : BKUnitaryAction V) (x y : V) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ g, ‖⟪x, ρ.operator g y⟫_ℂ‖ * bkFrobenius g ^ 2 ≤ D

private theorem bk_almostL2_orbit_pair (ρ : BKUnitaryAction V) (v : V) {C : ℝ}
    (hC : 0 ≤ C) (hcoef : ∀ g, ‖⟪ρ.operator g v,v⟫_ℂ‖ ≤ C*(bkFrobenius g)^(-(2:ℝ)))
    (a b : BKSpinGroup) :
    bkAlmostL2Pair ρ (ρ.operator a v) (ρ.operator b v) := by
  refine ⟨C*(bkFrobenius a*bkFrobenius b⁻¹)^2, by positivity, ?_⟩
  intro g
  let k := a⁻¹*g*b
  have he : a*k*b⁻¹ = g := by simp [k, mul_assoc]
  have hk : bkFrobenius g ≤ bkFrobenius a*bkFrobenius k*bkFrobenius b⁻¹ := by
    calc
      _ = bkFrobenius (a*k*b⁻¹) := by rw [he]
      _ ≤ bkFrobenius (a*k)*bkFrobenius b⁻¹ := bk_almostL2_frob_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (bk_almostL2_frob_mul _ _) (bkFrobenius_pos _).le
  have hi : ⟪ρ.operator a v, ρ.operator g (ρ.operator b v)⟫_ℂ = ⟪v, ρ.operator k v⟫_ℂ := by
    rw [← (ρ.operator a⁻¹).inner_map_map, ← ρ.map_mul, inv_mul_cancel, ρ.map_one, ← ρ.map_mul,
      ← ρ.map_mul]
  have hc : ‖⟪v, ρ.operator k v⟫_ℂ‖ * bkFrobenius k^2 ≤ C := by
    rw [norm_inner_symm]
    have h := hcoef k
    rw [Real.rpow_neg (bkFrobenius_pos k).le, Real.rpow_two, ← div_eq_mul_inv] at h
    exact (le_div_iff₀ (pow_pos (bkFrobenius_pos k) 2)).1 h
  rw [hi]
  calc
    _ ≤ ‖⟪v, ρ.operator k v⟫_ℂ‖ * (bkFrobenius a*bkFrobenius k*bkFrobenius b⁻¹)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bkFrobenius_pos _).le hk _) (norm_nonneg _)
    _ = (‖⟪v, ρ.operator k v⟫_ℂ‖ * bkFrobenius k^2) * (bkFrobenius a*bkFrobenius b⁻¹)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)

private theorem bk_almostL2_span_pair (ρ : BKUnitaryAction V) (v : V)
    (h : ∀ a b, bkAlmostL2Pair ρ (ρ.operator a v) (ρ.operator b v)) :
    ∀ x ∈ Submodule.span ℂ (range fun g => ρ.operator g v),
    ∀ y ∈ Submodule.span ℂ (range fun g => ρ.operator g v), bkAlmostL2Pair ρ x y := by
  intro x hx y hy
  refine Submodule.span_induction₂ (p := fun x y _ _ => bkAlmostL2Pair ρ x y) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact h a b
  · intro y _
    exact ⟨0, le_rfl, by simp⟩
  · intro x _
    exact ⟨0, le_rfl, by simp⟩
  · rintro x y z _ _ _ ⟨D,hD,hx⟩ ⟨E,hE,hy⟩
    refine ⟨D+E, add_nonneg hD hE, fun g => ?_⟩
    rw [inner_add_left]
    exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (sq_nonneg _)).trans
      (by rw [add_mul]; exact add_le_add (hx g) (hy g))
  · rintro x y z _ _ _ ⟨D,hD,hy⟩ ⟨E,hE,hz⟩
    refine ⟨D+E, add_nonneg hD hE, fun g => ?_⟩
    rw [map_add, inner_add_right]
    exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (sq_nonneg _)).trans
      (by rw [add_mul]; exact add_le_add (hy g) (hz g))
  · rintro c x y _ _ ⟨D,hD,hd⟩
    refine ⟨‖c‖*D, by positivity, fun g => ?_⟩
    rw [inner_smul_left, norm_mul, Complex.norm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd g) (norm_nonneg _)
  · rintro c x y _ _ ⟨D,hD,hd⟩
    refine ⟨‖c‖*D, by positivity, fun g => ?_⟩
    rw [map_smul, inner_smul_right, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd g) (norm_nonneg _)

private theorem bk_almostL2_span_dense (ρ : BKUnitaryAction V) (hirr : BKTopologicallyIrreducible ρ)
    (v : V) (hv : v ≠ 0) : Dense (Submodule.span ℂ (range fun g => ρ.operator g v) : Set V) := by
  let W := Submodule.span ℂ (range fun g => ρ.operator g v)
  have hW (g : BKSpinGroup) : W ≤ W.comap (ρ.operator g).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k,rfl⟩
    change ρ.operator g (ρ.operator k v) ∈ W
    exact Submodule.subset_span ⟨g*k, ρ.map_mul g k v⟩
  have hInv (g : BKSpinGroup) (x : V) (hx : x ∈ W.topologicalClosure) :
      ρ.operator g x ∈ W.topologicalClosure :=
    closure_minimal
      (fun z hz => by
        change ρ.operator g z ∈ closure (W : Set V)
        exact subset_closure (show ρ.operator g z ∈ W from hW g hz))
      (isClosed_closure.preimage (ρ.operator g).continuous) hx
  have hvW : v ∈ W := Submodule.subset_span ⟨1, ρ.map_one v⟩
  have hbot : W.topologicalClosure ≠ ⊥ := by
    intro he
    have hh := W.le_topologicalClosure hvW
    rw [he] at hh
    exact hv (by simpa using hh)
  have htop := (hirr.2 W.topologicalClosure isClosed_closure hInv).resolve_left hbot
  intro x
  change x ∈ W.topologicalClosure
  simp [htop]

private def BKTestFun.almostL2Power (f : BKTestFun) : ℕ → BKTestFun
  | 0 => f
  | n+1 => f.almostL2Conv (f.almostL2Power n)

private theorem bk_almostL2_power_support (f : BKTestFun) {R : ℝ}
    (hR : ∀ g ∈ support f, bkFrobenius g ≤ R) (n : ℕ) :
    ∀ g ∈ support (f.almostL2Power n), bkFrobenius g ≤ R^(n+1) := by
  induction n with
  | zero => simpa [BKTestFun.almostL2Power] using hR
  | succ n ih =>
    intro x hx
    change x ∈ support (f.almostL2Conv (f.almostL2Power n)) at hx
    obtain ⟨g,hg,k,hk,rfl⟩ := f.almostL2Conv_support _ hx
    rw [pow_succ' R (n+1)]
    exact (bk_almostL2_frob_mul _ _).trans
      (mul_le_mul (hR _ hg) (ih _ hk) (bkFrobenius_pos _).le ((bkFrobenius_pos g).le.trans (hR _ hg)))

private theorem bk_almostL2_rep_power [CompleteSpace V] (ρ : BKUnitaryAction V)
    (f : BKTestFun) (n : ℕ) : bkIntRep ρ (f.almostL2Power n) = (bkIntRep ρ f)^(n+1) := by
  induction n with
  | zero => simp [BKTestFun.almostL2Power]
  | succ n ih =>
    rw [BKTestFun.almostL2Power, bkIntRep_almostL2Conv, ih, pow_succ' (bkIntRep ρ f) (n+1)]

private theorem bk_almostL2_power_l2 (f : BKTestFun) (n : ℕ) :
    ‖(f.almostL2Power n).almostL2Vector‖ ≤ ‖bkIntRep bkLeftReg f‖^n * ‖f.almostL2Vector‖ := by
  induction n with
  | zero => simp [BKTestFun.almostL2Power]
  | succ n ih =>
    rw [BKTestFun.almostL2Power, bkIntRep_leftReg_almostL2Conv, pow_succ']
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)

/-- A single nonzero coefficient at the borderline decay implies reduced norm dominance
for an irreducible unitary representation. -/
theorem bk_almostL2_intRep_norm_le [CompleteSpace V]
    (ρ : BKUnitaryAction V) (hirr : BKTopologicallyIrreducible ρ) (v : V) (hv : v ≠ 0)
    {C : ℝ} (hcoef : ∀ g, ‖⟪ρ.operator g v,v⟫_ℂ‖ ≤ C*(bkFrobenius g)^(-(2:ℝ)))
    (f : BKTestFun) :
    ‖bkIntRep ρ f‖ ≤ ‖bkIntRep bkLeftReg f‖ := by
  let k := f.almostL2Star.almostL2Conv f
  let B := bkIntRep ρ k
  let b := ‖bkIntRep bkLeftReg k‖
  have hb : 0 ≤ b := norm_nonneg _
  have hB : B = star (bkIntRep ρ f) * bkIntRep ρ f := by
    rw [show B = bkIntRep ρ (f.almostL2Star.almostL2Conv f) from rfl, bkIntRep_almostL2Conv,
      bkIntRep_almostL2Star, ContinuousLinearMap.star_eq_adjoint]
  have hBL : b = ‖bkIntRep bkLeftReg f‖^2 := by
    dsimp only [b, k]
    rw [bkIntRep_almostL2Conv, bkIntRep_almostL2Star, ← ContinuousLinearMap.star_eq_adjoint,
      pow_two]
    exact CStarRing.norm_star_mul_self (x := bkIntRep bkLeftReg f)
  have hBs : IsSelfAdjoint B := by rw [hB]; exact IsSelfAdjoint.star_mul_self _
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hcoef 1)) (Real.rpow_pos_of_pos (bkFrobenius_pos _) _)
  let W := Submodule.span ℂ (range fun g => ρ.operator g v)
  have hd : Dense (W : Set V) := bk_almostL2_span_dense ρ hirr v hv
  obtain ⟨S,hS⟩ := k.compact'.exists_bound_of_continuousOn bk_almostL2_frob_continuous.continuousOn
  let R := max 1 S
  have hR : 1 ≤ R := le_max_left _ _
  have hRk (g : BKSpinGroup) (hg : g ∈ support k) : bkFrobenius g ≤ R := by
    have hh := hS g (subset_tsupport _ hg)
    rw [Real.norm_of_nonneg (bkFrobenius_pos _).le] at hh
    exact hh.trans (le_max_right _ _)
  let D := (1024*bkCHHHaar.real spinUnitBall)*R^4
  have hD : 0 ≤ D := by dsimp [D]; positivity [measureReal_nonneg (μ := bkCHHHaar) (s := spinUnitBall)]
  have hw (w : V) (hwW : w ∈ W) : ‖B w‖ ≤ b*‖w‖ := by
    obtain ⟨L,hL,hcoef'⟩ := bk_almostL2_span_pair ρ v
      (bk_almostL2_orbit_pair ρ v hC hcoef) w hwW w hwW
    let M := (L*Real.sqrt D)*2*‖k.almostL2Vector‖
    refine bk_almostL2_norm_apply_of_moments B hBs w (M := M) hb (by dsimp [M]; positivity) ?_
    intro n hn
    let m := 2*n-1
    have hm : m+1 = 2*n := by dsimp [m]; omega
    let F := k.almostL2Power m
    have hpow : bkIntRep ρ F = B^(2*n) := (bk_almostL2_rep_power ρ k m).trans (by rw [hm])
    rw [← hpow]
    have h₁ := bk_almostL2_moment ρ w hL hR hcoef' (m+1) (by omega) F (bk_almostL2_power_support k hRk m)
    have h₂ : ‖F.almostL2Vector‖ ≤ b^m * ‖k.almostL2Vector‖ := bk_almostL2_power_l2 k m
    refine (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans_eq ?_
    change L*Real.sqrt D*((m+1:ℕ):ℝ)*(b^m*‖k.almostL2Vector‖) = _
    rw [hm, Nat.cast_mul, Nat.cast_ofNat]
    dsimp only [M, m]
    ring
  have hc : IsClosed {w : V | ‖B w‖ ≤ b*‖w‖} :=
    isClosed_le B.continuous.norm (continuous_const.mul continuous_norm)
  have hnormB : ‖B‖ ≤ b := by
    refine ContinuousLinearMap.opNorm_le_bound B hb fun w => ?_
    have hle : closure (W : Set V) ⊆ {w : V | ‖B w‖ ≤ b*‖w‖} := closure_minimal hw hc
    exact hle (hd w)
  have hns : ‖B‖ = ‖bkIntRep ρ f‖^2 := by
    rw [hB, pow_two]
    exact CStarRing.norm_star_mul_self (x := bkIntRep ρ f)
  rw [hns, hBL] at hnormB
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnormB

end Kontorovich.ApollonianLocalGlobal
