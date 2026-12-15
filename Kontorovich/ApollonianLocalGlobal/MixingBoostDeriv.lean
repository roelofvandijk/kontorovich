module

public import Kontorovich.ApollonianLocalGlobal.MixingBoost
import all Kontorovich.ApollonianLocalGlobal.MixingBoost
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Ring

/-! Differentiation of spin orbits along the three boosts. -/

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal

open Filter Set
open scoped ContDiff InnerProductSpace Topology

universe u

local instance (priority := low) {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

abbrev BoostEntries := Fin 2 → Fin 2 → ℂ

def bkBoostEntriesMul (A B : BoostEntries) : BoostEntries :=
  fun a b => ∑ c : Fin 2, A a c * B c b

def bkBoostEntriesLeft (A : BoostEntries) : BoostEntries →L[ℝ] BoostEntries :=
  LinearMap.toContinuousLinearMap
    { toFun := bkBoostEntriesMul A
      map_add' := fun B C => by ext a b; simp [bkBoostEntriesMul, Fin.sum_univ_two]; ring
      map_smul' := fun r B => by
        ext a b
        simp [bkBoostEntriesMul, Fin.sum_univ_two, Complex.real_smul]
        ring }

def bkBoostEntriesRight (B : BoostEntries) : BoostEntries →L[ℝ] BoostEntries :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => bkBoostEntriesMul A B
      map_add' := fun A C => by ext a b; simp [bkBoostEntriesMul, Fin.sum_univ_two]; ring
      map_smul' := fun r A => by
        ext a b
        simp [bkBoostEntriesMul, Fin.sum_univ_two, Complex.real_smul]
        ring }

theorem bkBoostEntriesMul_spin (g h : BKSpinGroup) :
    bkSpinEntries (g * h) = bkBoostEntriesMul (bkSpinEntries g) (bkSpinEntries h) := by
  ext a b
  simp [bkSpinEntries, bkBoostEntriesMul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem bkBoost_orbit_hasDerivAt_of_extension
    (ρ : BKUnitaryAction V) {v : V} {γ : ℝ → BKSpinGroup} {a : ℝ} {D : BoostEntries}
    {U : Set BoostEntries} {F : BoostEntries → V}
    (hU : IsOpen U) (ha : bkSpinEntries (γ a) ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (hFeq : ∀ h : BKSpinGroup, bkSpinEntries h ∈ U → F (bkSpinEntries h) = ρ.operator h v)
    (hD : HasDerivAt (fun t => bkSpinEntries (γ t)) D a) :
    HasDerivAt (fun t => ρ.operator (γ t) v) (fderiv ℝ F (bkSpinEntries (γ a)) D) a := by
  have hd := ((hF.differentiableOn (by simp) _ ha).differentiableAt (hU.mem_nhds ha)).hasFDerivAt
  refine (hd.comp_hasDerivAt a hD).congr_of_eventuallyEq ?_
  filter_upwards [hD.continuousAt.preimage_mem_nhds (hU.mem_nhds ha)] with t ht
  exact (hFeq (γ t) ht).symm

public theorem bkSmoothVector_boost_translate
    (ρ : BKUnitaryAction V) {v : V} (hv : bkSmoothVector ρ v) (a : BKSpinGroup) :
    bkSmoothVector ρ (ρ.operator a v) := fun g => by
  obtain ⟨U, F, hU, hga, hF, hFeq⟩ := hv (g * a)
  let R := bkBoostEntriesRight (bkSpinEntries a)
  have he (h : BKSpinGroup) : R (bkSpinEntries h) = bkSpinEntries (h * a) :=
    (bkBoostEntriesMul_spin h a).symm
  refine ⟨R ⁻¹' U, F ∘ R, hU.preimage R.continuous, ?_,
    hF.comp R.contDiff.contDiffOn (fun _ hx => hx), ?_⟩
  · change R (bkSpinEntries g) ∈ U
    rwa [he]
  · intro h hh
    change F (R (bkSpinEntries h)) = ρ.operator h (ρ.operator a v)
    rw [he, ← ρ.map_mul]
    exact hFeq (h * a) ((he h) ▸ hh)

public theorem bkBoost_orbit_hasDerivAt_zero
    (ρ : BKUnitaryAction V) {v : V} (hv : bkSmoothVector ρ v) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => ρ.operator (bkBoost i t) v) (bkBoostDerivative ρ i v) 0 := by
  obtain ⟨U,F,hU,ha,hF,hFeq⟩ := hv (bkBoost i 0)
  exact (bkBoost_orbit_hasDerivAt_of_extension ρ hU ha hF hFeq
    (bkBoost_entries_hasDerivAt_zero i)).differentiableAt.hasDerivAt

public theorem bkBoost_orbit_hasDerivAt
    (ρ : BKUnitaryAction V) {v : V} (hv : bkSmoothVector ρ v) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ρ.operator (bkBoost i r) v)
      (ρ.operator (bkBoost i t) (bkBoostDerivative ρ i v)) t := by
  let T := (ρ.operator (bkBoost i t)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have h0 := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (bkBoost_orbit_hasDerivAt_zero ρ hv i)
  have h0' : HasDerivAt (⇑T ∘ fun r : ℝ => ρ.operator (bkBoost i r) v)
      (T (bkBoostDerivative ρ i v)) (t - t) := by simpa only [sub_self] using h0
  refine (h0'.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  change ρ.operator (bkBoost i r) v =
    ρ.operator (bkBoost i t) (ρ.operator (bkBoost i (r-t)) v)
  rw [← ρ.map_mul, ← bkBoost_add, add_comm t, sub_add_cancel]

public theorem bkBoostDerivative_smooth
    (ρ : BKUnitaryAction V) {v : V} (hv : bkSmoothVector ρ v) (i : Fin 3) :
    bkSmoothVector ρ (bkBoostDerivative ρ i v) := fun g => by
  obtain ⟨U, F, hU, hgU, hF, hFeq⟩ := hv g
  let R := bkBoostEntriesRight (bkBoostGen i)
  let G (M : BoostEntries) := fderiv ℝ F M (R M)
  refine ⟨U, G, hU, hgU, (hF.fderiv_of_isOpen hU (by simp)).clm_apply R.contDiff.contDiffOn,
    fun h hh => ?_⟩
  let L := bkBoostEntriesLeft (bkSpinEntries h)
  have hd := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (bkBoost_entries_hasDerivAt_zero i)
  have heq : (⇑L ∘ fun r => bkSpinEntries (bkBoost i r)) =
      fun r => bkSpinEntries (h * bkBoost i r) :=
    funext fun r => (bkBoostEntriesMul_spin h (bkBoost i r)).symm
  rw [heq] at hd
  have hd' : HasDerivAt (fun r => bkSpinEntries (h * bkBoost i r)) (R (bkSpinEntries h)) 0 := hd
  have h0 : bkSpinEntries (h * bkBoost i 0) ∈ U := by simpa [bkBoost_zero] using hh
  have h1 := bkBoost_orbit_hasDerivAt_of_extension ρ hU h0 hF hFeq hd'
  rw [bkBoost_zero, mul_one] at h1
  let T := (ρ.operator h).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have h2 := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (bkBoost_orbit_hasDerivAt_zero ρ hv i)
  have heq' : (⇑T ∘ fun r => ρ.operator (bkBoost i r) v) =
      fun r => ρ.operator (h * bkBoost i r) v :=
    funext fun r => (ρ.map_mul h (bkBoost i r) v).symm
  rw [heq'] at h2
  exact h1.unique h2

public theorem bkBoostDerivative_skew_adjoint (ρ : BKUnitaryAction V) (i : Fin 3) {v w : V}
    (hv : bkSmoothVector ρ v) (hw : bkSmoothVector ρ w) :
    ⟪bkBoostDerivative ρ i v, w⟫_ℂ = -⟪v, bkBoostDerivative ρ i w⟫_ℂ := by
  have hconst : (fun t : ℝ => ⟪ρ.operator (bkBoost i t) v, ρ.operator (bkBoost i t) w⟫_ℂ) =
      fun _ => ⟪v, w⟫_ℂ := funext fun t => (ρ.operator (bkBoost i t)).inner_map_map v w
  have hd := (bkBoost_orbit_hasDerivAt_zero ρ hv i).inner ℂ (bkBoost_orbit_hasDerivAt_zero ρ hw i)
  rw [bkBoost_zero, ρ.map_one, ρ.map_one, hconst] at hd
  exact eq_neg_of_add_eq_zero_right (hd.unique (hasDerivAt_const 0 ⟪v, w⟫_ℂ))

end Kontorovich.ApollonianLocalGlobal
