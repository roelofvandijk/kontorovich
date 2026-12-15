module

public import Kontorovich.ApollonianLocalGlobal.MixingRepSpherical
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compact Casimir identities for the nonspherical part of BK (4.7).
Write U for the compact infinitesimal rotations and P for the boosts.
The mixed Casimir Z commutes with the rotations. On a minimal compact
type n the lower constituent n−2 is absent. This leaves an identity
between the transverse derivatives and the longitudinal boost. -/
noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable (U P : Fin 3 → E →ₗ[ℂ] E)

@[expose] public def bkCompactSquare : E →ₗ[ℂ] E :=
  ∑ i, (U i).comp (U i)

@[expose] public def bkMixedSquare : E →ₗ[ℂ] E :=
  ∑ i, (P i).comp (U i)

/-- The infinitesimal rotations act on the three operators by the vector representation. -/
public structure BKRotationTriple : Prop where
  diag : ∀ i v, U i (P i v) = P i (U i v)
  pos : ∀ i v, U i (P (i+1) v) = P (i+1) (U i v) + (2:ℂ) • P (i+2) v
  neg : ∀ i v, U i (P (i+2) v) = P (i+2) (U i v) - (2:ℂ) • P (i+1) v

theorem bk_rotation_mixed (hu : BKRotationTriple U U) (hp : BKRotationTriple U P)
    (i : Fin 3) (v : E) :
    U i (bkMixedSquare U P v) = bkMixedSquare U P (U i v) := by
  have h (x : E) : bkMixedSquare U P x =
      P i (U i x) + P (i+1) (U (i+1) x) + P (i+2) (U (i+2) x) := by
    fin_cases i <;> simp [bkMixedSquare,Fin.sum_univ_succ,Fin.add_def] <;> abel
  rw [h,h,map_add,map_add,hp.diag,hp.pos,hp.neg,hu.pos,hu.neg,map_add,map_sub,map_smul,map_smul]
  module

theorem bk_rotation_square (hp : BKRotationTriple U P) (i : Fin 3) (v : E) :
    bkCompactSquare U (P i v) =
      P i (bkCompactSquare U v) + (4:ℂ) •
        (P (i+1) (U (i+2) v) - P (i+2) (U (i+1) v)) - (8:ℂ) • P i v := by
  have h (x : E) : bkCompactSquare U x =
      U i (U i x) + U (i+1) (U (i+1) x) + U (i+2) (U (i+2) x) := by
    fin_cases i <;> simp [bkCompactSquare,Fin.sum_univ_succ,Fin.add_def] <;> abel
  have h1 (x : E) : U (i+1) (P i x) = P i (U (i+1) x) - (2:ℂ) • P (i+2) x := by
    ((convert (by simpa only [add_assoc,show (1:Fin 3)+2=0 by decide,add_zero,one_add_one_eq_two] using hp.neg (i+1) x) using 1; ac_rfl))
  have h2 (x : E) : U (i+2) (P i x) = P i (U (i+2) x) + (2:ℂ) • P (i+1) x := by
    simpa only [add_assoc,show (2:Fin 3)+1=0 by decide,add_zero,show (2:Fin 3)+2=1 by decide] using hp.pos (i+2) x
  have ha : U (i+1) (P (i+2) v) = P (i+2) (U (i+1) v) + (2:ℂ) • P i v := by
    ((convert (by simpa only [add_assoc,show (1:Fin 3)+2=0 by decide,add_zero,one_add_one_eq_two] using hp.pos (i+1) v) using 1 <;> ac_rfl))
  have hb : U (i+2) (P (i+1) v) = P (i+1) (U (i+2) v) - (2:ℂ) • P i v := by
    simpa only [add_assoc,show (2:Fin 3)+1=0 by decide,add_zero,show (2:Fin 3)+2=1 by decide] using hp.neg (i+2) v
  rw [h,h,hp.diag,hp.diag,h1,h2,map_sub,map_smul,h1,ha,map_add (U (i+2)),map_smul,h2,hb,map_add (P i),map_add (P i)]
  module

theorem bk_mixed_commute (hu : BKRotationTriple U U) (hp : BKRotationTriple U P) (v : E) :
    bkCompactSquare U (bkMixedSquare U P v) = bkMixedSquare U P (bkCompactSquare U v) := by
  simp only [bkCompactSquare,LinearMap.sum_apply,LinearMap.comp_apply,map_sum,
    bk_rotation_mixed U P hu hp]

theorem bk_rotation_lower (hu : BKRotationTriple U U) (hp : BKRotationTriple U P)
    (n : ℂ) (v : E) (hv : bkCompactSquare U v = (-(n*(n+2))) • v) :
    let W := (P 1 (U 2 v) - P 2 (U 1 v)) + n • P 0 v
    bkCompactSquare U W = (-(n*(n-2))) • W + (4:ℂ) • bkMixedSquare U P (U 0 v) := by
  intro W
  have hc (i : Fin 3) : bkCompactSquare U (U i v) = (-(n*(n+2))) • U i v := by
    have h := (bk_rotation_mixed U U hu hu i v).symm
    change bkCompactSquare U (U i v) = U i (bkCompactSquare U v) at h
    rw [h,hv,map_smul]
  have hc' : U 1 (U 1 v) + U 2 (U 2 v) = (-(n*(n+2))) • v - U 0 (U 0 v) := by
    rw [← hv]
    simp only [bkCompactSquare,Fin.sum_univ_three,LinearMap.add_apply,LinearMap.comp_apply]
    abel
  have h1 : U 0 (U 1 v) = U 1 (U 0 v) + (2:ℂ) • U 2 v := hu.pos 0 v
  have h2 : U 0 (U 2 v) = U 2 (U 0 v) - (2:ℂ) • U 1 v := hu.neg 0 v
  have h3 := congrArg (P 0) hc'
  simp only [map_add,map_sub,map_smul] at h3
  have h4 : P 0 (U 1 (U 1 v)) = (-(n*(n+2))) • P 0 v - P 0 (U 0 (U 0 v)) - P 0 (U 2 (U 2 v)) :=
    eq_sub_of_add_eq h3
  unfold W
  rw [map_add,map_sub,map_smul,bk_rotation_square U P hp 1,bk_rotation_square U P hp 2,
    bk_rotation_square U P hp 0,hc,hc,hv]
  simp only [show (1:Fin 3)+2=0 by decide,show (2:Fin 3)+2=1 by decide,
    show (2:Fin 3)+1=0 by decide,show (1:Fin 3)+1=2 by decide,zero_add,h1,h2,
    bkMixedSquare,Fin.sum_univ_three,LinearMap.add_apply,LinearMap.comp_apply,map_add,map_sub,map_smul,h4]
  module

theorem bk_rotation_upper_vanish {B : Type*} [AddCommGroup B] [Module ℂ B]
    (hu : BKRotationTriple U U) (hp : BKRotationTriple U P)
    {n m : ℕ} (hm : n < m) (v : E)
    (hv : bkCompactSquare U v = (-((n:ℂ)*(n+2))) • v)
    (T : E →ₗ[ℂ] B) (hT : ∀ w, T (bkCompactSquare U w) = (-((m:ℂ)*(m+2))) • T w) :
    T (P 1 (U 2 v) - P 2 (U 1 v) + (n:ℂ) • P 0 v) = 0 := by
  have hnm : (n:ℝ) < m := by exact_mod_cast hm
  have h₁ : -((m:ℂ)*(m+2)) ≠ -((n:ℂ)*(n+2)) := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    nlinarith
  have h₂ : -((m:ℂ)*(m+2)) ≠ -((n:ℂ)*(n-2)) := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    nlinarith
  have hc : bkCompactSquare U (U 0 v) = (-((n:ℂ)*(n+2))) • U 0 v := by
    have h := (bk_rotation_mixed U U hu hu 0 v).symm
    change bkCompactSquare U (U 0 v) = U 0 (bkCompactSquare U v) at h
    rw [h,hv,map_smul]
  have hz : T (bkMixedSquare U P (U 0 v)) = 0 := by
    have h := hT (bkMixedSquare U P (U 0 v))
    rw [bk_mixed_commute U P hu hp,hc,map_smul,map_smul] at h
    exact (smul_eq_zero.mp (by rw [sub_smul,sub_eq_zero]; exact h.symm :
      (-((m:ℂ)*(m+2)) - -((n:ℂ)*(n+2))) • T (bkMixedSquare U P (U 0 v)) = 0)).resolve_left (sub_ne_zero.mpr h₁)
  have he := congrArg T (bk_rotation_lower U P hu hp n v hv)
  simp only [hT,map_add T,map_smul T,hz,smul_zero,add_zero] at he
  apply (smul_eq_zero.mp (show (-((m:ℂ)*(m+2)) - -((n:ℂ)*(n-2))) •
    T (P 1 (U 2 v) - P 2 (U 1 v) + (n:ℂ) • P 0 v) = 0 from by rw [sub_smul,sub_eq_zero]; simpa only [map_add,map_smul] using he)).resolve_left
  exact sub_ne_zero.mpr h₂

public theorem bk_minimal_boost_identity {B : Type*} [AddCommGroup B] [Module ℂ B]
    (hu : BKRotationTriple U U) (hp : BKRotationTriple U P)
    (n : ℕ) (v : E) (hv : bkCompactSquare U v = (-((n:ℂ)*(n+2))) • v)
    (T : E →ₗ[ℂ] B) (Q : ℕ → B →ₗ[ℂ] B)
    (hext : ∀ x y, (∀ m, Q m x = Q m y) → x = y)
    (horth : ∀ m, Q m (Q n (T (P 0 v))) = if m = n then Q n (T (P 0 v)) else 0)
    (hmin : ∀ m < n, Q m = 0)
    (hcas : ∀ m w, Q m (T (bkCompactSquare U w)) = (-((m:ℂ)*(m+2))) • Q m (T w)) :
    T (P 1 (U 2 v) - P 2 (U 1 v) + (n:ℂ) • P 0 v) =
      ((n:ℂ)+2) • Q n (T (P 0 v)) := by
  apply hext
  intro m
  rw [map_smul (Q m),horth]
  rcases lt_trichotomy m n with h|rfl|h
  · rw [ite_eq_right h.ne,hmin m h,LinearMap.zero_apply,smul_zero]
  · rw [ite_eq_left rfl]
    have hc := hcas m (P 0 v)
    rw [bk_rotation_square U P hp,hv,map_smul (P 0),zero_add,zero_add] at hc
    simp only [map_sub,map_add,map_smul] at hc ⊢
    have he := congrArg (fun z : B => ((4:ℂ)⁻¹) • z) hc
    linear_combination (norm := module) he
  · rw [ite_eq_right h.ne',smul_zero]
    exact bk_rotation_upper_vanish U P hu hp h v hv ((Q m).comp T) (hcas m)

end Kontorovich.ApollonianLocalGlobal
