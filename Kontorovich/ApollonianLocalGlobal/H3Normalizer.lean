module

public import Kontorovich.ApollonianLocalGlobal.H3NormalizerAction
import Kontorovich.ApollonianLocalGlobal.ChamberMoves
import Mathlib.Tactic.Group

/-! Relabelling the Descartes coordinates conjugates the even reflection group. -/

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Matrix

theorem realReflect_perm (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (x : RealQuad) :
    (realReflect (σ i) x) ∘ σ = realReflect i (x ∘ σ) := by
  have hh : realHeight (x ∘ σ) = realHeight x := by
    simpa [realHeight, Fin.sum_univ_four, add_assoc] using Equiv.sum_comp σ x
  funext j
  simp [realReflect, hh]

theorem realOrbit_perm (σ : Equiv.Perm (Fin 4)) (x : RealQuad) (w : List (Fin 4)) :
    (realOrbit x w) ∘ σ = realOrbit (x ∘ σ) (w.map σ.symm) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    change realOrbit (realReflect i x) w ∘ σ =
      realOrbit (realReflect (σ.symm i) (x ∘ σ)) (w.map σ.symm)
    have h := realReflect_perm σ (σ.symm i) x
    rw [Equiv.apply_symm_apply] at h
    rw [ih, h]

theorem spin_lifted_word_action (a : bkAppendixGroup) (w : List (Fin 4))
    (ha : ∀ v, spinAct a.val (spinForm v) = spinForm (orbit v w)) (x : RealQuad) :
    bisectorHyperbolicAction (bkAppendixSpinEmbedding a.val) (encodeSpin x) =
      encodeSpin (realOrbit x w) := by
  have hh : (bisectorHyperbolicAction (bkAppendixSpinEmbedding a.val) (encodeSpin x))ᴴ =
      bisectorHyperbolicAction (bkAppendixSpinEmbedding a.val) (encodeSpin x) := by
    simp [bisectorHyperbolicAction, Matrix.mul_assoc, encodeSpin_hermitian]
  rw [← encodeSpin_decodeSpin _ hh, decodeSpin_action a _ (encodeSpin_hermitian x),
    decodeSpin_encodeSpin]
  apply congrArg encodeSpin
  apply chamber_real_eq
  intro v
  exact spinForm_injective (((spinWord_spec a).2 v).symm.trans (ha v))

theorem bisectorHyperbolicAction_inv_perm (g : BisectorSL2) (σ : Equiv.Perm (Fin 4))
    (hg : ∀ x : RealQuad, bisectorHyperbolicAction g (encodeSpin x) = encodeSpin (x ∘ σ))
    (x : RealQuad) : bisectorHyperbolicAction g⁻¹ (encodeSpin x) = encodeSpin (x ∘ σ.symm) := by
  have he : (x ∘ σ.symm) ∘ σ = x := by
    funext j
    simp
  have hp := hg (x ∘ σ.symm)
  rw [he] at hp
  rw [← hp, ← bisectorHyperbolicAction_mul, inv_mul_cancel, bisectorHyperbolicAction_one]

/-- A spin lift of a coordinate permutation conjugates the signed level-one group into itself. -/
theorem h3LevelOne_conj_mem (g : BisectorSL2) (σ : Equiv.Perm (Fin 4))
    (hg : ∀ x : RealQuad, bisectorHyperbolicAction g (encodeSpin x) = encodeSpin (x ∘ σ))
    {a : BisectorSL2} (ha : a ∈ bkAppendixH3Subgroup 1) :
    g * a * g⁻¹ ∈ bkAppendixH3Subgroup 1 := by
  rw [spin_level_one] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  let v : bkAppendixGroup := ⟨k, hk⟩
  let w := spinWord v
  obtain ⟨b, hb, hbword⟩ := spin_lift_even (w.map σ.symm) (by
    simpa [w] using (spinWord_spec v).1)
  have he (x : RealQuad) :
      bisectorHyperbolicAction (g * bkAppendixSpinEmbedding k * g⁻¹) (encodeSpin x) =
        bisectorHyperbolicAction (bkAppendixSpinEmbedding b) (encodeSpin x) := by
    change bisectorHyperbolicAction (g * bkAppendixSpinEmbedding v.val * g⁻¹) (encodeSpin x) =
      bisectorHyperbolicAction (bkAppendixSpinEmbedding (⟨b, hb⟩ : bkAppendixGroup).val) (encodeSpin x)
    rw [bisectorHyperbolicAction_mul, bisectorHyperbolicAction_mul g,
      bisectorHyperbolicAction_inv_perm g σ hg, spin_lifted_word_action v w (spinWord_spec v).2,
      hg, realOrbit_perm, spin_lifted_word_action ⟨b, hb⟩ _ hbword]
    have hcomp : (x ∘ σ.symm) ∘ σ = x := by
      funext j
      simp
    rw [hcomp]
  let d := (bkAppendixSpinEmbedding b)⁻¹ * (g * bkAppendixSpinEmbedding k * g⁻¹)
  have hker : d = 1 ∨ d = -1 := by
    apply bisectorHyperbolicAction_kernel
    intro x
    dsimp only [d]
    rw [bisectorHyperbolicAction_mul, he, ← bisectorHyperbolicAction_mul,
      inv_mul_cancel, bisectorHyperbolicAction_one]
  have hd : d ∈ bkAppendixH3Subgroup 1 := by
    rcases hker with h₁ | h₂
    · rw [h₁]
      exact Subgroup.one_mem _
    rw [h₂]
    obtain ⟨z, hz, hz'⟩ := spin_base_center
    have hsign : z = -1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      exact congrArg (fun M : BisectorMatrix => M i j) hz'
    exact hsign ▸ hz
  have hb' : (bkAppendixSpinEmbedding b) ∈ bkAppendixH3Subgroup 1 := by
    rw [spin_level_one]
    exact ⟨b, hb, rfl⟩
  simpa [d, ← mul_assoc] using (bkAppendixH3Subgroup 1).mul_mem hb' hd

/-- Relabelling acts on the signed level-one group by conjugation. -/
noncomputable def h3LevelOne_conjEquiv (g : BisectorSL2) (σ : Equiv.Perm (Fin 4))
    (hg : ∀ x : RealQuad, bisectorHyperbolicAction g (encodeSpin x) = encodeSpin (x ∘ σ)) :
    bkAppendixH3Subgroup 1 ≃* bkAppendixH3Subgroup 1 := by
  refine
    { toFun := fun a => ⟨g * a.val * g⁻¹, h3LevelOne_conj_mem g σ hg a.property⟩
      invFun := fun a => ⟨g⁻¹ * a.val * (g⁻¹)⁻¹,
        h3LevelOne_conj_mem g⁻¹ σ.symm (bisectorHyperbolicAction_inv_perm g σ hg) a.property⟩
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_ }
  · intro a
    apply Subtype.ext
    change g⁻¹ * (g * a.val * g⁻¹) * (g⁻¹)⁻¹ = a.val
    group
  · intro a
    apply Subtype.ext
    change g * (g⁻¹ * a.val * (g⁻¹)⁻¹) * g⁻¹ = a.val
    group
  · intro a b
    apply Subtype.ext
    change g * (a.val * b.val) * g⁻¹ = (g * a.val * g⁻¹) * (g * b.val * g⁻¹)
    group

@[simp] theorem h3LevelOne_conjEquiv_apply (g : BisectorSL2) (σ : Equiv.Perm (Fin 4))
    (hg : ∀ x : RealQuad, bisectorHyperbolicAction g (encodeSpin x) = encodeSpin (x ∘ σ))
    (a : bkAppendixH3Subgroup 1) :
    (h3LevelOne_conjEquiv g σ hg a).val = g * a.val * g⁻¹ := by
  rfl

end Kontorovich.ApollonianLocalGlobal
