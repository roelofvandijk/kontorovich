module
public import Kontorovich.ApollonianLocalGlobal.CosetTent
public import Kontorovich.ApollonianLocalGlobal.WordShell
public import Kontorovich.ApollonianLocalGlobal.CosetSmoothing

/-! BK (5.22). At a fixed spatial pair, disintegrate the list of samples
by the first word. The second sum retains the bend cutoff in (3.3). -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset AddCircle
open scoped Classical
variable {ι κ : Type*}

def WordShell.sampleAt (P : WordShell ι κ) (D : BoxEnsemble) (p : ℕ × ℕ)
    (scale : ℝ) (hs : 0 ≤ scale) (i : ι) (z : κ) : Sample :=
  ⟨P.left i, P.right z, p.1, p.2, D.spatial p * scale, mul_nonneg (D.spatial_nonneg p) hs⟩

def WordShell.rightSum (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
    (T scale : ℝ) (hs : 0 ≤ scale) (D : BoxEnsemble) (p : ℕ × ℕ)
    (w : Sample → ℝ) (t : AddCircle (1:ℝ)) (i : ι) : ℂ :=
  ∑ z ∈ P.J, if T/100 < (orbit s.bend (P.right z ++ P.left i) (σ 0) : ℝ) then
    let r := P.sampleAt D p scale hs i z
    (w r : ℂ) * fourier (-(value s (P.box s σ T scale hs D).window r)) t
  else 0

theorem word_flat_sum {α β M : Type*} [AddCommMonoid M] (l : List α)
    (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private theorem WordShell.discrepancy_eq (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
    (T scale : ℝ) (hs : 0 ≤ scale) (D : BoxEnsemble) (p : ℕ × ℕ) (hp : p ∈ D.box)
    (w : Sample → ℝ) (hw : ∀ r : Sample, (r.x,r.y) ≠ p → w r = 0)
    (t : AddCircle (1:ℝ)) :
    discrepancySignal s (P.box s σ T scale hs D).window w t =
      ∑ i ∈ P.I, P.rightSum s σ T scale hs D p w t i := by
  let W := (P.box s σ T scale hs D).window
  let g : Sample → Signal := fun r => (w r : ℂ) • fourier (-(value s W r))
  let f (x : ℕ × ℕ) := (P.words s (σ 0) T scale hs).map fun a =>
    (⟨a.leftWord,a.rightWord,x.1,x.2,D.spatial x*a.weight,
      mul_nonneg (D.spatial_nonneg x) a.nonneg⟩ : Sample)
  change ((D.box.toList.flatMap f).map g).sum t = _
  rw [word_flat_sum, Finset.sum_map_toList, Finset.sum_eq_single_of_mem p hp]
  · simp only [f, words, List.map_map, Finset.sum_map_toList, indices,
      Finset.sum_filter, Finset.sum_product, ContinuousMap.sum_apply]
    apply sum_congr rfl
    intro i _
    unfold rightSum
    apply sum_congr rfl
    intro z _
    split_ifs <;> simp [g, sampleAt, W]
  · intro x _ hxp
    apply List.sum_eq_zero
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    unfold g
    rw [hw _ hxp, Complex.ofReal_zero]
    ext y
    simp

/-- A bound for the second factor alone costs one first-factor count and
one tent width. No supremum over target integers is needed. -/
theorem WordShell.cosetMass_of_rightSum (P : WordShell ι κ) (s : Seed)
    (σ : Equiv.Perm (Fin 4)) (T scale : ℝ) (hs : 0 ≤ scale) (D : BoxEnsemble)
    (p : ℕ × ℕ) (hp : p ∈ D.box) (n q : ℕ) [NeZero q] (v : Fin 4 → ZMod q)
    (δ : ℝ) (hw : D.width ≤ 1/2)
    (h : ∀ t, ‖t‖ ≤ D.width → ∀ i ∈ P.I,
      ‖P.rightSum s σ T scale hs D p
        (cosetWeightError s (P.box s σ T scale hs D).window p q v) t i‖ ≤ δ) :
    let W := (P.box s σ T scale hs D).window
    |cosetMass s W p n q v - realAtPair s W (realKernel W) p n /
      (localOrbit s W.labels q).card| ≤ W.width * (P.I.card * δ) := by
  intro W
  apply cosetMass_of_discrepancy s W hw p n q v
  intro t ht
  rw [P.discrepancy_eq s σ T scale hs D p hp _ (by
    intro r hr
    simp [cosetWeightError, hr]) t]
  refine (norm_sum_le _ _).trans ((sum_le_sum (h t ht)).trans ?_)
  rw [sum_const, nsmul_eq_mul]

end Kontorovich.ApollonianLocalGlobal
