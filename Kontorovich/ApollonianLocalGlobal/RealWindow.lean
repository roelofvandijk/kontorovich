module

public import Kontorovich.ApollonianLocalGlobal.WordShell
public import Kontorovich.ApollonianLocalGlobal.ShellBounds

/-! BK Lemma 5.4 and §6. The count inside the strict real interval is a
count of factor pairs. It is converted to primitive row mass with the
same spatial and normalization weights as the shell ensemble. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open Finset
open scoped Classical

variable {ι κ : Type*}

def WordShell.wordValue (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
    (p : ℕ × ℕ) (iz : ι × κ) : ℤ :=
  shifted (frame s (P.right iz.2 ++ P.left iz.1) σ) p.1 p.2

/-- Word pairs satisfying the strict interval in BK Lemma 5.4, with the
shift bound imposed by the shell's retained factor indices. -/
def WordShell.innerCount (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
    (T radius : ℝ) (p : ℕ × ℕ) (n : ℕ) : ℕ :=
  ((P.indices s (σ 0) T).filter fun iz =>
    |((P.wordValue s σ p iz - (n : ℤ) : ℤ) : ℝ)| < radius).card

/-- The box arranges row mass as primitive spatial weights times the word
counts in the closed interval. Repetition of a word product is preserved. -/
private theorem WordShell.innerMass_eq (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
    (T scale : ℝ) (hs : 0 ≤ scale) (D : BoxEnsemble) (n : ℕ) :
    let E := P.box s σ T scale hs D
    innerMass s E.window n = ∑ p ∈ E.primitive, D.spatial p * scale *
      (((P.indices s (σ 0) T).filter fun iz =>
        |D.width * ((P.wordValue s σ p iz - (n : ℤ) : ℤ) : ℝ)| ≤ 1/2).card : ℝ) := by
  let E := P.box s σ T scale hs D
  let I := P.indices s (σ 0) T
  let hit (p : ℕ × ℕ) (iz : ι × κ) : Prop :=
    |D.width * ((P.wordValue s σ p iz - (n : ℤ) : ℤ) : ℝ)| ≤ 1/2
  let mk (p : ℕ × ℕ) (iz : ι × κ) : Sample :=
    ⟨P.left iz.1, P.right iz.2, p.1, p.2, D.spatial p * scale,
      mul_nonneg (D.spatial_nonneg p) hs⟩
  let f (r : Sample) : ℝ :=
    if |D.width * ((value s E.window r - (n : ℤ) : ℤ) : ℝ)| ≤ 1/2 then
      exactWeight r else 0
  have collect (ps : List (ℕ × ℕ)) :
      ((ps.flatMap (fun p => I.toList.map (mk p))).map f).sum =
        (ps.map fun p => ((I.toList.map (mk p)).map f).sum).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, ih]
  have hrows : E.window.rows = E.box.toList.flatMap (fun p => I.toList.map (mk p)) := by
    simp only [E, BoxEnsemble.window, WordShell.box, rectangularRows, WordShell.words,
      List.map_map, Function.comp_def, BoxEnsemble.box, mk, I]
  dsimp only
  unfold innerMass
  rw [hrows]
  change ((E.box.toList.flatMap (fun p => I.toList.map (mk p))).map f).sum =
    ∑ p ∈ E.primitive, D.spatial p * scale * ((I.filter (hit p)).card : ℝ)
  rw [collect, Finset.sum_map_toList, BoxEnsemble.primitive, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [List.map_map, Finset.sum_map_toList]
  split_ifs with hp
  · calc
      _ = ∑ iz ∈ I, if hit p iz then D.spatial p * scale else 0 := by
        refine Finset.sum_congr rfl fun iz _ => ?_
        simp only [Function.comp_apply, f, exactWeight, mk, hp, ite_eq_left]
        rfl
      _ = _ := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · exact Finset.sum_eq_zero fun iz _ => by
      simp [f, exactWeight, mk, hp]

/-- Aggregate a uniform lower bound from BK's strict interval over any
primitive subset of the spatial box carrying a uniform positive weight. -/
private theorem WordShell.innerMass_lower_of_pair_count (P : WordShell ι κ) (s : Seed)
    (σ : Equiv.Perm (Fin 4)) (T scale : ℝ) (hs : 0 ≤ scale) (D : BoxEnsemble)
    (S : Finset (ℕ × ℕ)) (n : ℕ) (radius b H : ℝ) (hH : 0 ≤ H)
    (hS : S ⊆ D.primitive) (hspatial : ∀ p ∈ S, b ≤ D.spatial p)
    (hwidth : D.width * radius ≤ 1/2)
    (hpair : ∀ p ∈ S, H ≤ (P.innerCount s σ T radius p n : ℝ)) :
    (S.card : ℝ) * b * scale * H ≤ innerMass s (P.box s σ T scale hs D).window n := by
  let I := P.indices s (σ 0) T
  let hits (p : ℕ × ℕ) := I.filter fun iz =>
    |D.width * ((P.wordValue s σ p iz - (n : ℤ) : ℤ) : ℝ)| ≤ 1/2
  rw [P.innerMass_eq s σ T scale hs D n]
  change _ ≤ ∑ p ∈ D.primitive, D.spatial p * scale * ((hits p).card : ℝ)
  calc
    _ = ∑ p ∈ S, b * scale * H := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ p ∈ S, D.spatial p * scale * ((hits p).card : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hc : P.innerCount s σ T radius p n ≤ (hits p).card := by
        refine Finset.card_le_card fun iz hiz => ?_
        obtain ⟨hi, hcut⟩ := Finset.mem_filter.mp hiz
        refine Finset.mem_filter.mpr ⟨hi, ?_⟩
        rw [abs_mul, abs_of_nonneg D.width_pos.le]
        exact (mul_le_mul_of_nonneg_left hcut.le D.width_pos.le).trans hwidth
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hspatial p hp) hs)
        ((hpair p hp).trans (Nat.cast_le.mpr hc)) hH
        (mul_nonneg (D.spatial_nonneg p) hs)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS fun p _ _ =>
      mul_nonneg (mul_nonneg (D.spatial_nonneg p) hs) (Nat.cast_nonneg _)

/-- BK Lemma 5.4 at K = 2K₀ and width K₀/L supplies ShellBudget's normalized
real bound on every target where the pair count is available. The normalized
weight is common to the real, coset and minor terms. -/
theorem WordShell.normalized_innerMass (P : WordShell ι κ) (s : Seed)
    (σ : Equiv.Perm (Fin 4)) (T scale : ℝ) (hs : 0 ≤ scale) (D : BoxEnsemble)
    (S : Finset (ℕ × ℕ)) (A : Finset ℕ) (L K b H R : ℝ)
    (hL : 0 < L) (hK : 0 < K) (hH : 0 ≤ H)
    (hS : S ⊆ D.primitive) (hspatial : ∀ p ∈ S, b ≤ D.spatial p)
    (hwidth : D.width = K / (2 * L))
    (hpair : ∀ n ∈ A, ∀ p ∈ S, H ≤ (P.innerCount s σ T (L / K) p n : ℝ))
    (hnorm : 8 * R ≤ D.width * ((S.card : ℝ) * b * scale * H)) :
    ∀ n ∈ A, 8 * R ≤ (P.box s σ T scale hs D).width *
      innerMass s (P.box s σ T scale hs D).window n := by
  have hhalf : D.width * (L / K) ≤ 1/2 := by
    rw [hwidth]
    have he : K / (2 * L) * (L / K) = (1/2 : ℝ) := by
      field_simp [hL.ne', hK.ne']
    rw [he]
  intro n hn
  exact hnorm.trans (mul_le_mul_of_nonneg_left
    (P.innerMass_lower_of_pair_count s σ T scale hs D S n (L / K) b H hH
      hS hspatial hhalf (hpair n hn)) D.width_pos.le)

end Kontorovich.ApollonianLocalGlobal
