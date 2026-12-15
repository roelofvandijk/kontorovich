module
public import Kontorovich.ApollonianLocalGlobal.SpinTest

/-! BK (3.3). Enumerate the spin annulus once modulo the central signs. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Classical

def spinBand (Y : ℝ) : Set BisectorSL2 :=
  {g | g ∈ bkAppendixH3Subgroup 1 ∧ Y ≤ bisectorFrobeniusSq g ∧ bisectorFrobeniusSq g < 2*Y}

def signPair (g : BisectorSL2) : Set BisectorSL2 := {g,-g}

structure SpinList (Y : ℝ) where
  indices : Finset ℕ
  lift : ℕ → bkAppendixGroup
  inside : ∀ i ∈ indices, bkAppendixSpinEmbedding (lift i).val ∈ spinBand Y
  covers : ∀ g ∈ spinBand Y, ∃ i ∈ indices,
    g = bkAppendixSpinEmbedding (lift i).val ∨ g = -bkAppendixSpinEmbedding (lift i).val
  unique : ∀ i ∈ indices, ∀ j ∈ indices,
    (lift i).val = (lift j).val ∨ (lift i).val = -(lift j).val → i = j

theorem spinBand_finite (Y : ℝ) : (spinBand Y).Finite := by
  exact (spin_height_finite 1 (2*Y)).subset fun _ h => ⟨h.1,h.2.2⟩

private theorem signPair_eq (g h : BKGaussianSL2) (he : g = h ∨ g = -h) :
    signPair (bkAppendixSpinEmbedding g) = signPair (bkAppendixSpinEmbedding h) := by
  rcases he with rfl|rfl
  · rfl
  · have hn : bkAppendixSpinEmbedding (-h) = -bkAppendixSpinEmbedding h := by
      ext i j
      simp [bkAppendixSpinEmbedding]
    rw [hn]
    ext x
    simp [signPair, or_comm]

theorem spinList_exists (Y : ℝ) : Nonempty (SpinList Y) := by
  let S := signPair '' spinBand Y
  let : Fintype S := ((spinBand_finite Y).image signPair).fintype
  let n := Fintype.card S
  let e : Fin n ≃ S := (Fintype.equivFin S).symm
  have pick (i : Fin n) : ∃ a : bkAppendixGroup,
      bkAppendixSpinEmbedding a.val ∈ spinBand Y ∧ signPair (bkAppendixSpinEmbedding a.val) = (e i).val := by
    obtain ⟨g,hg,h⟩ := (e i).property
    have hh := hg.1
    rw [spin_level_one] at hh
    obtain ⟨a,ha,rfl⟩ := hh
    exact ⟨⟨a,ha⟩,hg,h⟩
  choose a ha he using pick
  let G (i : ℕ) := if hi : i < n then a ⟨i,hi⟩ else 1
  have hG (i : ℕ) (hi : i < n) : G i = a ⟨i,hi⟩ := dite_eq_left hi
  refine ⟨⟨Finset.range n,G,?_,?_,?_⟩⟩
  · intro i hi
    rw [hG i (Finset.mem_range.mp hi)]
    exact ha _
  · intro g hg
    let x : S := ⟨signPair g, g,hg,rfl⟩
    obtain ⟨i,hi⟩ := e.surjective x
    refine ⟨i.val,Finset.mem_range.mpr i.isLt,?_⟩
    rw [hG i.val i.isLt]
    change g ∈ signPair (bkAppendixSpinEmbedding (a i).val)
    rw [he,hi]
    exact Or.inl rfl
  · intro i hi j hj h
    rw [hG i (Finset.mem_range.mp hi),hG j (Finset.mem_range.mp hj)] at h
    have heq := signPair_eq _ _ h
    rw [he,he] at heq
    exact congrArg Fin.val (e.injective (Subtype.ext heq))

theorem SpinList.annulus {Y : ℝ} (L : SpinList Y) (i : ℕ) (hi : i ∈ L.indices) :
    spinAnnulus Y (bkAppendixSpinEmbedding (L.lift i).val) = 1 := by
  exact ite_eq_left (L.inside i hi).2

theorem SpinList.cell {Y : ℝ} (L : SpinList Y) (A : BisectorCartan) (C : InnerCell ℕ)
    (hl : Y ≤ C.lo) (hu : C.hi ≤ 2*Y) (g : BisectorSL2) (hg : g ∈ C.region A) :
    ∃ z ∈ L.indices, g = bkAppendixSpinEmbedding (L.lift z).val ∨
      g = -bkAppendixSpinEmbedding (L.lift z).val := by
  exact L.covers g ⟨hg.1.1,hl.trans hg.2,hg.1.2.2.2.2.2.trans_le hu⟩

theorem SpinList.height {Y : ℝ} (L : SpinList Y) (i : ℕ) (hi : i ∈ L.indices)
    (c : ℝ) (hc : 0 ≤ c) :
    c * bisectorFrobeniusSq (bkAppendixSpinEmbedding (L.lift i).val) ≤ c * (2*Y) := by
  exact mul_le_mul_of_nonneg_left (L.inside i hi).2.2.le hc

end Kontorovich.ApollonianLocalGlobal
