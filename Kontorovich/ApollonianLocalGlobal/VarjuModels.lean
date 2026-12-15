module

public import Kontorovich.ApollonianLocalGlobal.AppendixGap
public import Kontorovich.ApollonianLocalGlobal.VarjuReal
import Mathlib.Tactic.FinCases

/-! The two signed arithmetic models used in Varjú's Appendix A. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Classical Matrix
open Matrix

def varjuRealBase (j : Fin 2) : VarjuRealSL :=
  if j = 0 then varjuUpper 4 else varjuLower 1

theorem varjuRealBase_mem (j : Fin 2) : varjuRealBase j ∈ varjuRealGenerated := by
  apply Subgroup.subset_closure
  fin_cases j <;> simp [varjuRealBase, varjuRealGenerators]

def varjuRealBaseIn (j : Fin 2) : varjuRealGenerated :=
  ⟨varjuRealBase j, varjuRealBase_mem j⟩

theorem varjuRealSignedBase_mem (j : Fin 2) : -varjuRealBase j ∈ varjuRealGenerated := by
  apply Subgroup.subset_closure
  fin_cases j <;> simp [varjuRealBase, varjuRealGenerators]

def varjuRealSignedBaseIn (j : Fin 2) : varjuRealGenerated :=
  ⟨-varjuRealBase j, varjuRealSignedBase_mem j⟩

def varjuRealSymmetricGenerators : Finset varjuRealGenerated :=
  Finset.univ.image fun b : Fin 2 × Bool × Bool =>
    let g := if b.2.2 then varjuRealSignedBaseIn b.1 else varjuRealBaseIn b.1
    if b.2.1 then g⁻¹ else g

private theorem varjuRealSymmetricGenerators_nonempty : varjuRealSymmetricGenerators.Nonempty := by
  exact Finset.univ_nonempty.image _

private theorem varjuRealSymmetricGenerators_inv (s : varjuRealGenerated)
    (hs : s ∈ varjuRealSymmetricGenerators) : s⁻¹ ∈ varjuRealSymmetricGenerators := by
  obtain ⟨⟨j,b,c⟩, -, rfl⟩ := Finset.mem_image.mp hs
  refine Finset.mem_image.mpr ⟨(j,!b,c), Finset.mem_univ _, ?_⟩
  cases b <;> simp

private theorem varjuRealSymmetricGenerators_closure :
    Subgroup.closure (varjuRealSymmetricGenerators : Set varjuRealGenerated) = ⊤ := by
  let C := Subgroup.closure (varjuRealSymmetricGenerators : Set varjuRealGenerated)
  have hc : varjuRealGenerated ≤ C.map varjuRealGenerated.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    have hp (j : Fin 2) : varjuRealBaseIn j ∈ C :=
      Subgroup.subset_closure (Finset.mem_image.mpr
        ⟨(j,false,false), Finset.mem_univ _, rfl⟩)
    have hn (j : Fin 2) : varjuRealSignedBaseIn j ∈ C :=
      Subgroup.subset_closure (Finset.mem_image.mpr
        ⟨(j,false,true), Finset.mem_univ _, rfl⟩)
    simp only [varjuRealGenerators, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨varjuRealBaseIn 0, hp 0, rfl⟩
    · exact ⟨varjuRealSignedBaseIn 0, hn 0, rfl⟩
    · exact ⟨varjuRealBaseIn 1, hp 1, rfl⟩
    · exact ⟨varjuRealSignedBaseIn 1, hn 1, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy, he⟩ := hc x.property
  obtain rfl : y = x := Subtype.ext he
  exact hy

def varjuGeneratorIndex (i j : Fin 2) : Fin 3 :=
  if j = 0 then 0 else if i = 0 then 1 else 2

def varjuConjugator (i : Fin 2) : BKGaussianSL2 :=
  if i = 0 then 1
  else SpecialLinearGroup.transvection (i := 0) (j := 1) (by decide)
    (⟨0, 2⟩ : GaussianInt)

def varjuGaussianLift (i : Fin 2) : VarjuRealSL →* BKGaussianSL2 :=
  (MulAut.conj (varjuConjugator i)).toMonoidHom.comp
    (SpecialLinearGroup.map (Int.castRingHom GaussianInt))

private theorem varjuGaussianLift_base (i j : Fin 2) :
    varjuGaussianLift i (varjuRealBase j) = bkAppendixGenerator (varjuGeneratorIndex i j) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem varjuGaussianLift_neg (i : Fin 2) (g : VarjuRealSL) :
    varjuGaussianLift i (-g) = -varjuGaussianLift i g := by
  change _ * SpecialLinearGroup.map _ (-g) * _ = _
  have h : SpecialLinearGroup.map (Int.castRingHom GaussianInt) (-g) =
      -SpecialLinearGroup.map (Int.castRingHom GaussianInt) g := by
    apply Subtype.ext
    apply Matrix.ext
    intro a b
    change Int.cast (-(g a b)) = -(Int.cast (g a b) : GaussianInt)
    exact Int.cast_neg _
  rw [h, mul_neg, neg_mul]
  rfl

def varjuSignedSubgroup (i : Fin 2) : Subgroup BKGaussianSL2 :=
  varjuRealGenerated.map (varjuGaussianLift i)

theorem varjuSignedSubgroup_eq_closure (i : Fin 2) :
    varjuSignedSubgroup i = Subgroup.closure
      ({bkAppendixGenerator 0, -bkAppendixGenerator 0,
        bkAppendixGenerator (varjuGeneratorIndex i 1),
        -bkAppendixGenerator (varjuGeneratorIndex i 1)} : Set BKGaussianSL2) := by
  have ha := varjuGaussianLift_base i 0
  have hb := varjuGaussianLift_base i 1
  change varjuGaussianLift i (varjuUpper 4) = bkAppendixGenerator 0 at ha
  change varjuGaussianLift i (varjuLower 1) =
    bkAppendixGenerator (varjuGeneratorIndex i 1) at hb
  unfold varjuSignedSubgroup varjuRealGenerated varjuRealGenerators
  rw [MonoidHom.map_closure]
  simp only [Set.image_insert_eq, Set.image_singleton, varjuGaussianLift_neg, ha, hb]

theorem varjuSignedSubgroup_le (i : Fin 2) : varjuSignedSubgroup i ≤ bkAppendixGroup := by
  have hp (j : Fin 3) : bkAppendixGenerator j ∈ bkAppendixGroup :=
    Subgroup.subset_closure (Finset.mem_image.mpr ⟨(j,false,false), Finset.mem_univ _, rfl⟩)
  have hn (j : Fin 3) : -bkAppendixGenerator j ∈ bkAppendixGroup :=
    Subgroup.subset_closure (Finset.mem_image.mpr ⟨(j,false,true), Finset.mem_univ _, rfl⟩)
  rw [varjuSignedSubgroup_eq_closure]
  apply (Subgroup.closure_le _).mpr
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact hp _
  · exact hn _
  · exact hp _
  · exact hn _

def varjuSignedAt (q : ℕ) (i : Fin 2) : Subgroup (BKAppendixQuotient q) :=
  ((varjuSignedSubgroup i).subgroupOf bkAppendixGroup).map
    ((bkAppendixReduction q).subgroupMap bkAppendixGroup)

theorem varjuResidue_charP (q : ℕ) : CharP (BKGaussianResidue q) q := by
  constructor
  intro n
  rw [← map_natCast (Ideal.Quotient.mk (bkGaussianLevelIdeal q)) n,
    Ideal.Quotient.eq_zero_iff_mem, bkGaussianLevelIdeal, Ideal.mem_span_singleton]
  rw [← Int.cast_natCast q, ← Int.cast_natCast n, Zsqrtd.intCast_dvd_intCast]
  exact Int.natCast_dvd_natCast

def varjuRealResidue (q : ℕ) : ZMod q →+* BKGaussianResidue q :=
  letI := varjuResidue_charP q
  ZMod.castHom (dvd_refl q) (BKGaussianResidue q)

def varjuGaussianResidueLift (q : ℕ) (i : Fin 2) :
    SpecialLinearGroup (Fin 2) (ZMod q) →*
      SpecialLinearGroup (Fin 2) (BKGaussianResidue q) :=
  (MulAut.conj (bkAppendixReduction q (varjuConjugator i))).toMonoidHom.comp
    (SpecialLinearGroup.map (varjuRealResidue q))

private theorem varjuGaussianResidueLift_comm (q : ℕ) (i : Fin 2) (g : VarjuRealSL) :
    varjuGaussianResidueLift q i (sl2CongruenceReduction q g) =
      bkAppendixReduction q (varjuGaussianLift i g) := by
  have h : SpecialLinearGroup.map (varjuRealResidue q) (sl2CongruenceReduction q g) =
      bkAppendixReduction q (SpecialLinearGroup.map (Int.castRingHom GaussianInt) g) := by
    apply Subtype.ext
    ext a b
    change varjuRealResidue q ((g a b : ℤ) : ZMod q) =
      Ideal.Quotient.mk (bkGaussianLevelIdeal q) ((g a b : ℤ) : GaussianInt)
    simp only [map_intCast]
  simp only [varjuGaussianResidueLift, varjuGaussianLift, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv, h]

theorem varjuGaussianResidueLift_mem (q : ℕ) (i : Fin 2)
    (x : varjuRealGenerated.map (sl2CongruenceReduction q)) :
    varjuGaussianResidueLift q i (x : SpecialLinearGroup (Fin 2) (ZMod q)) ∈
      (varjuSignedAt q i).map (BKAppendixQuotient q).subtype := by
  obtain ⟨g, hg, he⟩ := x.property
  rw [← he, varjuGaussianResidueLift_comm]
  have hg' : varjuGaussianLift i g ∈ varjuSignedSubgroup i := ⟨g,hg,rfl⟩
  let y : bkAppendixGroup := ⟨varjuGaussianLift i g, varjuSignedSubgroup_le i hg'⟩
  refine ⟨(bkAppendixReduction q).subgroupMap bkAppendixGroup y, ?_, rfl⟩
  exact ⟨y,hg',rfl⟩

def varjuQuotientModel (q : ℕ) (i : Fin 2) :
    varjuRealGenerated.map (sl2CongruenceReduction q) →* varjuSignedAt q i :=
  ((varjuSignedAt q i).equivMapOfInjective (BKAppendixQuotient q).subtype
    Subtype.val_injective).symm.toMonoidHom.comp
    (((varjuGaussianResidueLift q i).comp
      (varjuRealGenerated.map (sl2CongruenceReduction q)).subtype).codRestrict
        ((varjuSignedAt q i).map (BKAppendixQuotient q).subtype)
        (varjuGaussianResidueLift_mem q i))

private theorem varjuQuotientModel_apply (q : ℕ) (i : Fin 2) (g : varjuRealGenerated) :
    ((varjuQuotientModel q i ((sl2CongruenceReduction q).subgroupMap varjuRealGenerated g) :
      varjuSignedAt q i) : BKAppendixQuotient q).val =
      bkAppendixReduction q (varjuGaussianLift i g.val) := by
  let e := (varjuSignedAt q i).equivMapOfInjective (BKAppendixQuotient q).subtype
    Subtype.val_injective
  let x := (sl2CongruenceReduction q).subgroupMap varjuRealGenerated g
  let z : (varjuSignedAt q i).map (BKAppendixQuotient q).subtype :=
    ⟨varjuGaussianResidueLift q i x.val, varjuGaussianResidueLift_mem q i x⟩
  change (e.symm z).val.val = _
  calc
    (e.symm z).val.val = (e (e.symm z)).val := rfl
    _ = z.val := congrArg Subtype.val (e.apply_symm_apply z)
    _ = _ := varjuGaussianResidueLift_comm q i g.val

private theorem varjuQuotientModel_surjective (q : ℕ) (i : Fin 2) :
    Function.Surjective (varjuQuotientModel q i) := by
  intro y
  obtain ⟨a, ha, he⟩ := y.property
  obtain ⟨g, hg, he'⟩ : a.val ∈ varjuSignedSubgroup i := ha
  refine ⟨(sl2CongruenceReduction q).subgroupMap varjuRealGenerated ⟨g,hg⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rw [varjuQuotientModel_apply]
  rw [he']
  exact congrArg Subtype.val he

private theorem varjuQuotientModel_injective (q : ℕ) (i : Fin 2) :
    Function.Injective (varjuQuotientModel q i) := by
  intro x y he
  have he' : varjuGaussianResidueLift q i x.val = varjuGaussianResidueLift q i y.val := by
    obtain ⟨gx, rfl⟩ := (sl2CongruenceReduction q).subgroupMap_surjective varjuRealGenerated x
    obtain ⟨gy, rfl⟩ := (sl2CongruenceReduction q).subgroupMap_surjective varjuRealGenerated y
    have hh := congrArg (fun z : varjuSignedAt q i => z.val.val) he
    rw [varjuQuotientModel_apply, varjuQuotientModel_apply] at hh
    change varjuGaussianResidueLift q i (sl2CongruenceReduction q gx.val) =
      varjuGaussianResidueLift q i (sl2CongruenceReduction q gy.val)
    simpa only [varjuGaussianResidueLift_comm] using hh
  have hm := (MulAut.conj (bkAppendixReduction q (varjuConjugator i))).injective he'
  apply Subtype.ext
  apply Subtype.ext
  apply Matrix.ext
  intro a b
  let _ := varjuResidue_charP q
  exact ZMod.castHom_injective (n := q) (R := BKGaussianResidue q)
    (congrArg (fun z : SpecialLinearGroup (Fin 2) (BKGaussianResidue q) => z a b) hm)

private theorem varjuQuotientModel_generators (q : ℕ) (i : Fin 2) :
    (sl2CongruenceGenerators varjuRealGenerated varjuRealSymmetricGenerators q).image
      (varjuQuotientModel q i) ⊆ subgroupGenerators (bkAppendixGeneratorsAt q) (varjuSignedAt q i) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨j,b,c⟩, -, he⟩ := Finset.mem_image.mp hs
  have hmem : varjuGaussianLift i s.val ∈ bkAppendixGenerators := by
    refine Finset.mem_image.mpr ⟨(varjuGeneratorIndex i j,b,c), Finset.mem_univ _, ?_⟩
    rw [← he]
    cases c <;> cases b <;>
      simp [varjuRealBaseIn, varjuRealSignedBaseIn, varjuGaussianLift_base, varjuGaussianLift_neg]
  apply Finset.mem_subtype.mpr
  let t : bkAppendixGroup := ⟨_, Subgroup.subset_closure hmem⟩
  refine Finset.mem_image.mpr ⟨t, Finset.mem_subtype.mpr hmem, Subtype.ext ?_⟩
  exact (varjuQuotientModel_apply q i s).symm

/-- Varjú's finite-quotient gap from bounded products in the two
signed subgroups. The arithmetic inputs are the same fixed integral
finite-index subgroup with two different embeddings. -/
theorem appendix_gap_of_signed_products (k : ℕ) (hk : 0 < k)
    (hprod : ∀ q : ℕ, ∀ [NeZero q], ∀ g : BKAppendixQuotient q,
      ∃ a : Fin (2*k) → BKAppendixQuotient q,
        (∀ j, a j ∈ alternatingSubgroups k (varjuSignedAt q 0) (varjuSignedAt q 1) j) ∧
        (List.ofFn a).prod = g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ) [NeZero q], HasDirichletGap (bkAppendixGeneratorsAt q) ε := by
  refine appendix_gap_of_models (fun _ => varjuRealGenerated)
    (fun _ => varjuRealSymmetricGenerators) (fun _ => varjuRealGenerated_contains_level_four)
    (fun _ => varjuRealSymmetricGenerators_nonempty) (fun _ => varjuRealSymmetricGenerators_inv)
    (fun _ => varjuRealSymmetricGenerators_closure) k hk ?_
  intro q hq
  exact ⟨varjuSignedAt q, fun _ => q, fun _ => hq, varjuQuotientModel q,
    varjuQuotientModel_surjective q, varjuQuotientModel_generators q, hprod q⟩

end Kontorovich.ApollonianLocalGlobal
