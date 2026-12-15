module
public import Kontorovich.ApollonianLocalGlobal.SpinCyclic
public import Kontorovich.ApollonianLocalGlobal.SpinVector

/-! BK (5.10). On the principal cover normalize the sum of the m sheets
over the intermediate subgroup by 1/√m. Against a base vector each of
the m terms gives the same pairing, also for the translated bump. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped InnerProductSpace
variable {q : ℕ} [NeZero q] {μ : Measure BKSpinGroup} [μ.IsHaarMeasure]

def spinSheets (q : ℕ) (S : Subgroup bkAppendixGroup) : ℕ :=
  Nat.card (S.map (spinProject q))


theorem spin_sheets_degree (S : Subgroup bkAppendixGroup) (hk : (spinProject q).ker ≤ S) :
    spinSheets q S * S.index = Fintype.card (BKAppendixQuotient (4*q)) := by
  have hs : Function.Surjective (spinProject q) :=
    fun u => ⟨spinRep q u,Subtype.ext u.property.choose_spec.2⟩
  rw [spinSheets,← S.index_map_eq hs hk,Subgroup.card_mul_index,Nat.card_eq_fintype_card]

theorem SpinSmoothPair.sheet_ratio
    (S : Subgroup bkAppendixGroup) (hk : (spinProject q).ker ≤ S)
    (P : SpinSmoothPair (4*q) μ) (Q : SpinSmoothPair 1 μ)
    (φ : BKH3Coordinates → ℝ) (hφ : ContinuousOn φ bkH3)
    (hi : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (hp : ∀ z ∈ bkH3, 0 < φ z) (hn : bkH3ScalarProduct (h3BaseDomain 1) φ φ = 1)
    (h : ∀ v : SpinLp 1 μ, let L := (spin_cover_operator (4*q) μ).choose
      ⟪L v,P.x.v⟫_ℂ = Real.sqrt (spinSheets q S) • ⟪v,Q.x.v⟫_ℂ ∧
      ⟪L v,P.y.v⟫_ℂ = Real.sqrt (spinSheets q S) • ⟪v,Q.y.v⟫_ℂ) (g : BKSpinGroup) :
    P.ground φ g = (S.index:ℝ)⁻¹ • Q.ground φ g := by
  let _ := spin_right_invariant μ
  have hm := spinGround_memLp 1 μ φ hφ hi hn (spin_scalar_measure 1 μ)
  obtain ⟨v,_,hv⟩ := spinGround_rep 1 μ φ hi hp hm
  let d : ℝ := Fintype.card (BKAppendixQuotient (4*q))
  let m : ℝ := spinSheets q S
  have hd : 0 < d := by unfold d; positivity
  have he : m * S.index = d := by unfold m d; exact_mod_cast spin_sheets_degree S hk
  let r := Real.sqrt m / d
  have hr : r*d = Real.sqrt m := div_mul_cancel₀ _ hd.ne'
  have he' : r*r*d = (S.index:ℝ)⁻¹ := by
    rw [mul_assoc,hr,show r = Real.sqrt m / d from rfl,div_mul_eq_mul_div,← sq,
      Real.sq_sqrt (show 0 ≤ m by unfold m; positivity)]
    apply (div_eq_iff hd.ne').mpr
    rw [← he,mul_left_comm,inv_mul_cancel₀ (right_ne_zero_of_mul (he.trans_ne hd.ne')),mul_one]
  rw [← he']
  apply P.ground_ratio Q φ v hv r
  · intro k
    rw [hr]
    exact (h _).1
  · intro k
    rw [hr]
    exact (h _).2

end Kontorovich.ApollonianLocalGlobal
