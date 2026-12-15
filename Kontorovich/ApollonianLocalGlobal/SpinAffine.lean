module
public import Kontorovich.ApollonianLocalGlobal.SpinBallChart
public import Kontorovich.ApollonianLocalGlobal.SpinGround
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Upper half-space as the simply transitive similarity group.
This auxiliary action identifies the scalar measure in BK (4.5). -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory

def spinAffineMul (a b : bkH3) : bkH3 :=
  ⟨(a.val.1 + (a.val.2 : ℂ)*b.val.1,a.val.2*b.val.2),mul_pos (show 0 < a.val.2 from a.property) (show 0 < b.val.2 from b.property)⟩

def spinAffineInv (a : bkH3) : bkH3 :=
  ⟨(-(a.val.2 : ℂ)⁻¹*a.val.1,a.val.2⁻¹),inv_pos.mpr (show 0 < a.val.2 from a.property)⟩


private theorem spinAffine_group :
    ∃ G : Group bkH3, G.mul = spinAffineMul ∧ G.inv = spinAffineInv := by
  let G : Group bkH3 := {
    mul := spinAffineMul
    inv := spinAffineInv
    one := ⟨(0,1),show (0:ℝ) < 1 from zero_lt_one⟩
    one_mul := by intro a; change spinAffineMul ⟨(0,1),_⟩ a = a; apply Subtype.ext; simp [spinAffineMul]
    mul_one := by intro a; change spinAffineMul a ⟨(0,1),_⟩ = a; apply Subtype.ext; simp [spinAffineMul]
    mul_assoc := by
      intro a b c
      change spinAffineMul (spinAffineMul a b) c = spinAffineMul a (spinAffineMul b c)
      apply Subtype.ext
      simp only [spinAffineMul,Complex.ofReal_mul,Prod.mk.injEq]
      constructor <;> ring
    inv_mul_cancel := by
      intro a
      change spinAffineMul (spinAffineInv a) a = ⟨(0,1),_⟩
      have ha : a.val.2 ≠ 0 := (show 0 < a.val.2 from a.property).ne'
      apply Subtype.ext
      simp [spinAffineMul,spinAffineInv,ha] }
  exact ⟨G,rfl,rfl⟩

open scoped ENNReal in
theorem spinAffine_unique (μ ν : Measure bkH3)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (hm : μ ≠ 0) (hn : ν ≠ 0)
    (hi : ∀ a, Measure.map (spinAffineMul a) μ = μ)
    (hj : ∀ a, Measure.map (spinAffineMul a) ν = ν) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ μ = c • ν := by
  obtain ⟨G,hg,hg'⟩ := spinAffine_group
  let _ : LocallyCompactSpace bkH3 :=
    (show IsOpen bkH3 from isOpen_lt continuous_const continuous_snd).locallyCompactSpace
  let _ : IsTopologicalGroup bkH3 := {
    continuous_mul := by
      change Continuous (fun p : bkH3 × bkH3 => G.mul p.1 p.2)
      simp only [hg,spinAffineMul]
      fun_prop
    continuous_inv := by
      change Continuous G.inv
      rw [hg']
      have h : ∀ a : bkH3, a.val.2 ≠ 0 := fun a => (show 0 < a.val.2 from a.property).ne'
      have h' : ∀ a : bkH3, (a.val.2 : ℂ) ≠ 0 := fun a => by exact_mod_cast h a
      unfold spinAffineInv
      fun_prop (disch := first | exact h _ | exact h' _) }
  let _ : μ.IsMulLeftInvariant := ⟨fun a => by
    change Measure.map (G.mul a) μ = μ
    rw [hg,hi]⟩
  let _ : ν.IsMulLeftInvariant := ⟨fun a => by
    change Measure.map (G.mul a) ν = ν
    rw [hg,hj]⟩
  let ρ : Measure bkH3 := Measure.haar
  have he := Measure.isMulLeftInvariant_eq_smul μ ρ
  have hf := Measure.isMulLeftInvariant_eq_smul ν ρ
  let x := Measure.haarScalarFactor μ ρ
  let y := Measure.haarScalarFactor ν ρ
  have hx : x ≠ 0 := by intro h; exact hm (he.trans (by change x • ρ = 0; rw [h,zero_smul]))
  have hy : y ≠ 0 := by intro h; exact hn (hf.trans (by change y • ρ = 0; rw [h,zero_smul]))
  refine ⟨↑(x/y),by positivity,ENNReal.coe_lt_top,?_⟩
  change μ = (x/y) • ν
  rw [hf,smul_smul]
  change μ = (x/y*y) • ρ
  rw [div_mul_cancel₀ _ hy]
  exact he

end Kontorovich.ApollonianLocalGlobal
