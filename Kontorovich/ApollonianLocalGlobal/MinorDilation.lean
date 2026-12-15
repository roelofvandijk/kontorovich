module
public import Kontorovich.ApollonianLocalGlobal.MinorSquare
public import Kontorovich.ApollonianLocalGlobal.FrameDual

/-! BK §§7–9. The substitution (x,y) ↦ (2x,y) need not preserve
primitivity. Pull back the finite Fourier expansion instead. Each frequency
has at most two preimages, even at the dyadic conductor. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Classical
variable {q c : ℕ} [NeZero q] [NeZero c]

def minorPreimages (u : ℕ) (v : ZMod q × ZMod q) :=
  univ.filter fun w : ZMod q × ZMod q =>
    ((minorFirstScale u : ZMod q)*w.1,w.2) = v

def minorOriginal (A B C : ℤ) (w : ZMod q × ZMod q) : PhaseData q :=
  ⟨A,B,C,w.1,w.2⟩

theorem minorPreimages_card (u : ℕ) (v : ZMod q × ZMod q) :
    (minorPreimages u v).card ≤ 2 := by
  rcases (minorPreimages u v).eq_empty_or_nonempty with h|⟨a,ha⟩
  · simp [h]
  refine (card_le_card (t := {a, (a.1 + ((q/2:ℕ) : ZMod q), a.2)}) ?_).trans card_le_two
  intro b hb
  have he := (mem_filter.mp hb).2.trans (mem_filter.mp ha).2.symm
  simp only [Prod.mk.injEq] at he
  have hz : 2 * (b.1 - a.1) = 0 := by
    rcases he with ⟨he,_⟩
    unfold minorFirstScale at he
    split at he
    · simp at he
      simp [he]
    · simpa [mul_sub] using sub_eq_zero.mpr he
  have hn : -(b.1-a.1) = b.1-a.1 := by rw [neg_eq_iff_add_eq_zero, ← two_mul]; exact hz
  rcases (ZMod.neg_eq_self_iff _).mp hn with h|h
  · exact mem_insert.mpr (.inl (Prod.ext (sub_eq_zero.mp h) he.2))
  · have hh : (b.1-a.1).val = q/2 := by omega
    refine mem_insert.mpr (.inr (mem_singleton.mpr (Prod.ext ?_ he.2)))
    simp only [← hh,ZMod.natCast_zmod_val]
    abel

private theorem minor_sum_preimages (u : ℕ) (A B C : ℤ) (v : ZMod q × ZMod q)
    (r : (ZMod q)ˣ) :
    (PhaseData.ofMinor u A B C v).sum r =
      ∑ w ∈ minorPreimages u v, (minorOriginal A B C w).sum r := by
  let f : PhaseData q := ⟨A,B,C,0,0⟩
  let χ := ZMod.stdAddChar (N := q)
  let d : ZMod q := minorFirstScale u
  have hx (z : ZMod q × ZMod q) :
      χ (quadPhase (↑(A * minorFirstScale u ^ 2)) (↑(B * minorFirstScale u)) C r v.1 v.2 z) =
      ∑ w : ZMod q × ZMod q, (minorOriginal A B C w).sum r *
        χ ((v.1-d*w.1)*z.1 + (v.2-w.2)*z.2) := by
    rw [show quadPhase (↑(A * minorFirstScale u ^ 2)) (↑(B * minorFirstScale u)) C r v.1 v.2 z =
      (r:ZMod q)*f.Q (d*z.1,z.2) + (v.1*z.1+v.2*z.2) by
        simp only [quadPhase,f,PhaseData.Q,d]; push_cast; ring,
      χ.map_add_eq_mul]
    unfold χ
    rw [f.completion, Finset.sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  change (∑ z, χ (quadPhase (↑(A * minorFirstScale u ^ 2))
    (↑(B * minorFirstScale u)) C r v.1 v.2 z)) / (q:ℂ)^2 = _
  simp_rw [hx]
  rw [sum_comm, Finset.sum_div, minorPreimages, sum_filter]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sum]
  have ho := completion_orthogonality (v.1-d*w.1,v.2-w.2)
  dsimp only at ho
  unfold χ
  rw [ho]
  have hq : (q:ℂ) ≠ 0 := NeZero.natCast_ne q ℂ
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, sub_eq_zero, d]
  split_ifs <;> simp [hq] <;> grind

theorem minor_paired_preimages (h : q ∣ c) (u : ℕ) (A B C A' B' C' : ℤ)
    (v v' : ZMod q × ZMod q) (U : (ZMod q)ˣ) (a : ℤ) :
    pairedAt h (PhaseData.ofMinor u A B C v) (PhaseData.ofMinor u A' B' C' v') U a =
      ∑ w ∈ minorPreimages u v, ∑ w' ∈ minorPreimages u v',
        pairedAt h (minorOriginal A B C w) (minorOriginal A' B' C' w') U a := by
  unfold pairedAt
  simp_rw [minor_sum_preimages, star_sum, sum_mul, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end Kontorovich.ApollonianLocalGlobal
