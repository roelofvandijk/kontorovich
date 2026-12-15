module

public import Kontorovich.ApollonianLocalGlobal.Conductor
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! BK (5.30). CRT acts on the inner complete sums and the outer
unit sum separately. Their Bézout factors refer to different moduli. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open CircleMethod
open scoped BigOperators

abbrev crtLeftDvd (m n : ℕ) : m ∣ m * n := dvd_mul_right m n
abbrev crtRightDvd (m n : ℕ) : n ∣ m * n := dvd_mul_left n m

abbrev crtReduceLeft (m n : ℕ) : ZMod (m * n) →+* ZMod m :=
  ZMod.castHom (crtLeftDvd m n) (ZMod m)

abbrev crtReduceRight (m n : ℕ) : ZMod (m * n) →+* ZMod n :=
  ZMod.castHom (crtRightDvd m n) (ZMod n)

/-- The unit multiplying the (m)-component of the CRT character. -/
def crtTwist {m n : ℕ} (s t : ℤ) (h : s * (n : ℤ) + t * (m : ℤ) = 1) : (ZMod m)ˣ where
  val := s
  inv := n
  val_inv := by
    have he := congrArg (fun z : ℤ => (z : ZMod m)) h
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, ZMod.natCast_self,
      mul_zero, add_zero] using he
  inv_val := by
    have he := congrArg (fun z : ℤ => (z : ZMod m)) h
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, ZMod.natCast_self,
      mul_zero, add_zero, mul_comm] using he

/-- Scale the linear frequencies in one CRT factor. The quadratic
coefficients remain integral, and the unit multiplier receives the same
character twist. -/
def PhaseData.crtFactor {q d : ℕ} (h : d ∣ q) (s : ℤ) (f : PhaseData q) : PhaseData d :=
  ⟨f.A, f.B, f.C, (s : ZMod d) * ZMod.castHom h (ZMod d) f.n,
    (s : ZMod d) * ZMod.castHom h (ZMod d) f.m⟩

theorem PhaseData.crtFactor_det {q d : ℕ} (h : d ∣ q) (s : ℤ) (f : PhaseData q) :
    (f.crtFactor h s).det = f.det := rfl

theorem PhaseData.crtFactor_dual {q d : ℕ} (h : d ∣ q) (s : ℤ) (f : PhaseData q) :
    (f.crtFactor h s).dual = (s : ZMod d)^2 * ZMod.castHom h (ZMod d) f.dual := by
  simp only [PhaseData.crtFactor, PhaseData.dual, map_add, map_sub, map_mul, map_pow,
    map_intCast, map_ofNat]
  ring

private theorem unitsMap_val {q d : ℕ} (h : d ∣ q) (r : (ZMod q)ˣ) :
    (ZMod.unitsMap h r : ZMod d) = ZMod.castHom h (ZMod d) (r : ZMod q) := rfl

/-- The additive character under the ordinary reduction maps, with
explicit Bézout multipliers retained. -/
private theorem stdAddChar_crt {m n : ℕ} [NeZero m] [NeZero n]
    (s t : ℤ) (h : s * (n : ℤ) + t * (m : ℤ) = 1) (x : ZMod (m * n)) :
    ZMod.stdAddChar x =
      ZMod.stdAddChar ((s : ZMod m) * crtReduceLeft m n x) *
      ZMod.stdAddChar ((t : ZMod n) * crtReduceRight m n x) := by
  let k : ℤ := x.val
  have hx : (k : ZMod (m * n)) = x := by simp [k]
  rw [← hx, map_intCast (crtReduceLeft m n), map_intCast (crtReduceRight m n),
    ← Int.cast_mul, ← Int.cast_mul,
    ← stdExp_div_eq_stdAddChar, ← stdExp_div_eq_stdAddChar, ← stdExp_div_eq_stdAddChar,
    ← stdExp_add]
  have h' : (s : ℝ) * (n : ℝ) + (t : ℝ) * (m : ℝ) = 1 := by exact_mod_cast h
  have hm : (m : ℝ) ≠ 0 := NeZero.natCast_ne m ℝ
  have hn : (n : ℝ) ≠ 0 := NeZero.natCast_ne n ℝ
  have hdiv : (s : ℝ) / m + (t : ℝ) / n = 1 / ((m : ℝ) * n) := by
    calc
      _ = ((s : ℝ) * n + (t : ℝ) * m) / ((m : ℝ) * n) := by
        field_simp [hm, hn]
      _ = _ := by rw [h']
  congr 1
  push_cast
  calc
    _ = (k : ℝ) * (1 / ((m : ℝ) * n)) := by ring
    _ = (k : ℝ) * ((s : ℝ) / m + (t : ℝ) / n) := by rw [hdiv]
    _ = _ := by ring

private theorem crt_fst {m n : ℕ} (h : m.Coprime n) (x : ZMod (m * n)) :
    (ZMod.chineseRemainder h x).1 = crtReduceLeft m n x := by
  change ((ZMod.cast x : ZMod m × ZMod n)).1 = ZMod.cast x
  exact Prod.fst_zmod_cast x

private theorem crt_snd {m n : ℕ} (h : m.Coprime n) (x : ZMod (m * n)) :
    (ZMod.chineseRemainder h x).2 = crtReduceRight m n x := by
  change ((ZMod.cast x : ZMod m × ZMod n)).2 = ZMod.cast x
  exact Prod.snd_zmod_cast x

private def crtPairs {m n : ℕ} (h : m.Coprime n) :
    ZMod (m * n) × ZMod (m * n) ≃
      (ZMod m × ZMod m) × (ZMod n × ZMod n) :=
  let e := (ZMod.chineseRemainder h).toEquiv
  (Equiv.prodCongr e e).trans (Equiv.prodProdProdComm _ _ _ _)

private def crtUnits {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m * n))ˣ ≃ (ZMod m)ˣ × (ZMod n)ˣ :=
  ((Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits).toEquiv

private theorem crtUnits_fst {m n : ℕ} (h : m.Coprime n) (u : (ZMod (m * n))ˣ) :
    (crtUnits h u).1 = ZMod.unitsMap (crtLeftDvd m n) u := by
  apply Units.ext
  exact crt_fst h (u : ZMod (m * n))

private theorem crtUnits_snd {m n : ℕ} (h : m.Coprime n) (u : (ZMod (m * n))ˣ) :
    (crtUnits h u).2 = ZMod.unitsMap (crtRightDvd m n) u := by
  apply Units.ext
  exact crt_snd h (u : ZMod (m * n))

private theorem quadPhase_crtFactor {q d : ℕ} (h : d ∣ q) (s : ℤ)
    (f : PhaseData q) (r : (ZMod q)ˣ) (z : ZMod q × ZMod q) :
    (s : ZMod d) * ZMod.castHom h (ZMod d) (quadPhase f.A f.B f.C r f.n f.m z) =
      let g := f.crtFactor h s
      let red := ZMod.castHom h (ZMod d)
      quadPhase g.A g.B g.C ((s : ZMod d) * (ZMod.unitsMap h r : ZMod d))
        g.n g.m (red z.1, red z.2) := by
  simp only [quadPhase, PhaseData.crtFactor, map_add, map_mul, map_pow, map_intCast, map_ofNat,
    unitsMap_val]
  ring

/-- Complete sums at a coprime product with the additive twist on
both the numerator and the two linear frequencies. -/
private theorem PhaseData.sum_crt {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (s t : ℤ) (hb : s * (n : ℤ) + t * (m : ℤ) = 1) (f : PhaseData (m * n))
    (r : (ZMod (m * n))ˣ) :
    f.sum r =
      (f.crtFactor (crtLeftDvd m n) s).sum
          (crtTwist s t hb * ZMod.unitsMap (crtLeftDvd m n) r) *
        (f.crtFactor (crtRightDvd m n) t).sum
          (crtTwist (m := n) (n := m) t s (by simpa [add_comm] using hb) *
            ZMod.unitsMap (crtRightDvd m n) r) := by
  let g := f.crtFactor (crtLeftDvd m n) s
  let k := f.crtFactor (crtRightDvd m n) t
  let a := crtTwist s t hb * ZMod.unitsMap (crtLeftDvd m n) r
  let b := crtTwist (m := n) (n := m) t s (by simpa [add_comm] using hb) *
    ZMod.unitsMap (crtRightDvd m n) r
  let G (z : ZMod m × ZMod m) := ZMod.stdAddChar (quadPhase g.A g.B g.C a g.n g.m z)
  let K (z : ZMod n × ZMod n) := ZMod.stdAddChar (quadPhase k.A k.B k.C b k.n k.m z)
  have factor : (∑ z, ZMod.stdAddChar (quadPhase f.A f.B f.C r f.n f.m z)) =
      (∑ z, G z) * (∑ z, K z) := by
    calc
      _ = ∑ z : (ZMod m × ZMod m) × (ZMod n × ZMod n), G z.1 * K z.2 := by
        apply Fintype.sum_equiv (crtPairs h)
        intro z
        rw [stdAddChar_crt s t hb, quadPhase_crtFactor, quadPhase_crtFactor]
        change _ = G ((ZMod.chineseRemainder h z.1).1, (ZMod.chineseRemainder h z.2).1) *
          K ((ZMod.chineseRemainder h z.1).2, (ZMod.chineseRemainder h z.2).2)
        rw [crt_fst h z.1, crt_fst h z.2, crt_snd h z.1, crt_snd h z.2]
        rfl
      _ = _ := by simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  change (∑ z, ZMod.stdAddChar (quadPhase f.A f.B f.C r f.n f.m z)) / ((m * n : ℕ) : ℂ)^2 =
    ((∑ z, G z) / (m : ℂ)^2) * ((∑ z, K z) / (n : ℂ)^2)
  rw [factor, div_mul_div_comm, Nat.cast_mul, mul_pow]

private theorem unitsMap_square {q₁ q₂ c₁ c₂ : ℕ} (h₁ : q₁ ∣ c₁) (h₂ : q₂ ∣ c₂)
    (r : (ZMod (c₁ * c₂))ˣ) :
    ZMod.unitsMap (crtLeftDvd q₁ q₂) (ZMod.unitsMap (mul_dvd_mul h₁ h₂) r) =
        ZMod.unitsMap h₁ (ZMod.unitsMap (crtLeftDvd c₁ c₂) r) ∧
      ZMod.unitsMap (crtRightDvd q₁ q₂) (ZMod.unitsMap (mul_dvd_mul h₁ h₂) r) =
        ZMod.unitsMap h₂ (ZMod.unitsMap (crtRightDvd c₁ c₂) r) := by
  constructor
  · exact (DFunLike.congr_fun (ZMod.unitsMap_comp _ _) r).trans
      (DFunLike.congr_fun (ZMod.unitsMap_comp _ _) r).symm
  · exact (DFunLike.congr_fun (ZMod.unitsMap_comp _ _) r).trans
      (DFunLike.congr_fun (ZMod.unitsMap_comp _ _) r).symm

/-- Coprime factorization of (5.30). The inner twists (s_1,s_2)
scale the complete-sum numerator and linear frequencies. The outer
twists (t_1,t_2) scale only the outer shift. -/
theorem pairedAt_crt {q₁ q₂ c₁ c₂ : ℕ} [NeZero q₁] [NeZero q₂] [NeZero c₁] [NeZero c₂]
    (hc : c₁.Coprime c₂) (h₁ : q₁ ∣ c₁) (h₂ : q₂ ∣ c₂)
    (s₁ s₂ t₁ t₂ : ℤ)
    (hs : s₁ * (q₂ : ℤ) + s₂ * (q₁ : ℤ) = 1)
    (ht : t₁ * (c₂ : ℤ) + t₂ * (c₁ : ℤ) = 1)
    (f g : PhaseData (q₁ * q₂)) (u : (ZMod (q₁ * q₂))ˣ) (a : ℤ) :
    pairedAt (mul_dvd_mul h₁ h₂) f g u a =
      pairedAt h₁ (f.crtFactor (crtLeftDvd q₁ q₂) s₁) (g.crtFactor (crtLeftDvd q₁ q₂) s₁)
          (crtTwist s₁ s₂ hs * ZMod.unitsMap (crtLeftDvd q₁ q₂) u) (t₁ * a) *
        pairedAt h₂ (f.crtFactor (crtRightDvd q₁ q₂) s₂) (g.crtFactor (crtRightDvd q₁ q₂) s₂)
          (crtTwist (m := q₂) (n := q₁) s₂ s₁ (by simpa [add_comm] using hs) *
            ZMod.unitsMap (crtRightDvd q₁ q₂) u) (t₂ * a) := by
  let w₁ := crtTwist s₁ s₂ hs * ZMod.unitsMap (crtLeftDvd q₁ q₂) u
  let w₂ := crtTwist (m := q₂) (n := q₁) s₂ s₁ (by simpa [add_comm] using hs) *
    ZMod.unitsMap (crtRightDvd q₁ q₂) u
  let F₁ (r : (ZMod c₁)ˣ) :=
    (f.crtFactor (crtLeftDvd q₁ q₂) s₁).sum (ZMod.unitsMap h₁ r * w₁) *
      star ((g.crtFactor (crtLeftDvd q₁ q₂) s₁).sum (ZMod.unitsMap h₁ r * w₁)) *
      ZMod.stdAddChar (((t₁ * a : ℤ) : ZMod c₁) * (r : ZMod c₁))
  let F₂ (r : (ZMod c₂)ˣ) :=
    (f.crtFactor (crtRightDvd q₁ q₂) s₂).sum (ZMod.unitsMap h₂ r * w₂) *
      star ((g.crtFactor (crtRightDvd q₁ q₂) s₂).sum (ZMod.unitsMap h₂ r * w₂)) *
      ZMod.stdAddChar (((t₂ * a : ℤ) : ZMod c₂) * (r : ZMod c₂))
  let F (r : (ZMod (c₁ * c₂))ˣ) :=
    f.sum (ZMod.unitsMap (mul_dvd_mul h₁ h₂) r * u) *
      star (g.sum (ZMod.unitsMap (mul_dvd_mul h₁ h₂) r * u)) *
      ZMod.stdAddChar ((a : ZMod (c₁ * c₂)) * (r : ZMod (c₁ * c₂)))
  have localFactor (r : (ZMod (c₁ * c₂))ˣ) :
      F r = F₁ (crtUnits hc r).1 * F₂ (crtUnits hc r).2 := by
    have hq : q₁.Coprime q₂ := hc.of_dvd h₁ h₂
    have hmap := unitsMap_square h₁ h₂ r
    let v := ZMod.unitsMap (mul_dvd_mul h₁ h₂) r * u
    have hv₁ : crtTwist s₁ s₂ hs * ZMod.unitsMap (crtLeftDvd q₁ q₂) v =
        ZMod.unitsMap h₁ (ZMod.unitsMap (crtLeftDvd c₁ c₂) r) * w₁ := by
      dsimp only [v, w₁]
      rw [map_mul, hmap.1]
      ac_rfl
    have hv₂ : crtTwist (m := q₂) (n := q₁) s₂ s₁ (by simpa [add_comm] using hs) *
          ZMod.unitsMap (crtRightDvd q₁ q₂) v =
        ZMod.unitsMap h₂ (ZMod.unitsMap (crtRightDvd c₁ c₂) r) * w₂ := by
      dsimp only [v, w₂]
      rw [map_mul, hmap.2]
      ac_rfl
    have harg₁ :
        (t₁ : ZMod c₁) * crtReduceLeft c₁ c₂ ((a : ZMod (c₁ * c₂)) * r) =
          ((t₁ * a : ℤ) : ZMod c₁) * (ZMod.unitsMap (crtLeftDvd c₁ c₂) r : ZMod c₁) := by
      rw [map_mul, map_intCast, Int.cast_mul, mul_assoc, unitsMap_val]
    have harg₂ :
        (t₂ : ZMod c₂) * crtReduceRight c₁ c₂ ((a : ZMod (c₁ * c₂)) * r) =
          ((t₂ * a : ℤ) : ZMod c₂) * (ZMod.unitsMap (crtRightDvd c₁ c₂) r : ZMod c₂) := by
      rw [map_mul, map_intCast, Int.cast_mul, mul_assoc, unitsMap_val]
    have hf := f.sum_crt hq s₁ s₂ hs v
    have hg := g.sum_crt hq s₁ s₂ hs v
    rw [hv₁, hv₂] at hf hg
    change f.sum v * star (g.sum v) *
      ZMod.stdAddChar ((a : ZMod (c₁ * c₂)) * (r : ZMod (c₁ * c₂))) = _
    rw [crtUnits_fst, crtUnits_snd, hf, hg, star_mul, stdAddChar_crt t₁ t₂ ht, harg₁, harg₂]
    unfold F₁ F₂
    ac_rfl
  change (∑ r, F r) = (∑ r, F₁ r) * (∑ r, F₂ r)
  calc
    _ = ∑ r : (ZMod c₁)ˣ × (ZMod c₂)ˣ, F₁ r.1 * F₂ r.2 :=
      Fintype.sum_equiv (crtUnits hc) F (fun r => F₁ r.1 * F₂ r.2) localFactor
    _ = _ := by simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

end Kontorovich.ApollonianLocalGlobal
