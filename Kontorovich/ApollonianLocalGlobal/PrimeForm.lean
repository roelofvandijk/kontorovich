module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Binary-form reduction over an odd prime field. A nonzero square
determinant gives representation of all values, and the two elementary
shears act transitively on the triples with that determinant. -/

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

def binaryFormValue {R : Type*} [CommRing R] (q : R × R × R) (x y : R) : R :=
  q.1 * x^2 + 2*q.2.1*x*y + q.2.2 * y^2

def binaryFormShearX {R : Type*} [CommRing R] (k : R) (q : R × R × R) : R × R × R :=
  (q.1, q.2.1 + k*q.1, q.2.2 + 2*k*q.2.1 + k^2*q.1)

def binaryFormShearY {R : Type*} [CommRing R] (k : R) (q : R × R × R) : R × R × R :=
  (q.1 + 2*k*q.2.1 + k^2*q.2.2, q.2.1 + k*q.2.2, q.2.2)

private theorem binaryFormValue_shearX {R : Type*} [CommRing R] (q : R × R × R) (k x y : R) :
    binaryFormValue (binaryFormShearX k q) x y = binaryFormValue q (x + k*y) y := by
  simp only [binaryFormValue, binaryFormShearX]
  ring

private theorem binaryFormValue_shearY {R : Type*} [CommRing R] (q : R × R × R) (k x y : R) :
    binaryFormValue (binaryFormShearY k q) x y = binaryFormValue q x (y + k*x) := by
  simp only [binaryFormValue, binaryFormShearY]
  ring

/-- Complete the square when the leading coefficient is nonzero and
apply the finite-field sum-of-two-squares theorem. When it vanishes, the
form restricted to `y = 1` is affine with a nonzero slope. -/
private theorem prime_form_represents {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (A B C a t : ZMod p) (ha : a ≠ 0) (hdet : A*C-B^2 = a^2) :
    ∃ x y : ZMod p, A*x^2 + 2*B*x*y + C*y^2 = t := by
  by_cases hA : A = 0
  · have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      exact (Nat.not_le_of_lt hp) (Nat.le_of_dvd (by decide)
        ((ZMod.natCast_eq_zero_iff 2 p).mp h))
    have hB : B ≠ 0 := by
      intro h
      exact (pow_ne_zero 2 ha) (by simpa [hA, h] using hdet.symm)
    refine ⟨(t-C)/(2*B), 1, ?_⟩
    simp only [hA, zero_mul, zero_add, one_pow, mul_one]
    linear_combination div_mul_cancel₀ (t-C) (mul_ne_zero htwo hB)
  · obtain ⟨u, v, huv⟩ := ZMod.sq_add_sq p (A*t)
    let y := v/a
    let x := (u-B*y)/A
    have hy : a*y = v := by
      dsimp [y]
      rw [mul_comm, div_mul_cancel₀ _ ha]
    have hx : A*x + B*y = u := by
      dsimp [x]
      rw [mul_comm A, div_mul_cancel₀ _ hA, sub_add_cancel]
    refine ⟨x, y, mul_left_cancel₀ hA ?_⟩
    calc
      _ = (A*x + B*y)^2 + (a*y)^2 := by linear_combination y^2 * hdet
      _ = _ := by rwa [hx, hy]

/-- A point other than `(0,0)` can be brought to the first coordinate
vector by elementary shears. On coefficients this gives the represented
value as the leading coefficient of a form in the same shear orbit. -/
private theorem binary_form_shear_value {R : Type*} [Field R] (P : R × R × R → Prop)
    (hX : ∀ k q, P q → P (binaryFormShearX k q))
    (hY : ∀ k q, P q → P (binaryFormShearY k q))
    (q : R × R × R) (hq : P q) (x y : R) (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ q' : R × R × R, P q' ∧ q'.1 = binaryFormValue q x y := by
  by_cases hy : y = 0
  · subst y
    have hx : x ≠ 0 := hxy.resolve_right (fun h => h rfl)
    let k := -1/x
    let u := binaryFormShearY k q
    let v := binaryFormShearX (x-1) u
    let w := binaryFormShearY 1 v
    refine ⟨w, hY 1 v (hX (x-1) u (hY k q hq)), ?_⟩
    have hk : 1 + k*x = 0 := by
      dsimp [k]
      rw [div_mul_cancel₀ _ hx]
      ring
    calc
      w.1 = binaryFormValue w 1 0 := by simp [binaryFormValue]
      _ = binaryFormValue v 1 1 := by
        change binaryFormValue (binaryFormShearY 1 v) 1 0 = _
        rw [binaryFormValue_shearY, mul_one, zero_add]
      _ = binaryFormValue u x 1 := by
        change binaryFormValue (binaryFormShearX (x-1) u) 1 1 = _
        rw [binaryFormValue_shearX, show 1 + (x-1)*1 = x by ring]
      _ = _ := by
        change binaryFormValue (binaryFormShearY k q) x 1 = _
        rw [binaryFormValue_shearY, hk]
  · let k := (x-1)/y
    let u := binaryFormShearX k q
    let v := binaryFormShearY y u
    refine ⟨v, hY y u (hX k q hq), ?_⟩
    have hk : 1 + k*y = x := by
      dsimp [k]
      rw [div_mul_cancel₀ _ hy]
      ring
    calc
      v.1 = binaryFormValue v 1 0 := by simp [binaryFormValue]
      _ = binaryFormValue u 1 y := by
        change binaryFormValue (binaryFormShearY y u) 1 0 = _
        rw [binaryFormValue_shearY, mul_one, zero_add]
      _ = _ := by
        change binaryFormValue (binaryFormShearX k q) 1 y = _
        rw [binaryFormValue_shearX, hk]

/-- Every nonzero value occurs as the leading coefficient of a reachable
form. The predicate can impose a fixed determinant or orbit
membership, as long as it is stable under both shears. -/
private theorem prime_form_shear_covers {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (P : ZMod p × ZMod p × ZMod p → Prop)
    (hX : ∀ k q, P q → P (binaryFormShearX k q))
    (hY : ∀ k q, P q → P (binaryFormShearY k q))
    (A B C a t : ZMod p) (ha : a ≠ 0) (ht : t ≠ 0)
    (hdet : A*C-B^2 = a^2) (hP : P (A,B,C)) :
    ∃ B' C', P (t,B',C') := by
  obtain ⟨x, y, he⟩ := prime_form_represents hp A B C a t ha hdet
  have hn : x ≠ 0 ∨ y ≠ 0 := by
    by_cases hx : x = 0
    · exact Or.inr fun hy => ht (by simpa [hx, hy] using he.symm)
    · exact Or.inl hx
  obtain ⟨⟨a', b', c'⟩, hp', ha'⟩ := binary_form_shear_value P hX hY (A,B,C) hP x y hn
  change a' = A*x^2 + 2*B*x*y + C*y^2 at ha'
  rw [he] at ha'
  subst a'
  exact ⟨b', c', hp'⟩

/-- Any predicate containing an initial triple of determinant `a²` and
closed under the two coefficient shears contains the full determinant
level. This includes target triples with vanishing leading coefficient. -/
theorem prime_form_shear_orbit {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (P : ZMod p → ZMod p → ZMod p → Prop)
    (hX : ∀ k A B C, P A B C → P A (B+k*A) (C+2*k*B+k^2*A))
    (hY : ∀ k A B C, P A B C → P (A+2*k*B+k^2*C) (B+k*C) C)
    (A B C a A' B' C' : ZMod p) (ha : a ≠ 0)
    (hdet : A*C-B^2 = a^2) (hdet' : A'*C'-B'^2 = a^2) (hP : P A B C) :
    P A' B' C' := by
  let Q (q : ZMod p × ZMod p × ZMod p) :=
    P q.1 q.2.1 q.2.2 ∧ q.1*q.2.2-q.2.1^2 = a^2
  have hXQ (k : ZMod p) (q : ZMod p × ZMod p × ZMod p) (hq : Q q) :
      Q (binaryFormShearX k q) := by
    refine ⟨hX _ _ _ _ hq.1, ?_⟩
    simp only [binaryFormShearX]
    linear_combination hq.2
  have hYQ (k : ZMod p) (q : ZMod p × ZMod p × ZMod p) (hq : Q q) :
      Q (binaryFormShearY k q) := by
    refine ⟨hY _ _ _ _ hq.1, ?_⟩
    simp only [binaryFormShearY]
    linear_combination hq.2
  have reach (D E F : ZMod p) (hD : D ≠ 0) (hdetD : D*F-E^2 = a^2) : P D E F := by
    obtain ⟨b,c,hq⟩ := prime_form_shear_covers hp Q hXQ hYQ A B C a D ha hD hdet ⟨hP,hdet⟩
    let k := (E-b)/D
    have hk : b+k*D = E := by
      dsimp [k]
      rw [div_mul_cancel₀ _ hD]
      ring
    have hkeep := (hXQ k (D,b,c) hq).2
    change D*(c+2*k*b+k^2*D)-(b+k*D)^2 = a^2 at hkeep
    rw [hk] at hkeep
    have hc : c+2*k*b+k^2*D = F := by
      apply mul_left_cancel₀ hD
      linear_combination hkeep - hdetD
    simpa only [hk, hc] using hX k D b c hq.1
  by_cases hA : A' = 0
  · have hB : B' ≠ 0 := by
      intro h
      exact (pow_ne_zero 2 ha) (by simpa [hA, h] using hdet'.symm)
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      exact (Nat.not_le_of_lt hp) (Nat.le_of_dvd (by decide)
        ((ZMod.natCast_eq_zero_iff 2 p).mp h))
    have ht : ∃ k : ZMod p, A'+2*k*B'+k^2*C' ≠ 0 := by
      by_cases hplus : A'+2*1*B'+(1 : ZMod p)^2*C' = 0
      · refine ⟨-1, fun hminus => ?_⟩
        have hfour : 2*(2*B') = 0 := by linear_combination hplus - hminus
        exact (mul_ne_zero htwo (mul_ne_zero htwo hB)) hfour
      · exact ⟨1, hplus⟩
    obtain ⟨k, hk⟩ := ht
    have hq := reach _ _ _ hk (show (A'+2*k*B'+k^2*C')*C'-(B'+k*C')^2 = a^2 by
      linear_combination hdet')
    have hback := hY (-k) _ _ _ hq
    have hbackA : A'+2*k*B'+k^2*C'+2*(-k)*(B'+k*C')+(-k)^2*C' = A' := by ring
    have hbackB : B'+k*C'+(-k)*C' = B' := by ring
    simpa only [hbackA, hbackB] using hback
  · exact reach A' B' C' hA hdet'

end Kontorovich.ApollonianLocalGlobal
