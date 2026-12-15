module

public import Kontorovich.ApollonianLocalGlobal.LocalInvolution
import Mathlib.Algebra.Ring.Parity

/-! The even reflection action gives the primitive-pair change of variables
over any modulus, including the bad primes. -/

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

variable {R : Type*} [CommRing R]

/-- The Descartes reflection over a coefficient ring. -/
def ringReflect (i : Fin 4) (v : Fin 4 → R) : Fin 4 → R :=
  fun j => if j = i then 2 * (v 0 + v 1 + v 2 + v 3) - 3 * v i else v j

def ringOrbit (v : Fin 4 → R) (w : List (Fin 4)) : Fin 4 → R :=
  w.foldl (fun u i => ringReflect i u) v

theorem ringReflect_twice (i : Fin 4) (v : Fin 4 → R) :
    ringReflect i (ringReflect i v) = v := by
  funext j
  by_cases h : j = i
  · subst j
    fin_cases i <;> norm_num [ringReflect] <;> ring
  · simp [ringReflect, h]

theorem ringOrbit_intCast (v : Quad) (w : List (Fin 4)) :
    ringOrbit (fun i => (v i : R)) w = fun i => (orbit v w i : R) := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih =>
    have h : ringReflect i (fun j => (v j : R)) = fun j => (reflect i v j : R) := by
      funext j
      by_cases hj : j = i <;> simp [ringReflect, reflect, total, hj]
    change ringOrbit (ringReflect i (fun j => (v j : R))) w = _
    rw [h, ih]
    rfl

theorem linearValue_intCast (v : Quad) (x y : ℤ) :
    linearValue (2 * (x : R)) (y : R) (fun i => (v i : R)) = (shifted v x y : R) := by
  simp [linearValue, shifted, form, TauCeti.BinaryQuadraticForm.eval_def]

private theorem shear_up (u y : R) (v : Fin 4 → R) :
    linearValue (u + 2*y) y (ringReflect 2 (ringReflect 3 v)) = linearValue u y v := by
  norm_num [linearValue, ringReflect]
  ring

private theorem shear_um (u y : R) (v : Fin 4 → R) :
    linearValue (u + -2*y) y (ringReflect 3 (ringReflect 2 v)) = linearValue u y v := by
  norm_num [linearValue, ringReflect]
  ring

private theorem shear_yp (u y : R) (v : Fin 4 → R) :
    linearValue u (y + 2*u) (ringReflect 2 (ringReflect 1 v)) = linearValue u y v := by
  norm_num [linearValue, ringReflect]
  ring

private theorem shear_ym (u y : R) (v : Fin 4 → R) :
    linearValue u (y + -2*u) (ringReflect 1 (ringReflect 2 v)) = linearValue u y v := by
  norm_num [linearValue, ringReflect]
  ring

variable {A : Type*} [AddCommMonoid A]

private theorem sum_reflect_pair_eq (S : Finset (Fin 4 → R))
    (hS : ∀ w : List (Fin 4), Even w.length → ∀ v ∈ S, ringOrbit v w ∈ S)
    (F : (Fin 4 → R) → A) (i j : Fin 4) :
    ∑ v ∈ S, F (ringReflect j (ringReflect i v)) = ∑ v ∈ S, F v := by
  have hp (i j : Fin 4) (v : Fin 4 → R) (hv : v ∈ S) :
      ringReflect j (ringReflect i v) ∈ S :=
    hS [i, j] (show Even (2 : ℕ) by decide) v hv
  refine Finset.sum_bij (fun v _ => ringReflect j (ringReflect i v)) (hp i j) ?_ ?_ ?_
  · intro a b _ _ h
    exact Function.Involutive.injective (ringReflect_twice i)
      (Function.Involutive.injective (ringReflect_twice j) h)
  · intro b hb
    exact ⟨_, hp j i b hb, by rw [ringReflect_twice, ringReflect_twice]⟩
  · intros
    rfl

private theorem sum_shear (S : Finset (Fin 4 → R))
    (hS : ∀ w : List (Fin 4), Even w.length → ∀ v ∈ S, ringOrbit v w ∈ S)
    (φ : R → A) (i j : Fin 4) {u y u' y' : ℤ}
    (he : ∀ v, linearValue (u' : R) (y' : R) (ringReflect j (ringReflect i v)) =
      linearValue (u : R) (y : R) v) :
    (∑ v ∈ S, φ (linearValue (u : R) (y : R) v)) =
      ∑ v ∈ S, φ (linearValue (u' : R) (y' : R) v) := by
  calc
    _ = ∑ v ∈ S, φ (linearValue (u' : R) (y' : R) (ringReflect j (ringReflect i v))) :=
      Finset.sum_congr rfl fun v _ => congrArg φ (he v).symm
    _ = _ := sum_reflect_pair_eq S hS (fun v => φ (linearValue (u' : R) (y' : R) v)) i j

private theorem sum_descend (S : Finset (Fin 4 → R))
    (hS : ∀ w : List (Fin 4), Even w.length → ∀ v ∈ S, ringOrbit v w ∈ S)
    (φ : R → A) (u y : ℤ) (h : IsCoprime u y) (hu : u % 2 = 0) :
    (∑ v ∈ S, φ (linearValue (u : R) (y : R) v)) = ∑ v ∈ S, φ (v 3) := by
  have hy : y % 2 = 1 := by
    by_contra hn
    have hu' : (2 : ℤ) ∣ u := by omega
    have hy' : (2 : ℤ) ∣ y := by omega
    have := Int.isUnit_iff.mp (h.isUnit_of_dvd' hu' hy')
    omega
  by_cases hz : u = 0
  · subst u
    rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp h) with rfl | rfl
    all_goals
      apply Finset.sum_congr rfl
      intro v _
      congr 1
      norm_num [linearValue]
  by_cases hup : (u + 2*y).natAbs + y.natAbs < u.natAbs + y.natAbs
  · have hs := sum_shear S hS φ 3 2 (u' := u + 2*y) (y' := y)
        (u := u) (y := y) (fun v => by simpa using shear_up (u : R) (y : R) v)
    exact hs.trans (sum_descend S hS φ (u + 2*y) y (h.add_mul_right_left 2) (by omega))
  by_cases hum : (u + -2*y).natAbs + y.natAbs < u.natAbs + y.natAbs
  · have hs := sum_shear S hS φ 2 3 (u' := u + -2*y) (y' := y)
        (u := u) (y := y) (fun v => by simpa using shear_um (u : R) (y : R) v)
    exact hs.trans (sum_descend S hS φ (u + -2*y) y (h.add_mul_right_left (-2)) (by omega))
  by_cases hyp : u.natAbs + (y + 2*u).natAbs < u.natAbs + y.natAbs
  · have hs := sum_shear S hS φ 1 2 (u' := u) (y' := y + 2*u)
        (u := u) (y := y) (fun v => by simpa using shear_yp (u : R) (y : R) v)
    exact hs.trans (sum_descend S hS φ u (y + 2*u) (h.add_mul_right_right 2) hu)
  by_cases hym : u.natAbs + (y + -2*u).natAbs < u.natAbs + y.natAbs
  · have hs := sum_shear S hS φ 2 1 (u' := u) (y' := y + -2*u)
        (u := u) (y := y) (fun v => by simpa using shear_ym (u : R) (y : R) v)
    exact hs.trans (sum_descend S hS φ u (y + -2*u) (h.add_mul_right_right (-2)) hu)
  omega
termination_by u.natAbs + y.natAbs
decreasing_by all_goals assumption

/-- BK (6.6) for the primitive pair: the shifted-value distribution equals the
fourth-coordinate distribution on any set stable under even reflection words.
The identity holds over every coefficient ring, in particular ZMod q. -/
private theorem sum_primitive_linearValue (S : Finset (Fin 4 → R))
    (hS : ∀ w : List (Fin 4), Even w.length → ∀ v ∈ S, ringOrbit v w ∈ S)
    (φ : R → A) (x y : ℤ) (h : IsCoprime (2*x) y) :
    (∑ v ∈ S, φ (linearValue (2 * (x : R)) (y : R) v)) = ∑ v ∈ S, φ (v 3) := by
  simpa only [Int.cast_mul, Int.cast_ofNat] using sum_descend S hS φ (2*x) y h (by omega)

/-- The even-word orbit as a finite set over a finite coefficient ring. -/
noncomputable def evenRingOrbit [Fintype R] (v : Fin 4 → R) : Finset (Fin 4 → R) := by
  classical
  exact Finset.univ.filter fun u => ∃ w : List (Fin 4), Even w.length ∧ ringOrbit v w = u

theorem sum_evenRingOrbit_primitive [Fintype R] (v : Fin 4 → R)
    (φ : R → A) (x y : ℤ) (h : IsCoprime (2*x) y) :
    (∑ u ∈ evenRingOrbit v, φ (linearValue (2 * (x : R)) (y : R) u)) =
      ∑ u ∈ evenRingOrbit v, φ (u 3) := by
  classical
  refine sum_primitive_linearValue _ ?_ φ x y h
  intro w hw u hu
  simp only [evenRingOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  obtain ⟨wv, hv, rfl⟩ := hu
  exact ⟨wv ++ w, by simpa only [List.length_append] using hv.add hw,
    by simp only [ringOrbit, List.foldl_append]⟩

end Kontorovich.ApollonianLocalGlobal
