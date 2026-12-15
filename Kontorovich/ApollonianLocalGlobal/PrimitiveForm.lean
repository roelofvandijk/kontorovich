module

public import Kontorovich.ApollonianLocalGlobal.ShiftedForms
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-! Primitivity of the symmetric matrix of the form attached to a frame. -/

public section
namespace Kontorovich.ApollonianLocalGlobal

private theorem descartes_comp_perm (v : Quad) (σ : Equiv.Perm (Fin 4)) :
    descartes (v ∘ σ) = descartes v := by
  have ht : total (v ∘ σ) = total v := by
    simpa only [Fin.sum_univ_four, total, Function.comp_apply] using
      Equiv.sum_comp σ v
  have hs : (v ∘ σ) 0 ^ 2 + (v ∘ σ) 1 ^ 2 + (v ∘ σ) 2 ^ 2 + (v ∘ σ) 3 ^ 2 =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    simpa only [Fin.sum_univ_four, Function.comp_apply] using
      Equiv.sum_comp σ (fun i => (v i) ^ 2)
  rw [descartes, descartes, ht, hs]

private theorem dvd_reflect {d : ℤ} {v : Quad} (h : ∀ j, d ∣ v j) (i j : Fin 4) :
    d ∣ reflect i v j := by
  by_cases hj : j = i
  · have ht : d ∣ total v := (((h 0).add (h 1)).add (h 2)).add (h 3)
    simpa only [reflect, ite_eq_left hj] using (ht.mul_left 2).sub ((h i).mul_left 3)
  · simpa only [reflect, ite_eq_right hj] using h j

private theorem dvd_of_dvd_orbit {d : ℤ} {v : Quad} (w : List (Fin 4))
    (h : ∀ j, d ∣ orbit v w j) : ∀ j, d ∣ v j := by
  induction w generalizing v with
  | nil => exact h
  | cons i w ih =>
    have hv : ∀ j, d ∣ reflect i v j := ih h
    simpa only [reflect_twice] using dvd_reflect hv i

private theorem cast_prime_dvd_of_dvd_sq {p : ℕ} (hp : p.Prime) {z : ℤ}
    (h : (p : ℤ) ∣ z ^ 2) : (p : ℤ) ∣ z := by
  apply Int.natCast_dvd.mpr
  exact hp.dvd_of_dvd_pow (by simpa only [Int.natAbs_pow] using Int.natCast_dvd.mp h)

/-- BK §2. The matrix entries A, B and C of the form attached to any frame
have gcd one, with B half of the stored middle coefficient. -/
theorem frame_form_primitive (s : Seed) (w : List (Fin 4)) (σ : Equiv.Perm (Fin 4)) :
    let v := frame s w σ
    ∃ B : ℤ, (form v).b = 2 * B ∧ Int.gcd (Int.gcd (form v).a B : ℤ) (form v).c = 1 := by
  let v := frame s w σ
  have hv : descartes v = 0 := by
    change descartes (orbit s.bend w ∘ σ) = 0
    rw [descartes_comp_perm, orbit_cone, s.cone]
  have hT2 : (2 : ℤ) ∣ total v ^ 2 := ⟨_, (sub_eq_zero.mp hv).symm⟩
  have hT : (2 : ℤ) ∣ total v :=
    cast_prime_dvd_of_dvd_sq Nat.prime_two hT2
  obtain ⟨t, ht⟩ := hT
  let B := t - v 2
  have hB : (form v).b = 2 * B := by
    change v 0 + v 1 - v 2 + v 3 = 2 * (t - v 2)
    unfold total at ht
    omega
  refine ⟨B, hB, ?_⟩
  have hdet : v 0 ^ 2 = (form v).a * (form v).c - B ^ 2 := by
    have hd := form_discrim v
    rw [hv, TauCeti.BinaryQuadraticForm.discrim_def, hB] at hd
    unfold discrim at hd
    nlinarith only [hd]
  by_contra hn
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn
  have hpdvd' := Int.natCast_dvd_natCast.mpr hpdvd
  have hpgcd := hpdvd'.trans (Int.gcd_dvd_left (Int.gcd (form v).a B : ℤ) (form v).c)
  have hpA := hpgcd.trans (Int.gcd_dvd_left (form v).a B)
  have hpB := hpgcd.trans (Int.gcd_dvd_right (form v).a B)
  have hpC := hpdvd'.trans (Int.gcd_dvd_right (Int.gcd (form v).a B : ℤ) (form v).c)
  have h0sq : (p : ℤ) ∣ v 0 ^ 2 := by
    rw [hdet, pow_two]
    exact (hpA.mul_right (form v).c).sub (hpB.mul_right B)
  have h0 : (p : ℤ) ∣ v 0 :=
    cast_prime_dvd_of_dvd_sq hp h0sq
  have h1 : (p : ℤ) ∣ v 1 := by
    simpa [form] using hpA.sub h0
  have h3 : (p : ℤ) ∣ v 3 := by
    simpa [form] using hpC.sub h0
  have h2 : (p : ℤ) ∣ v 2 := by
    have he : v 2 = (form v).a + v 3 - 2 * B := by
      change v 0 + v 1 - v 2 + v 3 = 2 * B at hB
      change v 2 = (v 0 + v 1) + v 3 - 2 * B
      omega
    rw [he]
    exact (hpA.add h3).sub (hpB.mul_left 2)
  have hframe (j : Fin 4) : (p : ℤ) ∣ v j := by
    fin_cases j <;> assumption
  have horbit (j : Fin 4) : (p : ℤ) ∣ orbit s.bend w j := by
    simpa only [v, frame, Function.comp_apply, Equiv.apply_symm_apply] using
      hframe (σ.symm j)
  exact hp.ne_one (s.primitive p (dvd_of_dvd_orbit w horbit))

end Kontorovich.ApollonianLocalGlobal
