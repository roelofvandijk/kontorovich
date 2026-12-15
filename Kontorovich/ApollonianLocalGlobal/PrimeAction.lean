module
public import Kontorovich.ApollonianLocalGlobal.DigitLift
public import Kontorovich.ApollonianLocalGlobal.PrimeShears
public import Kontorovich.ApollonianLocalGlobal.PrimeConnectivity
public import Kontorovich.ApollonianLocalGlobal.PrimeForm
import Mathlib.Algebra.Field.ZMod

/-! BK Lemma 2.3(2). Work with the action on the primitive cone, which
is the exact consequence used in the local analysis. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset Matrix
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

private theorem cone_perm (v : Fin 4 → ZMod p) (σ : Equiv.Perm (Fin 4)) :
    coneForm (v ∘ σ) = coneForm v := by
  have ht := Equiv.sum_comp σ v
  have hs := Equiv.sum_comp σ (fun i => (v i)^2)
  simp only [Fin.sum_univ_four] at ht hs
  simp only [coneForm,Function.comp_apply,hs,ht]

theorem orbit_perm (x y : Fin 4 → ZMod p) (σ : Equiv.Perm (Fin 4))
    (h : y ∘ σ ∈ evenRingOrbit (x ∘ σ)) : y ∈ evenRingOrbit x := by
  simp only [evenRingOrbit,mem_filter,mem_univ,true_and] at h ⊢
  obtain ⟨w,hw,he⟩ := h
  let v : Quad := fun i => (x i).val
  have hx : (fun i => (v i : ZMod p)) = x := by ext i; simp [v]
  have hx' : (fun i => ((v ∘ σ) i : ZMod p)) = x ∘ σ := by
    funext i
    exact congrFun hx (σ i)
  rw [← hx',ringOrbit_intCast] at he
  refine ⟨w.map σ,by simpa using hw,?_⟩
  rw [← hx,ringOrbit_intCast]
  have hr := orbit_relabel v (w.map σ) σ
  simp only [List.map_map, Equiv.symm_comp_self, List.map_id] at hr
  rw [hr] at he
  funext i
  simpa using congrFun he (σ.symm i)

private theorem localOrbit_in_cone (s : Seed) (σ : Equiv.Perm (Fin 4))
    {x : Fin 4 → ZMod p} (hx : x ∈ localOrbit s σ p) :
    coneForm x = 0 ∧ x ≠ 0 := by
  obtain ⟨t,ht⟩ := permuted_seed s σ
  have he : localOrbit s σ p = evenRingOrbit (reduceQuad p t.bend) := by
    rw [ht]
    rfl
  rw [he] at hx
  obtain ⟨b,hb⟩ := seed_orbit_primitive t x hx
  refine ⟨?_,fun h => ?_⟩
  · simp only [evenRingOrbit,mem_filter,mem_univ,true_and] at hx
    obtain ⟨w,_,rfl⟩ := hx
    rw [show ringOrbit (reduceQuad p t.bend) w = reduceQuad p (orbit t.bend w) from
      ringOrbit_intCast _ _, reduce_level,orbit_cone,t.cone,Int.cast_zero]
  · rw [h,dotProduct_zero] at hb
    exact zero_ne_one hb

private theorem localOrbit_of_transitive (s : Seed) (σ : Equiv.Perm (Fin 4))
    (htr : ∀ x y : Fin 4 → ZMod p, coneForm x = 0 → coneForm y = 0 →
      x ≠ 0 → y ≠ 0 → y ∈ evenRingOrbit x) :
    localOrbit s σ p = primitiveCone (ZMod p) := by
  let v : Fin 4 → ZMod p := fun i => s.bend (σ i)
  have hv : v ∈ localOrbit s σ p := by
    simp only [localOrbit,evenRingOrbit,mem_filter,mem_univ,true_and]
    exact ⟨[],by simp,rfl⟩
  obtain ⟨hc,hn⟩ := localOrbit_in_cone s σ hv
  ext x
  simp only [primitiveCone,mem_filter,mem_univ,true_and]
  constructor
  · intro hx
    obtain ⟨hc',hn'⟩ := localOrbit_in_cone s σ hx
    exact ⟨hc',fun c he => (smul_eq_zero.mp he).resolve_right hn'⟩
  · rintro ⟨hx,ha⟩
    exact htr v x hc hx hn (fun h => one_ne_zero (ha 1 (by simp [h])))

private theorem coordinate_of_first
    (h0 : ∀ x y : Fin 4 → ZMod p, coneForm x = 0 → coneForm y = 0 →
      x 0 ≠ 0 → x 0 = y 0 → y ∈ evenRingOrbit x)
    (x y : Fin 4 → ZMod p) (i : Fin 4) (hx : coneForm x = 0) (hy : coneForm y = 0)
    (hn : x i ≠ 0) (he : x i = y i) : y ∈ evenRingOrbit x := by
  apply orbit_perm x y (Equiv.swap 0 i)
  apply h0
  · rw [cone_perm,hx]
  · rw [cone_perm,hy]
  · simpa using hn
  · simpa using he

private theorem primeForm_det (hp : 2 < p) (x : Fin 4 → ZMod p) (hx : coneForm x = 0) :
    primeFormA x * primeFormC x - primeFormB x ^ 2 = x 0 ^ 2 := by
  have h₂ : (2:ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide : 0 < 2)
      ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  unfold primeFormA primeFormB primeFormC
  unfold coneForm at hx
  field_simp
  linear_combination -hx

private theorem primeForm_injective (hp : 2 < p) {x y : Fin 4 → ZMod p}
    (h₀ : x 0 = y 0) (ha : primeFormA x = primeFormA y)
    (hb : primeFormB x = primeFormB y) (hc : primeFormC x = primeFormC y) :
    x = y := by
  have h₂ : (2:ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide : 0 < 2)
      ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  unfold primeFormA at ha
  unfold primeFormB at hb
  unfold primeFormC at hc
  have hb' := (div_left_inj₀ h₂).mp hb
  funext i
  fin_cases i
  · exact h₀
  · exact add_left_cancel (h₀ ▸ ha : y 0 + x 1 = y 0 + y 1)
  · change x 2 = y 2
    linear_combination ha + hc - h₀ - hb'
  · exact add_left_cancel (h₀ ▸ hc : y 0 + x 3 = y 0 + y 3)

private theorem prime_even_first (hp : 2 < p)
    (x y : Fin 4 → ZMod p) (hx : coneForm x = 0) (hy : coneForm y = 0)
    (hn : x 0 ≠ 0) (he : x 0 = y 0) : y ∈ evenRingOrbit x := by
  let P (A B C : ZMod p) := ∃ v ∈ evenRingOrbit x, v 0 = x 0 ∧
    primeFormA v = A ∧ primeFormB v = B ∧ primeFormC v = C
  have hX (k A B C : ZMod p) (h : P A B C) : P A (B+k*A) (C+2*k*B+k^2*A) := by
    obtain ⟨v,hv,hv₀,rfl,rfl,rfl⟩ := h
    obtain ⟨w,hw,hw₀,ha,hb,hc⟩ := prime_evenOrbit_shearC p (by omega) v k
    exact ⟨w,evenRingOrbit_trans hv hw,hw₀.trans hv₀,ha,hb.trans (by ring),hc.trans (by ring)⟩
  have hY (k A B C : ZMod p) (h : P A B C) : P (A+2*k*B+k^2*C) (B+k*C) C := by
    obtain ⟨v,hv,hv₀,rfl,rfl,rfl⟩ := h
    obtain ⟨w,hw,hw₀,ha,hb,hc⟩ := prime_evenOrbit_shearA p (by omega) v k
    exact ⟨w,evenRingOrbit_trans hv hw,hw₀.trans hv₀,ha.trans (by ring),hb.trans (by ring),hc⟩
  have hxx : x ∈ evenRingOrbit x := by
    simp only [evenRingOrbit,mem_filter,mem_univ,true_and]
    exact ⟨[],by simp,rfl⟩
  obtain ⟨v,hv,hv₀,ha,hb,hc⟩ := prime_form_shear_orbit hp P hX hY
    _ _ _ (x 0) (primeFormA y) (primeFormB y) (primeFormC y) hn (primeForm_det hp x hx)
    ((primeForm_det hp y hy).trans (congrArg (fun a => a^2) he.symm))
    ⟨x,hxx,rfl,rfl,rfl,rfl⟩
  exact primeForm_injective hp (hv₀.trans he) ha hb hc ▸ hv

/-- The good-prime orbit consequence of BK Lemma 2.3(2). -/
theorem localOrbit_eq_primitiveCone (s : Seed) (σ : Equiv.Perm (Fin 4))
    (h5 : 5 ≤ p) : localOrbit s σ p = primitiveCone (ZMod p) := by
  apply localOrbit_of_transitive
  intro x y hx hy hx₀ hy₀
  exact prime_evenRingOrbit_of_coordinate_connectivity (Fact.out : p.Prime) h5
    (coordinate_of_first (prime_even_first (by omega))) hx hy hx₀ hy₀

end Kontorovich.ApollonianLocalGlobal
