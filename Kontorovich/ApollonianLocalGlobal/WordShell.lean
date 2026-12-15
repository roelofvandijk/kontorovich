module
public import Kontorovich.ApollonianLocalGlobal.OrbitSlices
public import Kontorovich.ApollonianLocalGlobal.AuxiliaryPrime
public import Kontorovich.ApollonianLocalGlobal.BoxEnsemble

/-! BK (3.3), (5.12)–(5.18). Keep the two factor indices even when
the resulting word or the evaluated matrix occurs more than once. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Classical

structure WordShell (ι κ : Type*) where
  I : Finset ι
  J : Finset κ
  left : ι → List (Fin 4)
  right : κ → List (Fin 4)
  evenLeft : ∀ i ∈ I, Even (left i).length
  evenRight : ∀ z ∈ J, Even (right z).length

variable {ι κ : Type*}

def WordShell.indices (P : WordShell ι κ) (s : Seed) (j : Fin 4) (T : ℝ) :=
  (P.I ×ˢ P.J).filter fun iz =>
    T/100 < (orbit s.bend (P.right iz.2 ++ P.left iz.1) j : ℝ)

def WordShell.words (P : WordShell ι κ) (s : Seed) (j : Fin 4) (T scale : ℝ)
    (hscale : 0 ≤ scale) : List WeightedWordPair :=
  (P.indices s j T).toList.map fun iz =>
    ⟨P.left iz.1, P.right iz.2, scale, hscale⟩

private theorem WordShell.indices_count (P : WordShell ι κ) (s : Seed) (j : Fin 4)
    (T : ℝ) (q : ℕ) (a : ℤ) :
    (((P.indices s j T).filter fun iz =>
      (q:ℤ) ∣ orbit s.bend (P.right iz.2 ++ P.left iz.1) j - a).card:ℝ) ≤
    ∑ i ∈ P.I, ((P.J.filter fun z =>
      (q:ℤ) ∣ orbit s.bend (P.right z ++ P.left i) j - a).card:ℝ) := by
  let f (iz : ι × κ) := (q:ℤ) ∣ orbit s.bend (P.right iz.2 ++ P.left iz.1) j - a
  have hs : (P.indices s j T).filter f ⊆ (P.I ×ˢ P.J).filter f :=
    fun iz h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  simp only [f,card_eq_sum_ones,sum_filter,sum_product,Nat.cast_sum]
  exact le_rfl

/-- BK Lemma 5.2 from the two individual coset-counting estimates.
The small-modulus input uses the exact orbit index, the large one the
distribution of the output row. -/
theorem WordShell.modular_count (P : WordShell ι κ) (s : Seed) (j : Fin 4)
    (T : ℝ) (q : ℕ) [NeZero q] (a : ℤ) (H : ℕ)
    (height : ∀ i ∈ P.I, ∀ k, |outputRow j (P.left i) k| ≤ (H:ℤ))
    (η A B E₁ E₂ X : ℝ) (hη : η ≤ 1/12)
    (hA : (P.I.card:ℝ) ≤ A) (hB : (P.J.card:ℝ) ≤ B)
    (he₁ : 0 ≤ E₁) (he₂ : 0 ≤ E₂)
    (hsmall : q ≤ 24 * (2 * H)^4 →
      (q:ℝ)^4 * E₂ ≤ B ∧
      ∀ x ∈ evenRingOrbit (reduceQuad q s.bend),
        ((P.J.filter (fun z => reduceQuad q (orbit s.bend (P.right z)) = x)).card:ℝ)
          ≤ B / (evenRingOrbit (reduceQuad q s.bend)).card + E₂)
    (hX : 3 ≤ X) (hXq : (q:ℝ)^η ≤ X) (hbal : (3*X)^3 * E₁ ≤ A)
    (hm : ∀ p : ℕ, p.Prime → X ≤ (p:ℝ) → (p:ℝ) ≤ 3*X → ∀ x,
      ((P.I.filter (fun i => reduceQuad p (outputRow j (P.left i)) = x)).card:ℝ)
        ≤ A / (p:ℝ)^3 + E₁) :
    (((P.indices s j T).filter fun iz =>
      (q:ℤ) ∣ orbit s.bend (P.right iz.2 ++ P.left iz.1) j - a).card:ℝ) ≤
      64 * A * B / (q:ℝ)^η := by
  have ha := (Nat.cast_nonneg P.I.card (α := ℝ)).trans hA
  have hb := (Nat.cast_nonneg P.J.card (α := ℝ)).trans hB
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  refine (P.indices_count s j T q a).trans ?_
  rcases le_or_gt q (24 * (2 * H)^4) with hs|hl
  · obtain ⟨hbal',hm'⟩ := hsmall hs
    refine (sum_le_sum (g := fun _ => 64 * B / (q:ℝ)^η) (fun i hi =>
      small_orbit_count s j P.J (P.left i) (P.evenLeft i hi) P.right P.evenRight a
        η B E₂ hη hb he₂ hbal' hm')).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hA (by positivity)).trans_eq (by ring)
  · refine (two_factor_large_count_power_saving s j P.I P.J P.left P.right H q a
      height hl A E₁ X η ha he₁ hX hbal hXq hm).trans ?_
    refine (mul_le_mul_of_nonneg_right hB (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg ha hb]) (by positivity)

/-- Parameters of (3.3)–(3.9). The first coordinate is the cut bend,
and coordinate 3 is the output. -/
def WordShell.box (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
    (T scale : ℝ) (hscale : 0 ≤ scale) (D : BoxEnsemble) : BoxEnsemble :=
  { D with labels := σ, words := P.words s (σ 0) T scale hscale }

theorem WordShell.box_even (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
    (T scale : ℝ) (hscale : 0 ≤ scale) (D : BoxEnsemble)
    (r : Sample) (hr : r ∈ (P.box s σ T scale hscale D).window.rows) :
    Even (r.rightWord ++ r.leftWord).length := by
  obtain ⟨p,_,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  obtain ⟨iz,hiz,rfl⟩ := List.mem_map.mp hw
  obtain ⟨hi,hz⟩ := mem_product.mp (mem_filter.mp (mem_toList.mp hiz)).1
  rw [List.length_append]
  exact (P.evenRight _ hz).add (P.evenLeft _ hi)

theorem WordShell.box_mass (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
    (T scale : ℝ) (hscale : 0 ≤ scale) (D : BoxEnsemble) :
    (P.box s σ T scale hscale D).mass = (P.indices s (σ 0) T).card * scale := by
  simp [box, BoxEnsemble.mass, words, Function.comp_def]

theorem WordShell.box_mass_le (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
    (T scale : ℝ) (hscale : 0 ≤ scale) (D : BoxEnsemble) :
    (P.box s σ T scale hscale D).mass ≤ (P.I.card:ℝ) * P.J.card * scale := by
  rw [box_mass, ← Nat.cast_mul, ← Finset.card_product]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hscale

end Kontorovich.ApollonianLocalGlobal
