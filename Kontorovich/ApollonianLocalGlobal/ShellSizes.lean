module
public import Kontorovich.ApollonianLocalGlobal.LargeBlocks
public import Kontorovich.ApollonianLocalGlobal.WordShell
import Mathlib.Tactic.GCongr

/-! BK (3.4), §§7–9. Replace the active count by the product of the
two radial bounds, keeping the first factor separately for collisions. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Classical

theorem mediumBlockCost_mono_card (A Z X T Y ε scale η C D : ℝ)
    (U k F L N V V' Q H m : ℕ) (ha : 0 ≤ A) (hz : 0 ≤ Z) (hx : 0 ≤ X)
    (ht : 0 ≤ T) (hy : 0 ≤ Y) (hc : 0 ≤ C) (hd : 0 ≤ D) (hv : V ≤ V') :
    mediumBlockCost A Z X T Y ε scale η C D U k F L N V Q H m ≤
      mediumBlockCost A Z X T Y ε scale η C D U k F L N V' Q H m := by
  unfold mediumBlockCost mediumPartnerCost
  gcongr

theorem largeDivisorCost_mono_card (A B C Z ε D X Y W : ℝ) (Q u H M L V V' I I' N F : ℕ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hz : 0 ≤ Z) (hd : 0 ≤ D)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hv : V ≤ V') (hi : I ≤ I') :
    largeDivisorCost A B C Z ε D X Y W Q u H M L V I N F ≤
      largeDivisorCost A B C Z ε D X Y W Q u H M L V' I' N F := by
  unfold largeDivisorCost largeMassCost largeOrdinaryCost
  dsimp only
  gcongr

theorem WordShell.indices_le_product {ι κ : Type*} (P : WordShell ι κ)
    (s : Seed) (j : Fin 4) (T A B : ℝ)
    (ha : (P.I.card:ℝ) ≤ A) (hb : (P.J.card:ℝ) ≤ B) :
    ((P.indices s j T).card:ℝ) ≤ A*B := by
  have hh : (P.indices s j T).card ≤ (P.I ×ˢ P.J).card := card_filter_le _ _
  rw [card_product] at hh
  have hc : ((P.indices s j T).card:ℝ) ≤ (P.I.card:ℝ)*P.J.card := by exact_mod_cast hh
  exact hc.trans (mul_le_mul ha hb (by positivity) ((Nat.cast_nonneg _).trans ha))

end Kontorovich.ApollonianLocalGlobal
