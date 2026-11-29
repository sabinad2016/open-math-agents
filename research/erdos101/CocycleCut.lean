import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

namespace Cocycle101
open Finset

private theorem count_directed_cuts {α : Type*} [DecidableEq α]
    (V : Finset α) (x y : α) (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) :
    (V.powerset.filter (fun C => x ∈ C ∧ y ∉ C)).card = 2 ^ (V.card - 2) := by
  let t := (V.erase x).erase y
  have htx : x ∉ t := by simp [t]
  have hty : y ∉ t := by simp [t]
  have htv : t ⊆ V := (erase_subset _ _).trans (erase_subset _ _)
  have hf : V.powerset.filter (fun C => x ∈ C ∧ y ∉ C) = t.powerset.image (insert x) := by
    ext C
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hC, hxc, hyc⟩
      refine ⟨C.erase x, ?_, insert_erase hxc⟩
      intro z hz
      obtain ⟨hzx,hzc⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨fun h => hyc (h ▸ hzc), mem_erase.mpr ⟨hzx,hC hzc⟩⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨insert_subset hx (hd.trans htv), mem_insert_self ..,
        fun hh => (mem_insert.mp hh).elim hxy.symm (fun hh' => hty (hd hh'))⟩
  have inj : Set.InjOn (insert x) (↑t.powerset : Set (Finset α)) := by
    intro a ha b hb eq
    have hxa : x ∉ a := fun h => htx (mem_powerset.mp ha h)
    have hxb : x ∉ b := fun h => htx (mem_powerset.mp hb h)
    simpa [hxa,hxb] using congrArg (fun k : Finset α => k.erase x) eq
  have hy' : y ∈ V.erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
  rw [hf, card_image_of_injOn inj, card_powerset]
  simp only [t, card_erase_of_mem hy', card_erase_of_mem hx, Nat.sub_sub]

/-- A loop-free finite family of directed pairs has a cut retaining at least
one quarter of all its pairs in the specified direction. Edges are indexed
independently, so distinct edges may have the same endpoints. -/
theorem exists_quarter_directed_cut {α ι : Type*} [DecidableEq α]
    (V : Finset α) (E : Finset ι) (x y : ι → α)
    (ends : ∀ e ∈ E, x e ∈ V ∧ y e ∈ V ∧ x e ≠ y e) :
    ∃ C ∈ V.powerset, E.card ≤ 4 * (E.filter (fun e => x e ∈ C ∧ y e ∉ C)).card := by
  classical
  by_cases h : E.Nonempty
  · obtain ⟨e,he⟩ := h
    obtain ⟨hxe,hye,hne⟩ := ends e he
    have h2 : 2 ≤ V.card := by
      have v : ({x e, y e} : Finset α) ⊆ V := insert_subset hxe (singleton_subset_iff.mpr hye)
      simpa [hne] using card_le_card v
    have hp : V.powerset.card = 4 * (2 ^ (V.card-2)) := by
      rw [card_powerset, show V.card = V.card-2+2 by omega, pow_add]
      simp only [Nat.add_sub_cancel]; omega
    have tot : (∑ C ∈ V.powerset, (E.filter (fun e => x e ∈ C ∧ y e ∉ C)).card) =
        E.card * 2^(V.card-2) := by
      simp only [card_filter]
      rw [sum_comm]
      calc
        _ = ∑ _e ∈ E, 2^(V.card-2) := by
          apply sum_congr rfl
          intro i hi
          obtain ⟨hh,hh',hhh⟩ := ends i hi
          simpa only [card_filter] using count_directed_cuts V (x i) (y i) hh hh' hhh
        _ = _ := by simp
    apply exists_le_of_sum_le (s := V.powerset) (f := fun _ => E.card) (g := fun C => 4 * (E.filter (fun e => x e ∈ C ∧ y e ∉ C)).card) ⟨∅, mem_powerset.mpr (empty_subset _)⟩
    rw [← mul_sum, tot, sum_const, smul_eq_mul, hp]
    exact le_of_eq (by ring)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact ⟨∅, by simp, by simp⟩

/-- Keep one of three colors for the extra point and separate the selected
and extra points by a single global cut, losing a factor of at most twelve. -/
theorem exists_twelve_uniform_cut {α ι : Type*} [DecidableEq α]
    (V : Finset α) (E : Finset ι) (color : ι → Fin 3) (x y : ι → α)
    (ends : ∀ e ∈ E, x e ∈ V ∧ y e ∈ V ∧ x e ≠ y e) :
    ∃ j : Fin 3, ∃ C ∈ V.powerset,
      E.card ≤ 12 * ((E.filter (fun e => color e = j)).filter (fun e => x e ∈ C ∧ y e ∉ C)).card := by
  classical
  have partition : (∑ j : Fin 3, (E.filter (fun e => color e = j)).card) = E.card := by
    simpa using sum_card_fiberwise_eq_card_filter E univ color
  have htotal : (∑ _j : Fin 3, E.card) ≤ ∑ j : Fin 3, 3 * (E.filter (fun e => color e = j)).card := by
    rw [← mul_sum, partition]
    simp
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty htotal
  obtain ⟨C,hC,hquarter⟩ := exists_quarter_directed_cut V (E.filter (fun e => color e = j)) x y
    (fun e he => ends e (mem_filter.mp he).1)
  exact ⟨j,C,hC,by omega⟩

end Cocycle101
#print axioms Cocycle101.exists_quarter_directed_cut

#print axioms Cocycle101.exists_twelve_uniform_cut
