import Mathlib

/-!
Finite algebraic steps in the wreath-excursion argument posted on the Thompson F topic.
The grid and group presentation here are independent of a choice of combing.

Source:
https://github.com/AlyciaBHZ/L4H-20261217-095141-8CA7-AutomaticThompsonGroupF/blob/99d741e0637abecb764296c8e75893cdec35e5d2/research/WreathEscape.tex
-/

namespace ThompsonWreath

section Grid

variable {G : Type*} [Group G]

/-- Product of the first `width` horizontal labels, in traversal order. -/
def rowProduct (horizontal : ℕ → ℕ → G) (level : ℕ) : ℕ → G
  | 0 => 1
  | width + 1 => rowProduct horizontal level width * horizontal width level

/-- A strip of commuting squares preserves the product from the lower left to the upper right. -/
theorem rowProduct_strip (horizontal vertical : ℕ → ℕ → G) (level width : ℕ)
    (square : ∀ i < width,
      horizontal i level * vertical (i + 1) level =
        vertical i level * horizontal i (level + 1)) :
    rowProduct horizontal level width * vertical width level =
      vertical 0 level * rowProduct horizontal (level + 1) width := by
  induction width with
  | zero => simp [rowProduct]
  | succ width ih =>
    have strip := ih (fun i hi => square i (Nat.lt_succ_of_lt hi))
    simp only [rowProduct]
    calc
      (rowProduct horizontal level width * horizontal width level) *
            vertical (width + 1) level =
          rowProduct horizontal level width *
            (vertical width level * horizontal width (level + 1)) := by
              rw [mul_assoc, square width (Nat.lt_succ_self width)]
      _ = (rowProduct horizontal level width * vertical width level) *
            horizontal width (level + 1) := by rw [mul_assoc]
      _ = vertical 0 level * (rowProduct horizontal (level + 1) width *
            horizontal width (level + 1)) := by rw [strip, mul_assoc]

/-- With identical sides and a trivial bottom product, the top product is trivial. -/
theorem rowProduct_top_eq_one (horizontal vertical : ℕ → ℕ → G) (width height : ℕ)
    (square : ∀ j < height, ∀ i < width,
      horizontal i j * vertical (i + 1) j = vertical i j * horizontal i (j + 1))
    (sides : ∀ j < height, vertical 0 j = vertical width j)
    (bottom : rowProduct horizontal 0 width = 1) :
    rowProduct horizontal height width = 1 := by
  induction height with
  | zero => exact bottom
  | succ height ih =>
    have lower := ih (fun j hj => square j (Nat.lt_succ_of_lt hj))
      (fun j hj => sides j (Nat.lt_succ_of_lt hj))
    have strip := rowProduct_strip horizontal vertical height width
      (square height (Nat.lt_succ_self height))
    rw [lower, one_mul, ← sides height (Nat.lt_succ_self height)] at strip
    exact mul_left_cancel ((mul_one (vertical 0 height)).trans strip).symm

end Grid

/-- The group word used for each commutator relation. -/
def commutator {G : Type*} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

/-- The base group before adjoining the index shift in the posted argument. -/
def nearbyRelations (radius : ℕ) : Set (FreeGroup ℤ) :=
  {w | ∃ i j : ℤ, (i - j).natAbs ≤ radius ∧ w = commutator (FreeGroup.of i) (FreeGroup.of j)}

abbrev NearbyGroup (radius : ℕ) := PresentedGroup (nearbyRelations radius)

def lamp {radius : ℕ} (i : ℤ) : NearbyGroup radius := PresentedGroup.of i

/-- Distant indices have noncommuting images already in a three-point permutation group. -/
theorem distant_commutator_ne_one {radius n : ℕ} (far : radius < n) :
    commutator (lamp (radius := radius) 0) (lamp (n : ℤ)) ≠ 1 := by
  let model (i : ℤ) : Equiv.Perm (Fin 3) :=
    if i = 0 then Equiv.swap 0 1 else if i = (n : ℤ) then Equiv.swap 1 2 else 1
  have nz : n ≠ 0 := by omega
  have fit : ∀ word ∈ nearbyRelations radius, FreeGroup.lift model word = 1 := by
    rintro _ ⟨i, j, close, rfl⟩
    simp only [commutator, map_mul, map_inv, FreeGroup.lift_apply_of]
    have no_forward : ¬(i = 0 ∧ j = (n : ℤ)) := by
      rintro ⟨rfl, rfl⟩
      simp at close
      omega
    have no_backward : ¬(j = 0 ∧ i = (n : ℤ)) := by
      rintro ⟨rfl, rfl⟩
      simp at close
      omega
    by_cases hi0 : i = 0
    · by_cases hj0 : j = 0
      · simp [model, hi0, hj0]
      · have hjn : j ≠ (n : ℤ) := fun eq => no_forward ⟨hi0, eq⟩
        simp [model, hi0, hj0, hjn]
    · by_cases hj0 : j = 0
      · have hin : i ≠ (n : ℤ) := fun eq => no_backward ⟨hj0, eq⟩
        simp [model, hi0, hj0, hin]
      · by_cases hin : i = (n : ℤ) <;> by_cases hjn : j = (n : ℤ) <;>
          simp [model, hi0, hj0, hin, hjn, nz]
  let projection := PresentedGroup.toGroup fit
  intro trivial
  have image := congrArg projection trivial
  have acts (i : ℤ) : projection (lamp i) = model i := PresentedGroup.toGroup.of fit
  simp only [commutator, map_mul, map_inv, map_one, acts] at image
  have nontrivial :
      commutator (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2) ≠ 1 := by decide
  apply nontrivial
  simpa [commutator, model, nz] using image

#print axioms rowProduct_top_eq_one
#print axioms distant_commutator_ne_one

end ThompsonWreath
