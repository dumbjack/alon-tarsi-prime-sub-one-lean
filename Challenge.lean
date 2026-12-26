module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/--
A latin square of order `n` is an `n × n` matrix with entries in `Fin n` such that each symbol
appears exactly once in every row and exactly once in every column.
-/
structure LatinSquare (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) (Fin n)
  /-- Each row is a permutation of `Fin n`. -/
  row_injective : ∀ i, Function.Injective (mat i)
  /-- Each column is a permutation of `Fin n`. -/
  col_injective : ∀ j, Function.Injective (mat.transpose j)

namespace EvenOddLatinSquares

variable {n : ℕ}

/-- The `i`-th row of the latin square `L`, as a permutation of `Fin n`. -/
noncomputable def rowPerm (L : LatinSquare n) (i : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (L.mat i) (Finite.injective_iff_bijective.mp (L.row_injective i))

/-- The `j`-th column of the latin square `L`, as a permutation of `Fin n`. -/
noncomputable def colPerm (L : LatinSquare n) (j : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (L.mat.transpose j) (Finite.injective_iff_bijective.mp (L.col_injective j))

/-- The sign of a latin square: the product of the signs of all its rows and all its columns. -/
noncomputable def sign (L : LatinSquare n) : ℤˣ :=
  (∏ i, Equiv.Perm.sign (rowPerm L i)) * ∏ j, Equiv.Perm.sign (colPerm L j)

/-- The number $ELS(n)$ of even latin squares of order $n$. -/
noncomputable def numEven (n : ℕ) : ℕ := Nat.card {L : LatinSquare n // sign L = 1}

/-- The number $OLS(n)$ of odd latin squares of order $n$. -/
noncomputable def numOdd (n : ℕ) : ℕ := Nat.card {L : LatinSquare n // sign L = -1}

/-- For a prime $p$, the numbers of even and odd latin squares of order $p - 1$ differ [Gl10]. This
is the fact behind `RotaBasisConjecture.rota_basis_conjecture.variants.prime_sub_one`. -/
theorem alon_tarsi.variants.prime_sub_one (p : ℕ) (hp : p.Prime) :
    numEven (p - 1) ≠ numOdd (p - 1) := by
  sorry

end EvenOddLatinSquares
