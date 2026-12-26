module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Wilson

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

/-! ### Private proof of Glynn's theorem (`alon_tarsi.variants.prime_sub_one`) -/

section PrimeSubOne

open MvPolynomial

private lemma finsupp_finset_sum_apply {α β ι : Type*} [AddCommMonoid β] (s : Finset ι)
    (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx]

private lemma pow_eq_prod_fin {M : Type*} [CommMonoid M] (a : M) (m : ℕ) :
    a ^ m = ∏ _k : Fin m, a := by
  simp

/-! #### 1. Vanishing lemma for `MvPolynomial` over `ZMod p` -/

private lemma degreeOf_rename_equiv {R : Type*} [CommSemiring R] {α β : Type*}
    (e : α ≃ β) (Q : MvPolynomial α R) (b : β) :
    (MvPolynomial.rename e Q).degreeOf b = Q.degreeOf (e.symm b) := by
  classical
  simp only [MvPolynomial.degreeOf_eq_sup]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun d hd => ?_
    have hne : (MvPolynomial.rename e Q).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hpre : ∃ d', Finsupp.mapDomain e d' = d :=
      ⟨Finsupp.mapDomain e.symm d, by
        ext x; simp [Finsupp.mapDomain_equiv_apply]⟩
    obtain ⟨d', rfl⟩ := hpre
    rw [MvPolynomial.coeff_rename_mapDomain e e.injective] at hne
    have hmem : d' ∈ Q.support := MvPolynomial.mem_support_iff.mpr hne
    have hval : (Finsupp.mapDomain e d') b = d' (e.symm b) := by
      rw [Finsupp.mapDomain_equiv_apply]
    rw [hval]
    exact Finset.le_sup (f := fun m : α →₀ ℕ => m (e.symm b)) hmem
  · refine Finset.sup_le fun d hd => ?_
    have hne : (MvPolynomial.rename e Q).coeff (Finsupp.mapDomain e d) ≠ 0 := by
      rw [MvPolynomial.coeff_rename_mapDomain e e.injective]
      exact MvPolynomial.mem_support_iff.mp hd
    have hmem : Finsupp.mapDomain e d ∈ (MvPolynomial.rename e Q).support :=
      MvPolynomial.mem_support_iff.mpr hne
    have hval : (Finsupp.mapDomain e d) b = d (e.symm b) := by
      rw [Finsupp.mapDomain_equiv_apply]
    rw [← hval]
    exact Finset.le_sup (f := fun m : β →₀ ℕ => m b) hmem

private lemma mvPoly_eq_zero_of_eval_eq_zero {p : ℕ} [Fact p.Prime] :
    ∀ {ι : Type*} [Fintype ι] (Q : MvPolynomial ι (ZMod p)),
      (∀ i, Q.degreeOf i < p) →
      (∀ a : ι → ZMod p, MvPolynomial.eval a Q = 0) →
      Q = 0 := by
  intro ι _
  refine Fintype.induction_empty_option (P := fun α =>
    ∀ (Q : MvPolynomial α (ZMod p)),
      (∀ i, Q.degreeOf i < p) →
      (∀ a : α → ZMod p, MvPolynomial.eval a Q = 0) →
      Q = 0) ?_ ?_ ?_ ι
  · intro α β _ e ih Q hdeg heval
    let Q' : MvPolynomial α (ZMod p) := MvPolynomial.rename e.symm Q
    have hQ' : Q' = 0 := by
      apply ih Q'
      · intro i
        simpa [Q', degreeOf_rename_equiv] using hdeg (e i)
      · intro a
        simp only [Q', MvPolynomial.eval_rename]
        exact heval (a ∘ e.symm)
    have h1 : MvPolynomial.rename e Q' = Q := by
      simp [Q', MvPolynomial.rename_rename]
    rw [← h1, hQ', map_zero]
  · intro Q _ heval
    have h0 := heval PEmpty.elim
    have hC : MvPolynomial.C (MvPolynomial.eval PEmpty.elim Q) = Q := by
      apply MvPolynomial.ext
      intro d
      have hd : d = 0 := Finsupp.ext fun x => x.elim
      subst hd
      rw [MvPolynomial.coeff_C, MvPolynomial.eval_eq']
      simp only [↓reduceIte]
      by_cases hmem : (0 : PEmpty →₀ ℕ) ∈ Q.support
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; exact absurd (Finsupp.ext fun x => x.elim) hb
        · intro h0'; exact absurd hmem h0'
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun b hb => ?_
        have : b = 0 := Finsupp.ext fun x => x.elim
        subst this
        exact absurd hb hmem
    rw [← hC, h0, map_zero]
  · intro α _ ih Q hdeg heval
    classical
    let e := MvPolynomial.optionEquivLeft (ZMod p) α
    let P : Polynomial (MvPolynomial α (ZMod p)) := e Q
    have hP_natDeg : P.natDegree < p := by
      simpa [P, e, MvPolynomial.natDegree_optionEquivLeft] using hdeg none
    have hP_coeff : ∀ k : ℕ, P.coeff k = 0 := by
      intro k
      apply ih (P.coeff k)
      · intro j
        have hle : (P.coeff k).degreeOf j ≤ Q.degreeOf (some j) := by
          simp only [MvPolynomial.degreeOf_eq_sup]
          refine Finset.sup_le fun m hm => ?_
          have hm' : m.optionElim k ∈ Q.support :=
            (MvPolynomial.mem_support_coeff_optionEquivLeft (R := ZMod p)).mp hm
          have hval : (m.optionElim k) (some j) = m j := Finsupp.optionElim_apply_some k m j
          rw [← hval]
          exact Finset.le_sup (f := fun d : Option α →₀ ℕ => d (some j)) hm'
        exact lt_of_le_of_lt hle (hdeg (some j))
      · intro a
        let q : Polynomial (ZMod p) := P.map (MvPolynomial.eval a)
        have hq_eval : ∀ t : ZMod p, q.eval t = 0 := by
          intro t
          rw [← MvPolynomial.optionEquivLeft_elim_eval (R := ZMod p) (S₁ := α) a t Q]
          exact heval (fun x => Option.elim x t a)
        have hq_zero : q = 0 := by
          by_contra hq
          have hsub : (Finset.univ : Finset (ZMod p)) ⊆ q.roots.toFinset := by
            intro t _
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def]
            exact hq_eval t
          have hcard1 : p ≤ q.roots.card := by
            calc p = Fintype.card (ZMod p) := (ZMod.card p).symm
              _ = (Finset.univ : Finset (ZMod p)).card := rfl
              _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
              _ ≤ q.roots.card := Multiset.toFinset_card_le _
          have hcard2 : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
          have hdeg_q : q.natDegree < p :=
            lt_of_le_of_lt Polynomial.natDegree_map_le hP_natDeg
          omega
        have := congrArg (fun r => r.coeff k) hq_zero
        simpa [q] using this
    have hP_zero : P = 0 := AddMonoidAlgebra.ext (Finsupp.ext hP_coeff)
    exact e.injective (by simpa [P] using hP_zero)

/-! #### 2. Power sums in `ZMod p` and coefficient extraction -/

private lemma sum_pow_zmod_eq_zero {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p - 1) :
    ∑ a : ZMod p, a ^ k = 0 := by
  have hp : p.Prime := Fact.out
  by_cases hk0 : k = 0
  · subst hk0
    simp [ZMod.card p]
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hgk : (g : ZMod p) ^ k ≠ 1 := by
      intro h1
      have h1u : g ^ k = 1 := Units.ext (by simpa using h1)
      have hdvd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one h1u
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
            ZMod.card_units_eq_totient, Nat.totient_prime hp]
      rw [hord] at hdvd
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      exact absurd (Nat.le_of_dvd hkpos hdvd) (not_le.mpr hk)
    let e : ZMod p ≃ ZMod p :=
      { toFun := fun a => (g : ZMod p) * a
        invFun := fun a => ((g⁻¹ : (ZMod p)ˣ) : ZMod p) * a
        left_inv := fun a => by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
        right_inv := fun a => by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul] }
    have hmul : (g : ZMod p) ^ k * ∑ a : ZMod p, a ^ k = ∑ a : ZMod p, a ^ k := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv e (fun a => (g : ZMod p) ^ k * a ^ k) (fun a => a ^ k) fun a => ?_
      change (g : ZMod p) ^ k * a ^ k = ((g : ZMod p) * a) ^ k
      rw [mul_pow]
    have hsub : ((g : ZMod p) ^ k - 1) * ∑ a : ZMod p, a ^ k = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgk)

private lemma sum_pow_zmod_sub_one {p : ℕ} [Fact p.Prime] :
    ∑ a : ZMod p, a ^ (p - 1) = -1 := by
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have h1 : ∑ a : ZMod p, a ^ (p - 1) = ∑ a ∈ Finset.univ.erase (0 : ZMod p), (1 : ZMod p) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    rw [zero_pow hp1, zero_add]
    refine Finset.sum_congr rfl fun a ha => ?_
    exact ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase ha)
  rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card p, nsmul_eq_mul, mul_one, Nat.cast_sub hp.one_le, ZMod.natCast_self,
      Nat.cast_one, zero_sub]

private noncomputable def dMax (n p : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => p - 1)

private lemma sum_eval_eq_neg_one_pow_mul_coeff {n p : ℕ} [Fact p.Prime]
    (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ n * (p - 1)) :
    ∑ y : Fin n → ZMod p, MvPolynomial.eval y P =
      (-1 : ZMod p) ^ n * P.coeff (dMax n p) := by
  have hsum : ∑ y : Fin n → ZMod p, MvPolynomial.eval y P =
      ∑ d ∈ P.support, P.coeff d * ∑ y : Fin n → ZMod p, ∏ j : Fin n, (y j) ^ (d j) := by
    simp_rw [MvPolynomial.eval_eq']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
  rw [hsum]
  have hterm : ∀ d ∈ P.support,
      ∑ y : Fin n → ZMod p, ∏ j : Fin n, (y j) ^ (d j) =
        if d = dMax n p then (-1 : ZMod p) ^ n else 0 := by
    intro d hd
    have hprod : ∑ y : Fin n → ZMod p, ∏ j : Fin n, (y j) ^ (d j) =
        ∏ j : Fin n, ∑ a : ZMod p, a ^ (d j) := (Fintype.prod_sum (fun j a => a ^ (d j))).symm
    rw [hprod]
    split_ifs with heq
    · subst heq
      simp [dMax, sum_pow_zmod_sub_one]
    · have hsum_le : ∑ j : Fin n, d j ≤ n * (p - 1) := by
        have h1 : d.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
        rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl)] at h1
        exact h1.trans hdeg
      have hex : ∃ j : Fin n, d j < p - 1 := by
        by_contra hall
        push Not at hall
        have hge : n * (p - 1) ≤ ∑ j : Fin n, d j := by
          calc n * (p - 1) = ∑ _j : Fin n, (p - 1) := by simp
            _ ≤ ∑ j : Fin n, d j := Finset.sum_le_sum fun j _ => hall j
        have hall_eq : ∀ j : Fin n, d j = p - 1 := by
          intro j
          by_contra hne
          have hgt : p - 1 < d j := lt_of_le_of_ne (hall j) (Ne.symm hne)
          have hlt : ∑ _k : Fin n, (p - 1) < ∑ k : Fin n, d k :=
            Finset.sum_lt_sum (fun k _ => hall k) ⟨j, Finset.mem_univ j, hgt⟩
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
          omega
        exact heq (Finsupp.ext fun j => by simpa [dMax] using hall_eq j)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (sum_pow_zmod_eq_zero hj)
  rw [Finset.sum_congr rfl fun d hd => by rw [hterm d hd]]
  by_cases hmem : dMax n p ∈ P.support
  · rw [Finset.sum_eq_single (dMax n p)]
    · simp [mul_comm]
    · intro d _ hne; simp [hne]
    · intro habs; exact absurd hmem habs
  · have hcz : P.coeff (dMax n p) = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hcz, mul_zero]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hne : d ≠ dMax n p := fun h => hmem (h ▸ hd)
    simp [hne]

/-! #### 3. Pointwise determinant identity over `ZMod p` -/

private lemma totalDegree_finset_prod_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_finset_sum_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i => (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max_left _ ih)

private lemma coeff_rowProd_pow_eq_det_pow {n p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    ((∏ i : Fin n, ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ (p - 1)).coeff
      (dMax n p) = A.det ^ (p - 1) := by
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  set fA : MvPolynomial (Fin n) (ZMod p) :=
    (∏ i : Fin n, ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ (p - 1)
  have hdeg : fA.totalDegree ≤ n * (p - 1) := by
    calc fA.totalDegree
        ≤ (p - 1) * (∏ i : Fin n, ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
      _ ≤ (p - 1) * ∑ i : Fin n, (∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j).totalDegree :=
          Nat.mul_le_mul_left _ (totalDegree_finset_prod_le _ _)
      _ ≤ (p - 1) * ∑ _i : Fin n, 1 := by
          refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => ?_)
          refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
          exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      _ = n * (p - 1) := by simp [mul_comm]
  have hkey := sum_eval_eq_neg_one_pow_mul_coeff fA hdeg
  have hsum_eval : ∑ y : Fin n → ZMod p, MvPolynomial.eval y fA =
      ((Finset.univ.filter (fun y : Fin n → ZMod p => ∀ i, A.mulVec y i ≠ 0)).card : ZMod p) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hev : MvPolynomial.eval y fA = (∏ i : Fin n, A.mulVec y i) ^ (p - 1) := by
      simp [fA, Matrix.mulVec, dotProduct, map_pow, map_prod, map_sum]
    rw [hev]
    split_ifs with hall
    · have hne : ∏ i : Fin n, A.mulVec y i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hall i
      simpa using ZMod.pow_card_sub_one_eq_one hne
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hz : ∏ k : Fin n, A.mulVec y k = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      simp [hz, zero_pow hp1]
  by_cases hdet : A.det = 0
  · rw [hdet, zero_pow hp1]
    have hker : ∃ v : Fin n → ZMod p, v ≠ 0 ∧ A.mulVec v = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨v, hvne, hv0⟩ := hker
    have hex_i : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hvne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex_i
    let S := {y : Fin n → ZMod p // ∀ i, A.mulVec y i ≠ 0}
    let S₀ := {y : Fin n → ZMod p // (∀ i, A.mulVec y i ≠ 0) ∧ y i₀ = 0}
    let eS : S ≃ S₀ × ZMod p :=
      { toFun := fun y =>
          (⟨y.1 - (y.1 i₀ / v i₀) • v, by
            refine ⟨fun i => ?_, ?_⟩
            · have hm : A.mulVec (y.1 - (y.1 i₀ / v i₀) • v) = A.mulVec y.1 := by
                rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hv0, smul_zero, sub_zero]
              rw [hm]; exact y.2 i
            · simp [div_mul_cancel₀ _ hi₀]⟩, y.1 i₀)
        invFun := fun p' =>
          ⟨p'.1.1 + (p'.2 / v i₀) • v, fun i => by
            have hm : A.mulVec (p'.1.1 + (p'.2 / v i₀) • v) = A.mulVec p'.1.1 := by
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv0, smul_zero, add_zero]
            rw [hm]; exact p'.1.2.1 i⟩
        left_inv := fun y => by
          ext j; simp
        right_inv := fun ⟨⟨u, hu1, hu0⟩, c⟩ => by
          ext j
          · simp [hu0, div_mul_cancel₀ _ hi₀]
          · simp [hu0, div_mul_cancel₀ _ hi₀] }
    have hcard : (Finset.univ.filter (fun y : Fin n → ZMod p => ∀ i, A.mulVec y i ≠ 0)).card =
        Fintype.card S₀ * p := by
      rw [← Fintype.card_subtype, Fintype.card_congr eS, Fintype.card_prod, ZMod.card p]
    rw [hsum_eval, hcard, Nat.cast_mul, ZMod.natCast_self, mul_zero] at hkey
    have hunit : (-1 : ZMod p) ^ n ≠ 0 := pow_ne_zero n (by simp)
    exact (mul_eq_zero.mp hkey.symm).resolve_left hunit
  · rw [ZMod.pow_card_sub_one_eq_one hdet]
    let eA : (Fin n → ZMod p) ≃ (Fin n → ZMod p) :=
      { toFun := A.mulVec
        invFun := (A⁻¹).mulVec
        left_inv := fun y => by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet),
              Matrix.one_mulVec]
        right_inv := fun y => by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),
              Matrix.one_mulVec] }
    have hcard : (Finset.univ.filter (fun y : Fin n → ZMod p => ∀ i, A.mulVec y i ≠ 0)).card =
        (p - 1) ^ n := by
      have h1 : (Finset.univ.filter (fun y : Fin n → ZMod p => ∀ i, A.mulVec y i ≠ 0)).card =
          (Finset.univ.filter (fun z : Fin n → ZMod p => ∀ i, z i ≠ 0)).card := by
        refine Finset.card_bij (fun y _ => eA y) ?_ ?_ ?_
        · intro y hy; simpa [eA] using hy
        · intro y₁ _ y₂ _ h; exact eA.injective h
        · intro z hz
          refine ⟨eA.symm z, ?_, eA.apply_symm_apply z⟩
          have hmv : A.mulVec (eA.symm z) = z := eA.apply_symm_apply z
          simpa [hmv] using hz
      rw [h1]
      have h2 : (Finset.univ.filter (fun z : Fin n → ZMod p => ∀ i, z i ≠ 0)).card =
          Fintype.card (Fin n → {a : ZMod p // a ≠ 0}) := by
        rw [← Fintype.card_subtype]
        exact Fintype.card_congr
          { toFun := fun ⟨z, hz⟩ i => ⟨z i, hz i⟩
            invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h2, Fintype.card_fun, Fintype.card_fin]
      have hc : Fintype.card {a : ZMod p // a ≠ 0} = p - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card p]
      rw [hc]
    rw [hsum_eval, hcard, Nat.cast_pow, Nat.cast_sub hp.one_le, ZMod.natCast_self,
        Nat.cast_one, zero_sub] at hkey
    have hunit : (-1 : ZMod p) ^ n ≠ 0 := pow_ne_zero n (by simp)
    exact mul_left_cancel₀ hunit (by rw [← hkey, mul_one])

/-! #### 4. Glynn's polynomial identity in `MvPolynomial (Fin n × Fin n) (ZMod p)` -/

private noncomputable def rowProdPoly (n p : ℕ) :
    MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) (ZMod p)) :=
  ∏ i : Fin n, (∑ j : Fin n, MvPolynomial.C (MvPolynomial.X (i, j)) * MvPolynomial.X j) ^ (p - 1)

private noncomputable def glynnLHS (n p : ℕ) : MvPolynomial (Fin n × Fin n) (ZMod p) :=
  (rowProdPoly n p).coeff (dMax n p)

private noncomputable def glynnRHS (n p : ℕ) : MvPolynomial (Fin n × Fin n) (ZMod p) :=
  (Matrix.det (Matrix.of fun i j => MvPolynomial.X (i, j) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) (ZMod p)))) ^ (p - 1)

private lemma degreeOf_glynnLHS_le {n p : ℕ} [Fact p.Prime] (ij : Fin n × Fin n) :
    (glynnLHS n p).degreeOf ij ≤ p - 1 := by
  classical
  have hexp : rowProdPoly n p =
      ∑ F : Fin n → Fin (p - 1) → Fin n,
        MvPolynomial.C (∏ i : Fin n, ∏ k : Fin (p - 1), MvPolynomial.X (i, F i k)) *
        (∏ i : Fin n, ∏ k : Fin (p - 1), MvPolynomial.X (F i k)) := by
    unfold rowProdPoly
    have hpow : ∀ i : Fin n,
        (∑ j : Fin n, MvPolynomial.C (MvPolynomial.X (i, j)) * MvPolynomial.X j :
          MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) (ZMod p))) ^ (p - 1) =
        ∑ f : Fin (p - 1) → Fin n,
          ∏ k : Fin (p - 1), (MvPolynomial.C (MvPolynomial.X (i, f k)) * MvPolynomial.X (f k)) := by
      intro i
      rw [pow_eq_prod_fin]
      exact Fintype.prod_sum fun (_ : Fin (p - 1)) (j : Fin n) =>
        (MvPolynomial.C (MvPolynomial.X (i, j)) * MvPolynomial.X j :
          MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) (ZMod p)))
    simp_rw [hpow]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    simp_rw [Finset.prod_mul_distrib, map_prod]
  rw [glynnLHS, hexp, MvPolynomial.coeff_sum]
  refine (MvPolynomial.degreeOf_sum_le ij _ _).trans (Finset.sup_le fun F _ => ?_)
  rw [MvPolynomial.coeff_C_mul]
  have h1 : ((∏ i : Fin n, ∏ k : Fin (p - 1), MvPolynomial.X (i, F i k)) *
      (∏ i : Fin n, ∏ k : Fin (p - 1), (MvPolynomial.X (F i k) :
        MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) (ZMod p)))).coeff (dMax n p)).degreeOf ij ≤
      (∏ i : Fin n, ∏ k : Fin (p - 1), MvPolynomial.X (i, F i k) :
        MvPolynomial (Fin n × Fin n) (ZMod p)).degreeOf ij := by
    have hcoef_01 : ∀ (q : MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) (ZMod p)))
        (d : Fin n →₀ ℕ),
        (∃ e : Fin n →₀ ℕ, q = MvPolynomial.monomial e 1) →
        q.coeff d = 0 ∨ q.coeff d = 1 := by
      rintro q d ⟨e, rfl⟩
      rw [MvPolynomial.coeff_monomial]
      split_ifs <;> simp
    have hmon : ∃ e : Fin n →₀ ℕ,
        (∏ i : Fin n, ∏ k : Fin (p - 1), (MvPolynomial.X (F i k) :
          MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) (ZMod p)))) =
        MvPolynomial.monomial e 1 := by
      refine ⟨∑ i : Fin n, ∑ k : Fin (p - 1), Finsupp.single (F i k) 1, ?_⟩
      simp only [MvPolynomial.X, MvPolynomial.monomial_sum_one]
    rcases hcoef_01 _ (dMax n p) hmon with h0 | h1'
    · rw [h0, mul_zero, MvPolynomial.degreeOf_zero]; exact Nat.zero_le _
    · rw [h1', mul_one]
  refine h1.trans ?_
  refine (MvPolynomial.degreeOf_prod_le ij _ _).trans ?_
  rw [Finset.sum_eq_single ij.1]
  · refine (MvPolynomial.degreeOf_prod_le ij _ _).trans ?_
    calc ∑ k : Fin (p - 1), (MvPolynomial.X (ij.1, F ij.1 k) :
            MvPolynomial (Fin n × Fin n) (ZMod p)).degreeOf ij
        ≤ ∑ _k : Fin (p - 1), 1 := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases heq : (ij.1, F ij.1 k) = ij
          · rw [heq]; exact (MvPolynomial.degreeOf_X_self ij).le
          · rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm heq)]; exact Nat.zero_le 1
      _ = p - 1 := by simp
  · intro i _ hi
    have hz : ∀ k : Fin (p - 1),
        (MvPolynomial.X (i, F i k) : MvPolynomial (Fin n × Fin n) (ZMod p)).degreeOf ij = 0 := by
      intro k
      refine MvPolynomial.degreeOf_X_of_ne fun h => hi (congrArg Prod.fst h).symm
    have hle := MvPolynomial.degreeOf_prod_le ij (Finset.univ : Finset (Fin (p - 1)))
      (fun k => (MvPolynomial.X (i, F i k) : MvPolynomial (Fin n × Fin n) (ZMod p)))
    simp only [hz, Finset.sum_const_zero] at hle
    exact Nat.eq_zero_of_le_zero hle
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma degreeOf_glynnRHS_le {n p : ℕ} [Fact p.Prime] (ij : Fin n × Fin n) :
    (glynnRHS n p).degreeOf ij ≤ p - 1 := by
  classical
  unfold glynnRHS
  refine (MvPolynomial.degreeOf_pow_le ij _ _).trans ?_
  have hdet : (Matrix.det (Matrix.of fun i j => MvPolynomial.X (i, j) :
      Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) (ZMod p)))).degreeOf ij ≤ 1 := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine (MvPolynomial.degreeOf_sum_le ij _ _).trans (Finset.sup_le fun σ _ => ?_)
    have hsmul : (Equiv.Perm.sign σ •
        ∏ i : Fin n, (Matrix.of (fun i j => MvPolynomial.X (i, j)) :
          Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) (ZMod p))).transpose (σ i) i).degreeOf ij ≤
        (∏ i : Fin n, (MvPolynomial.X (i, σ i) : MvPolynomial (Fin n × Fin n) (ZMod p))).degreeOf ij := by
      simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
      refine (MvPolynomial.degreeOf_mul_le ij _ _).trans ?_
      have hC : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin n) (ZMod p)).degreeOf ij = 0 := by
        rw [← map_intCast (MvPolynomial.C : ZMod p →+* MvPolynomial (Fin n × Fin n) (ZMod p))]
        exact MvPolynomial.degreeOf_C _ _
      simp [hC]
    refine hsmul.trans ((MvPolynomial.degreeOf_prod_le ij _ _).trans ?_)
    rw [Finset.sum_eq_single ij.1]
    · by_cases heq : (ij.1, σ ij.1) = ij
      · rw [heq]; exact (MvPolynomial.degreeOf_X_self ij).le
      · rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm heq)]; exact Nat.zero_le 1
    · intro i _ hi
      exact MvPolynomial.degreeOf_X_of_ne fun h => hi (congrArg Prod.fst h).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  calc (p - 1) * (Matrix.det (Matrix.of fun i j => MvPolynomial.X (i, j) :
          Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) (ZMod p)))).degreeOf ij
      ≤ (p - 1) * 1 := Nat.mul_le_mul_left _ hdet
    _ = p - 1 := mul_one _

private lemma glynnLHS_eq_glynnRHS {n p : ℕ} [Fact p.Prime] :
    glynnLHS n p = glynnRHS n p := by
  have hp : p.Prime := Fact.out
  have hlt : p - 1 < p := Nat.sub_lt hp.pos Nat.one_pos
  have hsub : glynnLHS n p - glynnRHS n p = 0 := by
    apply mvPoly_eq_zero_of_eval_eq_zero
    · intro ij
      refine lt_of_le_of_lt (MvPolynomial.degreeOf_sub_le ij _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (degreeOf_glynnLHS_le ij) hlt
      · exact lt_of_le_of_lt (degreeOf_glynnRHS_le ij) hlt
    · intro a
      rw [map_sub, sub_eq_zero]
      let A : Matrix (Fin n) (Fin n) (ZMod p) := Matrix.of fun i j => a (i, j)
      have hLHS : MvPolynomial.eval a (glynnLHS n p) =
          ((∏ i : Fin n, ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ (p - 1)).coeff
            (dMax n p) := by
        have h1 : MvPolynomial.eval a (glynnLHS n p) =
            (MvPolynomial.map (MvPolynomial.eval a) (rowProdPoly n p)).coeff (dMax n p) := by
          simp [glynnLHS, MvPolynomial.coeff_map]
        rw [h1]
        congr 1
        simp [rowProdPoly, A, map_prod, map_pow, map_sum, Finset.prod_pow]
      have hRHS : MvPolynomial.eval a (glynnRHS n p) = A.det ^ (p - 1) := by
        simp only [glynnRHS, map_pow, RingHom.map_det]
        congr 2
        ext i j
        simp [A]
      rw [hLHS, hRHS]
      exact coeff_rowProd_pow_eq_det_pow A
  exact sub_eq_zero.mp hsub

/-! #### 5. Extracting the multilinear coefficient when `n = p - 1` -/

private noncomputable def dAll (n : ℕ) : (Fin n × Fin n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)

private lemma coeff_dAll_glynnLHS {p : ℕ} [Fact p.Prime] :
    (glynnLHS (p - 1) p).coeff (dAll (p - 1)) = 1 := by
  classical
  have hp : p.Prime := Fact.out
  set n := p - 1
  have hexp : rowProdPoly n p =
      ∑ F : Fin n → Fin n → Fin n,
        MvPolynomial.C (MvPolynomial.monomial (∑ i : Fin n, ∑ k : Fin n, Finsupp.single (i, F i k) 1) 1) *
        MvPolynomial.monomial (∑ i : Fin n, ∑ k : Fin n, Finsupp.single (F i k) 1) 1 := by
    unfold rowProdPoly
    have hpow : ∀ i : Fin n,
        (∑ j : Fin n, MvPolynomial.C (MvPolynomial.X (i, j)) * MvPolynomial.X j :
          MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) (ZMod p))) ^ (p - 1) =
        ∑ f : Fin n → Fin n,
          ∏ k : Fin n, (MvPolynomial.C (MvPolynomial.X (i, f k)) * MvPolynomial.X (f k)) := by
      intro i
      rw [pow_eq_prod_fin]
      exact Fintype.prod_sum fun (_ : Fin n) (j : Fin n) =>
        (MvPolynomial.C (MvPolynomial.X (i, j)) * MvPolynomial.X j :
          MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) (ZMod p)))
    simp_rw [hpow]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    simp_rw [Finset.prod_mul_distrib, ← map_prod]
    congr 1
    · congr 1
      rw [MvPolynomial.monomial_sum_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [MvPolynomial.monomial_sum_one]
      rfl
    · rw [MvPolynomial.monomial_sum_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [MvPolynomial.monomial_sum_one]
      rfl
  rw [glynnLHS, hexp, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ F : Fin n → Fin n → Fin n,
      ((MvPolynomial.C (MvPolynomial.monomial (∑ i : Fin n, ∑ k : Fin n, Finsupp.single (i, F i k) 1) (1 : ZMod p)) *
        MvPolynomial.monomial (∑ i : Fin n, ∑ k : Fin n, Finsupp.single (F i k) 1) 1).coeff
          (dMax n p)).coeff (dAll n) =
        if ∀ i, Function.Bijective (F i) then (1 : ZMod p) else 0 := by
    intro F
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    split_ifs with h1 h2 h2
    · rw [mul_one, MvPolynomial.coeff_monomial]
      have heq_all : ∑ i : Fin n, ∑ k : Fin n, Finsupp.single (i, F i k) 1 = dAll n := by
        ext ⟨i, j⟩
        simp only [dAll, Finsupp.equivFunOnFinite, Equiv.coe_fn_symm_mk,
          finsupp_finset_sum_apply, Finsupp.single_apply, Prod.mk.injEq]
        rw [Finset.sum_eq_single i]
        · have hcard : (Finset.univ.filter fun k : Fin n => F i k = j).card = 1 := by
            obtain ⟨k₀, hk₀⟩ := (h2 i).2 j
            rw [Finset.card_eq_one]
            refine ⟨k₀, Finset.ext fun k => ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun hk => (h2 i).1 (hk.trans hk₀.symm), fun hk => hk ▸ hk₀⟩
          simpa [Finset.sum_boole] using hcard
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [hi']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp [heq_all]
    · rw [mul_one, MvPolynomial.coeff_monomial]
      have hne_all : ∑ i : Fin n, ∑ k : Fin n, Finsupp.single (i, F i k) 1 ≠ dAll n := by
        intro heq
        apply h2
        intro i
        refine Finite.surjective_iff_bijective.mp fun j => ?_
        have hval := congrArg (fun d : (Fin n × Fin n) →₀ ℕ => d (i, j)) heq
        simp only [dAll, Finsupp.equivFunOnFinite, Equiv.coe_fn_symm_mk,
          finsupp_finset_sum_apply, Finsupp.single_apply, Prod.mk.injEq] at hval
        rw [Finset.sum_eq_single i] at hval
        · simp only [true_and, Finset.sum_boole, Nat.cast_id] at hval
          have hcard_eq : (Finset.univ.filter fun k : Fin n => F i k = j).card = 1 := hval
          have hpos : 0 < (Finset.univ.filter fun k : Fin n => F i k = j).card := by omega
          obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
          exact ⟨k, (Finset.mem_filter.mp hk).2⟩
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [hi']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp [hne_all]
    · exfalso
      apply h1
      ext j
      simp only [dMax, Finsupp.equivFunOnFinite, Equiv.coe_fn_symm_mk,
        finsupp_finset_sum_apply, Finsupp.single_apply]
      have hrow : ∀ i : Fin n, ∑ k : Fin n, (if F i k = j then 1 else 0) = 1 := by
        intro i
        obtain ⟨k₀, hk₀⟩ := (h2 i).2 j
        rw [Finset.sum_eq_single k₀]
        · simp [hk₀]
        · intro k _ hk
          have hne : F i k ≠ j := fun h => hk ((h2 i).1 (h.trans hk₀.symm))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp [hrow, n]
    · simp
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter fun F : Fin n → Fin n → Fin n => ∀ i, Function.Bijective (F i)).card =
      (Nat.factorial n) ^ n := by
    rw [← Fintype.card_subtype]
    let e : {F : Fin n → Fin n → Fin n // ∀ i, Function.Bijective (F i)} ≃ (Fin n → Equiv.Perm (Fin n)) :=
      { toFun := fun ⟨F, hF⟩ i => Equiv.ofBijective (F i) (hF i)
        invFun := fun σ => ⟨fun i => σ i, fun i => (σ i).bijective⟩
        left_inv := fun ⟨F, _⟩ => rfl
        right_inv := fun σ => by ext i j; rfl }
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
  rw [hcard, Nat.cast_pow, ZMod.wilsons_lemma p]
  rcases hp.eq_two_or_odd' with rfl | hodd
  · change (-1 : ZMod 2) ^ 1 = 1
    rw [pow_one]
    rfl
  · have heven : Even (p - 1) := by
      rcases hodd with ⟨m, rfl⟩
      exact ⟨m, by omega⟩
    exact heven.neg_one_pow

/-- Embed a single permutation `τ` on `Fin n` into `Equiv.Perm (Fin n × Fin n)` acting on row `i`. -/
private def embedRow {n : ℕ} (i : Fin n) (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n × Fin n) where
  toFun p := if p.1 = i then (p.1, τ p.2) else p
  invFun p := if p.1 = i then (p.1, τ.symm p.2) else p
  left_inv p := by rcases p with ⟨a, b⟩; by_cases h : a = i <;> simp [h]
  right_inv p := by rcases p with ⟨a, b⟩; by_cases h : a = i <;> simp [h]

private lemma embedRow_mul {n : ℕ} (i : Fin n) (τ₁ τ₂ : Equiv.Perm (Fin n)) :
    embedRow i (τ₁ * τ₂) = embedRow i τ₁ * embedRow i τ₂ := by
  ext ⟨a, b⟩ <;> by_cases h : a = i <;> simp [embedRow, h, Equiv.Perm.mul_apply]

private lemma embedRow_one {n : ℕ} (i : Fin n) : embedRow i 1 = 1 := by
  ext ⟨a, b⟩ <;> by_cases h : a = i <;> simp [embedRow, h]

private lemma embedRow_swap {n : ℕ} (i a b : Fin n) :
    embedRow i (Equiv.swap a b) = Equiv.swap (i, a) (i, b) := by
  apply Equiv.ext
  rintro ⟨x, y⟩
  by_cases hx : x = i
  · subst hx
    by_cases hy1 : y = a
    · subst hy1; simp [embedRow, Equiv.swap_apply_left]
    · by_cases hy2 : y = b
      · subst hy2; simp [embedRow, Equiv.swap_apply_right]
      · have h1 : (x, y) ≠ (x, a) := fun h => hy1 (congrArg Prod.snd h)
        have h2 : (x, y) ≠ (x, b) := fun h => hy2 (congrArg Prod.snd h)
        simp [embedRow, Equiv.swap_apply_of_ne_of_ne hy1 hy2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · have h1 : (x, y) ≠ (i, a) := fun h => hx (congrArg Prod.fst h)
    have h2 : (x, y) ≠ (i, b) := fun h => hx (congrArg Prod.fst h)
    simp [embedRow, hx, Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma sign_embedRow {n : ℕ} (i : Fin n) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (embedRow i τ) = Equiv.Perm.sign τ := by
  refine Equiv.Perm.swap_induction_on τ ?_ ?_
  · rw [embedRow_one, map_one, map_one]
  · intro f x y hxy ih
    rw [embedRow_mul, map_mul, map_mul, ih, embedRow_swap]
    have hne : (i, x) ≠ (i, y) := fun h => hxy (congrArg Prod.snd h)
    rw [Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap hne]

private def fiberPerm {n : ℕ} (s : Finset (Fin n)) (σ : Fin n → Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n × Fin n) where
  toFun p := if p.1 ∈ s then (p.1, σ p.1 p.2) else p
  invFun p := if p.1 ∈ s then (p.1, (σ p.1).symm p.2) else p
  left_inv p := by rcases p with ⟨a, b⟩; by_cases h : a ∈ s <;> simp [h]
  right_inv p := by rcases p with ⟨a, b⟩; by_cases h : a ∈ s <;> simp [h]

private lemma sign_fiberPerm {n : ℕ} (s : Finset (Fin n)) (σ : Fin n → Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (fiberPerm s σ) = ∏ i ∈ s, Equiv.Perm.sign (σ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : fiberPerm (∅ : Finset (Fin n)) σ = 1 := by
      ext ⟨a, b⟩ <;> simp [fiberPerm]
    rw [h1, map_one, Finset.prod_empty]
  | insert a s ha ih =>
    have hmul : fiberPerm (insert a s) σ = embedRow a (σ a) * fiberPerm s σ := by
      apply Equiv.ext
      rintro ⟨x, y⟩
      by_cases hxa : x = a
      · subst hxa; simp [fiberPerm, embedRow, ha, Equiv.Perm.mul_apply]
      · by_cases hxs : x ∈ s <;> simp [fiberPerm, embedRow, hxa, hxs, Equiv.Perm.mul_apply]
    rw [hmul, map_mul, sign_embedRow, ih, Finset.prod_insert ha]

/-- The `k`-th symbol permutation of a Latin square `L`: maps row `i` to the unique column `j`
where `L.mat i j = k`. -/
private noncomputable def symPerm {n : ℕ} (L : LatinSquare n) (k : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => (rowPerm L i).symm k) <| by
    refine Finite.injective_iff_bijective.mp fun i₁ i₂ h => ?_
    have h1 : L.mat i₁ ((rowPerm L i₁).symm k) = k := (rowPerm L i₁).apply_symm_apply k
    have h2 : L.mat i₂ ((rowPerm L i₂).symm k) = k := (rowPerm L i₂).apply_symm_apply k
    rw [← h] at h2
    exact L.col_injective ((rowPerm L i₁).symm k) (h1.trans h2.symm)

/-- Triple-sign identity for Latin squares:
`∏ k, sign (symPerm L k) = sign (prodComm) * sign L`. -/
private lemma prod_sign_symPerm {n : ℕ} (L : LatinSquare n) :
    (∏ k : Fin n, Equiv.Perm.sign (symPerm L k)) =
      Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) * EvenOddLatinSquares.sign L := by
  let Φ₁ : Equiv.Perm (Fin n × Fin n) := fiberPerm Finset.univ (rowPerm L)
  let Φ₂' : Equiv.Perm (Fin n × Fin n) := fiberPerm Finset.univ (colPerm L)
  let c : Equiv.Perm (Fin n × Fin n) := Equiv.prodComm (Fin n) (Fin n)
  let Φ₂ : Equiv.Perm (Fin n × Fin n) := c * Φ₂' * c⁻¹
  let Φ₃ : Equiv.Perm (Fin n × Fin n) := fiberPerm Finset.univ (symPerm L)
  have hcomp : Φ₂ * Φ₁⁻¹ * c = Φ₃ := by
    apply Equiv.ext
    rintro ⟨k, i⟩
    simp only [Φ₁, Φ₂, Φ₂', Φ₃, c, fiberPerm, Equiv.Perm.mul_apply, Equiv.prodComm_apply,
      Equiv.Perm.inv_def, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Finset.mem_univ, ↓reduceIte,
      Prod.swap_prod_mk]
    apply Prod.ext
    · change L.mat i ((rowPerm L i).symm k) = k
      exact (rowPerm L i).apply_symm_apply k
    · rfl
  have hsign := congrArg Equiv.Perm.sign hcomp
  rw [map_mul, map_mul, map_inv] at hsign
  have hΦ₁ : Equiv.Perm.sign Φ₁ = ∏ i : Fin n, Equiv.Perm.sign (rowPerm L i) :=
    sign_fiberPerm Finset.univ (rowPerm L)
  have hΦ₂ : Equiv.Perm.sign Φ₂ = ∏ j : Fin n, Equiv.Perm.sign (colPerm L j) := by
    simp only [Φ₂, map_mul, map_inv, mul_inv_cancel_comm]
    exact sign_fiberPerm Finset.univ (colPerm L)
  have hΦ₃ : Equiv.Perm.sign Φ₃ = ∏ k : Fin n, Equiv.Perm.sign (symPerm L k) :=
    sign_fiberPerm Finset.univ (symPerm L)
  rw [hΦ₁, hΦ₂, hΦ₃] at hsign
  rw [← hsign, EvenOddLatinSquares.sign]
  have hinv : (∏ i : Fin n, Equiv.Perm.sign (rowPerm L i))⁻¹ =
      ∏ i : Fin n, Equiv.Perm.sign (rowPerm L i) := Int.units_inv_eq_self _
  rw [hinv]
  ac_rfl

private lemma coeff_dAll_glynnRHS {p : ℕ} [Fact p.Prime] :
    (glynnRHS (p - 1) p).coeff (dAll (p - 1)) =
      ((Equiv.Perm.sign (Equiv.prodComm (Fin (p - 1)) (Fin (p - 1))) : ℤ) : ZMod p) *
        ((numEven (p - 1) : ZMod p) - (numOdd (p - 1) : ZMod p)) := by
  classical
  set n := p - 1
  have hexp : glynnRHS n p =
      ∑ s : Fin n → Equiv.Perm (Fin n),
        ((∏ k : Fin n, (Equiv.Perm.sign (s k) : ℤ)) : ZMod p) •
        MvPolynomial.monomial (∑ k : Fin n, ∑ i : Fin n, Finsupp.single (i, s k i) 1) (1 : ZMod p) := by
    unfold glynnRHS
    rw [← Matrix.det_transpose, Matrix.det_apply, pow_eq_prod_fin]
    rw [Fintype.prod_sum fun (_ : Fin n) (σ : Equiv.Perm (Fin n)) =>
      Equiv.Perm.sign σ • ∏ i : Fin n,
        ((Matrix.of fun i j => MvPolynomial.X (i, j) :
          Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) (ZMod p))).transpose (σ i) i)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsmul : ∀ k : Fin n,
        Equiv.Perm.sign (s k) •
          ∏ i : Fin n, ((Matrix.of fun i j => MvPolynomial.X (i, j) :
            Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) (ZMod p))).transpose (s k i) i) =
        MvPolynomial.C ((Equiv.Perm.sign (s k) : ℤ) : ZMod p) *
          ∏ i : Fin n, (MvPolynomial.X (i, s k i) : MvPolynomial (Fin n × Fin n) (ZMod p)) := by
      intro k
      simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul, map_intCast]
    simp_rw [hsmul, Finset.prod_mul_distrib, ← map_prod, ← Int.cast_prod]
    rw [← MvPolynomial.smul_eq_C_mul]
    congr 1
    simp only [MvPolynomial.X, MvPolynomial.monomial_sum_one]
  rw [hexp, MvPolynomial.coeff_sum]
  have hterm : ∀ s : Fin n → Equiv.Perm (Fin n),
      (((∏ k : Fin n, (Equiv.Perm.sign (s k) : ℤ)) : ZMod p) •
        MvPolynomial.monomial (∑ k : Fin n, ∑ i : Fin n, Finsupp.single (i, s k i) 1) (1 : ZMod p)).coeff
          (dAll n) =
        if ∀ i, Function.Injective (fun k => s k i) then
          ((∏ k : Fin n, (Equiv.Perm.sign (s k) : ℤ)) : ZMod p)
        else 0 := by
    intro s
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    split_ifs with h1 h2 h2
    · simp
    · exfalso
      apply h2
      intro i
      refine (Finite.surjective_iff_bijective.mp fun j => ?_).1
      have hval := congrArg (fun d : (Fin n × Fin n) →₀ ℕ => d (i, j)) h1
      simp only [dAll, Finsupp.equivFunOnFinite, Equiv.coe_fn_symm_mk,
        finsupp_finset_sum_apply, Finsupp.single_apply, Prod.mk.injEq] at hval
      have hrow : ∀ k : Fin n, ∑ i' : Fin n, (if i' = i ∧ s k i' = j then 1 else 0) =
          if s k i = j then 1 else 0 := by
        intro k
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'; simp [hi']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hrow, Finset.sum_boole, Nat.cast_id] at hval
      have hcard_eq : (Finset.univ.filter fun k : Fin n => s k i = j).card = 1 := hval
      have hpos : 0 < (Finset.univ.filter fun k : Fin n => s k i = j).card := by omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      exact ⟨k, (Finset.mem_filter.mp hk).2⟩
    · exfalso
      apply h1
      ext ⟨i, j⟩
      simp only [dAll, Finsupp.equivFunOnFinite, Equiv.coe_fn_symm_mk,
        finsupp_finset_sum_apply, Finsupp.single_apply, Prod.mk.injEq]
      have hrow : ∀ k : Fin n, ∑ i' : Fin n, (if i' = i ∧ s k i' = j then 1 else 0) =
          if s k i = j then 1 else 0 := by
        intro k
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'; simp [hi']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hrow]
      have hbij := Finite.injective_iff_bijective.mp (h2 i)
      obtain ⟨k₀, hk₀⟩ := hbij.2 j
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hk
        have hne : s k i ≠ j := fun h => hk (hbij.1 (h.trans hk₀.symm))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  let eLS : LatinSquare n ≃ {s : Fin n → Equiv.Perm (Fin n) // ∀ i, Function.Injective (fun k => s k i)} :=
    { toFun := fun L => ⟨symPerm L, fun i k₁ k₂ h => by
        have h1 : L.mat i (symPerm L k₁ i) = k₁ := (rowPerm L i).apply_symm_apply k₁
        have h2 : L.mat i (symPerm L k₂ i) = k₂ := (rowPerm L i).apply_symm_apply k₂
        have h' : symPerm L k₁ i = symPerm L k₂ i := h
        rw [← h1, ← h2, h']⟩
      invFun := fun ⟨s, hs⟩ =>
        { mat := Matrix.of fun i j =>
            (Equiv.ofBijective (fun k => s k i) (Finite.injective_iff_bijective.mp (hs i))).symm j
          row_injective := fun i j₁ j₂ h =>
            (Equiv.ofBijective (fun k => s k i) (Finite.injective_iff_bijective.mp (hs i))).symm.injective h
          col_injective := fun j i₁ i₂ h => by
            set k := (Equiv.ofBijective (fun k => s k i₁)
              (Finite.injective_iff_bijective.mp (hs i₁))).symm j
            have h1 : s k i₁ = j :=
              (Equiv.ofBijective (fun k => s k i₁)
                (Finite.injective_iff_bijective.mp (hs i₁))).apply_symm_apply j
            have h2 : s k i₂ = j := by
              have h' : k = (Equiv.ofBijective (fun k => s k i₂)
                (Finite.injective_iff_bijective.mp (hs i₂))).symm j := h
              rw [h']
              exact (Equiv.ofBijective (fun k => s k i₂)
                (Finite.injective_iff_bijective.mp (hs i₂))).apply_symm_apply j
            exact (s k).injective (h1.trans h2.symm) }
      left_inv := fun L => by
        dsimp only
        cases L with
        | mk mat hrow hcol =>
          congr 1
          funext i j
          simp only [Matrix.of_apply]
          apply (Equiv.ofBijective (fun k => symPerm ⟨mat, hrow, hcol⟩ k i) _).injective
          rw [Equiv.apply_symm_apply]
          exact ((rowPerm ⟨mat, hrow, hcol⟩ i).symm_apply_apply j).symm
      right_inv := fun ⟨s, hs⟩ => by
        apply Subtype.ext
        funext k
        apply Equiv.ext
        intro i
        change (rowPerm _ i).symm k = s k i
        apply (rowPerm _ i).injective
        rw [Equiv.apply_symm_apply]
        symm
        exact (Equiv.ofBijective (fun k' => s k' i)
          (Finite.injective_iff_bijective.mp (hs i))).symm_apply_apply k }
  let : Fintype (LatinSquare n) := Fintype.ofEquiv _ eLS.symm
  have hsum_ls :
      ∑ s ∈ Finset.univ.filter (fun s : Fin n → Equiv.Perm (Fin n) =>
          ∀ i, Function.Injective (fun k => s k i)),
        ((∏ k : Fin n, (Equiv.Perm.sign (s k) : ℤ)) : ZMod p) =
      ∑ L : LatinSquare n, ((∏ k : Fin n, (Equiv.Perm.sign (symPerm L k) : ℤ)) : ZMod p) := by
    rw [← Finset.sum_coe_sort]
    have hsub : ∑ s : {s : Fin n → Equiv.Perm (Fin n) //
          s ∈ Finset.univ.filter (fun s : Fin n → Equiv.Perm (Fin n) =>
            ∀ i, Function.Injective (fun k => s k i))},
          ((∏ k : Fin n, (Equiv.Perm.sign (s.1 k) : ℤ)) : ZMod p) =
        ∑ s : {s : Fin n → Equiv.Perm (Fin n) // ∀ i, Function.Injective (fun k => s k i)},
          ((∏ k : Fin n, (Equiv.Perm.sign (s.1 k) : ℤ)) : ZMod p) :=
      Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp) _ _ (fun _ => rfl)
    rw [hsub]
    exact (Fintype.sum_equiv eLS _ _ (fun _ => rfl)).symm
  rw [hsum_ls]
  have hsign_conv : ∀ L : LatinSquare n,
      ((∏ k : Fin n, (Equiv.Perm.sign (symPerm L k) : ℤ)) : ZMod p) =
      ((Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) : ℤ) : ZMod p) *
        ((EvenOddLatinSquares.sign L : ℤ) : ZMod p) := by
    intro L
    have h1 : (∏ k : Fin n, ((Equiv.Perm.sign (symPerm L k) : ℤ) : ZMod p)) =
        (((∏ k : Fin n, Equiv.Perm.sign (symPerm L k) : ℤˣ) : ℤ) : ZMod p) := by
      rw [← Int.cast_prod]
      congr 1
      exact (map_prod (Units.coeHom ℤ) (fun k => Equiv.Perm.sign (symPerm L k)) Finset.univ).symm
    rw [h1, prod_sign_symPerm L, Units.val_mul, Int.cast_mul]
  simp_rw [hsign_conv, ← Finset.mul_sum]
  congr 1
  have hsplit : ∑ L : LatinSquare n, ((EvenOddLatinSquares.sign L : ℤ) : ZMod p) =
      ((Finset.univ.filter fun L : LatinSquare n => EvenOddLatinSquares.sign L = 1).card : ZMod p) -
      ((Finset.univ.filter fun L : LatinSquare n => EvenOddLatinSquares.sign L = -1).card : ZMod p) := by
    rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun L _ => ?_
    rcases Int.units_eq_one_or (EvenOddLatinSquares.sign L) with h1 | hm1
    · rw [h1]; simp
    · rw [hm1]; simp
  rw [hsplit]
  have heven : (Finset.univ.filter fun L : LatinSquare n => EvenOddLatinSquares.sign L = 1).card =
      numEven n := by
    rw [numEven, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hodd : (Finset.univ.filter fun L : LatinSquare n => EvenOddLatinSquares.sign L = -1).card =
      numOdd n := by
    rw [numOdd, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [heven, hodd]

end PrimeSubOne

/-- For a prime $p$, the numbers of even and odd latin squares of order $p - 1$ differ [Gl10]. This
is the fact behind `RotaBasisConjecture.rota_basis_conjecture.variants.prime_sub_one`. -/
theorem alon_tarsi.variants.prime_sub_one (p : ℕ) (hp : p.Prime) :
    numEven (p - 1) ≠ numOdd (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  intro heq
  have h1 : (glynnLHS (p - 1) p).coeff (dAll (p - 1)) = (glynnRHS (p - 1) p).coeff (dAll (p - 1)) :=
    congrArg (fun P => P.coeff (dAll (p - 1))) (glynnLHS_eq_glynnRHS (n := p - 1) (p := p))
  rw [coeff_dAll_glynnLHS, coeff_dAll_glynnRHS, heq, sub_self, mul_zero] at h1
  exact one_ne_zero h1

end EvenOddLatinSquares
