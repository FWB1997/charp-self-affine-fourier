module

public import CharpSumProduct.SupercriticalParseval

/-!
# Function-Field Rational Approximation Counting (Theorem 4(a)) and `L²` DEL Normality (Corollary 3)

This module proves unconditionally (with ZERO external axioms, depending strictly on
`{propext, Classical.choice, Quot.sound}`):

1. **`d`-Dimensional Residue Character & DFT on `(TruncPoly F m)^d`**:
   * `vecChar`, `vecDFT`, `vecChar_orthogonality`.
   * `vecDFT_parseval_pair_complex` and `vecDFT_parseval_pair`: exact finite Plancherel /
     Parseval inner-product identities on `(TruncPoly F m)^d`.

2. **Exact Zero-Tail Indicator Harmonic Analysis**:
   * `lowDegSet`, `ratSet`, `ratInd`, `dualSubspace`, `freqScale`, `dualBall`, `dualShell`.
   * `ratSet_indicator_dft`: exact evaluation of `vecDFT (ratInd F Q h) ξ`.
   * `zero_tail_low_freq_vanish`: identical vanishing of `vecDFT (ratInd F Q h) ξ` on all
     nonzero frequencies with `1 ≤ freqScale ξ ≤ h`.
   * `zero_tail_dual_ball_card` and `zero_tail_dual_shell_card`: exact ball count
     `|F|^(d * (r - h))` and shell upper bound for `h < r ≤ m`.

3. **Theorem 4(a) — Function-Field Quantitative Rational Approximation Counting**:
   * `theorem4a_single_denom_shell_bound` and `theorem4a_single_denom_counting`:
     for any probability measure `μ` on `(TruncPoly F m)^d` with polynomial Fourier decay
     `‖μ̂(ξ)‖ ≤ C_F |F|^{-δ r}` (`0 < δ < d`), exact quantitative counting error bound
     `|μ(ratSet Q h) - |F|^{-d(m-h)}| ≤ (C_F / (1 - |F|^{-(d-δ)})) |F|^{-δ m}` for every unit `Q`.
   * `theorem4a_function_field_rational_counting` and
     `theorem4a_function_field_rational_counting_family`: summed bounds over any finite family
     `S_Q` of unit denominators (and when `S_Q.card ≤ |F|^h`).
   * `theorem4a_relative_error_vanishes` and `theorem4a_family_relative_error_vanishes`:
     exact supercritical threshold `m ≤ (d / (d - δ) - ε) * h` breaking the trivial scale `m = h`.

4. **Corollary 3 — Joint `t`-adic Shift Normality `L²` Davenport–Erdős–LeVeque Criterion**:
   * `cor3_del_l2_mean_square_bound`: general finite-sum `L²` second-moment bound
     `∑ x, μ x * ‖(1 / N) ∑_{n < N} f n x‖² ≤ (1 / N) * (1 + 2 C ρ / (1 - ρ))`.
   * `cor3_del_l2_squares_bound` and `cor3_del_vecChar_mean_square_bound`: specialization to
     squares `N = (k + 1)^2` and to `vecChar` character sequences on `(TruncPoly F m)^d`.
-/

@[expose] public section

open scoped BigOperators
open Finset
open CharpSumProduct (TruncPoly residueChar residueChar_apply residueChar_nondegenerate)

namespace CharpSelfAffine

/-! ## Section 1: `d`-Dimensional Residue Character & DFT on `(TruncPoly F m)^d` -/

section VecDFT

/-- `d`-dimensional canonical residue additive character on `(TruncPoly F m)^d`:
`vecChar ξ x = residueChar (∑ i, ξ i * x i)`. -/
noncomputable def vecChar
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) {d : ℕ}
    (ξ x : Fin d → TruncPoly F m) : ℂ :=
  residueChar F m hm (∑ i : Fin d, ξ i * x i)

/-- `d`-dimensional discrete Fourier transform on `(TruncPoly F m)^d`. -/
noncomputable def vecDFT
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) {d : ℕ}
    (f : (Fin d → TruncPoly F m) → ℂ) (ξ : Fin d → TruncPoly F m) : ℂ :=
  ∑ x : Fin d → TruncPoly F m, f x * vecChar F m hm ξ x

private lemma addChar_map_sum {A : Type*} [AddCommMonoid A] {ι : Type*}
    (ψ : AddChar A ℂ) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma vecChar_eq_prod
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) {d : ℕ}
    (ξ x : Fin d → TruncPoly F m) :
    vecChar F m hm ξ x = ∏ i : Fin d, residueChar F m hm (ξ i * x i) := by
  unfold vecChar
  exact addChar_map_sum (residueChar F m hm) Finset.univ (fun i => ξ i * x i)

lemma vecChar_comm
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) {d : ℕ}
    (ξ x : Fin d → TruncPoly F m) :
    vecChar F m hm ξ x = vecChar F m hm x ξ := by
  unfold vecChar
  congr 1
  refine Finset.sum_congr rfl fun i _ => mul_comm (ξ i) (x i)

@[simp] lemma vecChar_zero_left
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) {d : ℕ}
    (x : Fin d → TruncPoly F m) :
    vecChar F m hm 0 x = 1 := by
  simp [vecChar]

@[simp] lemma vecChar_zero_right
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) {d : ℕ}
    (ξ : Fin d → TruncPoly F m) :
    vecChar F m hm ξ 0 = 1 := by
  simp [vecChar]

lemma vecChar_norm
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) {d : ℕ}
    (ξ x : Fin d → TruncPoly F m) :
    ‖vecChar F m hm ξ x‖ = 1 :=
  (residueChar_nondegenerate F m hm).1 _

lemma vecChar_add_left
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) {d : ℕ}
    (ξ η x : Fin d → TruncPoly F m) :
    vecChar F m hm (ξ + η) x = vecChar F m hm ξ x * vecChar F m hm η x := by
  unfold vecChar
  rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [add_mul]

lemma vecChar_add_right
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) {d : ℕ}
    (ξ x y : Fin d → TruncPoly F m) :
    vecChar F m hm ξ (x + y) = vecChar F m hm ξ x * vecChar F m hm ξ y := by
  rw [vecChar_comm, vecChar_add_left, vecChar_comm F m hm x ξ, vecChar_comm F m hm y ξ]

lemma vecChar_neg_left
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) {d : ℕ}
    (ξ x : Fin d → TruncPoly F m) :
    vecChar F m hm (-ξ) x = vecChar F m hm ξ (-x) := by
  unfold vecChar
  congr 1
  refine Finset.sum_congr rfl fun i _ => by simp

lemma star_vecChar
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) {d : ℕ}
    (ξ x : Fin d → TruncPoly F m) :
    starRingEnd ℂ (vecChar F m hm ξ x) = vecChar F m hm (-ξ) x := by
  unfold vecChar
  rw [CharpSumProduct.FiniteRingHarmonic.star_addChar_eq_neg (residueChar_nondegenerate F m hm).1]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp

lemma vecChar_sub_left
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) {d : ℕ}
    (ξ η x : Fin d → TruncPoly F m) :
    vecChar F m hm (ξ - η) x = vecChar F m hm ξ x * starRingEnd ℂ (vecChar F m hm η x) := by
  rw [sub_eq_add_neg, vecChar_add_left, star_vecChar]

/-- Exact orthogonality of `vecChar` on `(TruncPoly F m)^d`. -/
theorem vecChar_orthogonality
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) {d : ℕ}
    (ξ : Fin d → TruncPoly F m) :
    ∑ x : Fin d → TruncPoly F m, vecChar F m hm ξ x =
      if ξ = 0 then ((Fintype.card F ^ (d * m) : ℕ) : ℂ) else 0 := by
  have hprod :
      (∑ x : Fin d → TruncPoly F m, vecChar F m hm ξ x) =
        ∏ i : Fin d, ∑ y : TruncPoly F m, residueChar F m hm (ξ i * y) := by
    simp_rw [vecChar_eq_prod]
    exact (Fintype.prod_sum (fun i y => residueChar F m hm (ξ i * y))).symm
  rw [hprod]
  have horth := (residueChar_nondegenerate F m hm).2
  simp_rw [horth]
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [Pi.zero_apply, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [TruncPoly.card_truncPoly]
    push_cast
    rw [← pow_mul, mul_comm]
  · simp only [hξ, ↓reduceIte]
    have hex : ∃ i : Fin d, ξ i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hξ (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Exact finite Plancherel / Parseval inner-product identity for arbitrary complex functions
on `(TruncPoly F m)^d`. -/
theorem vecDFT_parseval_pair_complex
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) {d : ℕ}
    (f g : (Fin d → TruncPoly F m) → ℂ) :
    ((Fintype.card F ^ (d * m) : ℕ) : ℂ) * ∑ x : Fin d → TruncPoly F m, f x * g x =
      ∑ ξ : Fin d → TruncPoly F m, vecDFT F m hm f ξ * vecDFT F m hm g (-ξ) := by
  have hexpand :
      (∑ ξ : Fin d → TruncPoly F m, vecDFT F m hm f ξ * vecDFT F m hm g (-ξ)) =
        ∑ x : Fin d → TruncPoly F m, ∑ y : Fin d → TruncPoly F m,
          (f x * g y) * ∑ ξ : Fin d → TruncPoly F m, vecChar F m hm (x - y) ξ := by
    have h1 :
        (∑ ξ : Fin d → TruncPoly F m, vecDFT F m hm f ξ * vecDFT F m hm g (-ξ)) =
          ∑ ξ : Fin d → TruncPoly F m, ∑ x : Fin d → TruncPoly F m, ∑ y : Fin d → TruncPoly F m,
            (f x * g y) * vecChar F m hm (x - y) ξ := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      simp only [vecDFT]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hchar :
          vecChar F m hm ξ x * vecChar F m hm (-ξ) y = vecChar F m hm (x - y) ξ := by
        rw [vecChar_neg_left, ← vecChar_add_right, ← sub_eq_add_neg, vecChar_comm]
      calc
        f x * vecChar F m hm ξ x * (g y * vecChar F m hm (-ξ) y)
            = (f x * g y) * (vecChar F m hm ξ x * vecChar F m hm (-ξ) y) := by ring
        _ = (f x * g y) * vecChar F m hm (x - y) ξ := by rw [hchar]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum]
  rw [hexpand]
  have hcollapse (x : Fin d → TruncPoly F m) :
      (∑ y : Fin d → TruncPoly F m,
          (f x * g y) * ∑ ξ : Fin d → TruncPoly F m, vecChar F m hm (x - y) ξ) =
        ((Fintype.card F ^ (d * m) : ℕ) : ℂ) * (f x * g x) := by
    simp_rw [vecChar_orthogonality F m hm, sub_eq_zero]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hcollapse, ← Finset.mul_sum]

/-- Exact finite Plancherel / Parseval inner-product identity for a real measure `μ` and a
complex test function `g` on `(TruncPoly F m)^d`. -/
theorem vecDFT_parseval_pair
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) {d : ℕ}
    (μ : (Fin d → TruncPoly F m) → ℝ) (g : (Fin d → TruncPoly F m) → ℂ) :
    ((Fintype.card F ^ (d * m) : ℕ) : ℂ) * ∑ x : Fin d → TruncPoly F m, (μ x : ℂ) * g x =
      ∑ ξ : Fin d → TruncPoly F m,
        vecDFT F m hm (fun x => (μ x : ℂ)) ξ * vecDFT F m hm g (-ξ) :=
  vecDFT_parseval_pair_complex F m hm (fun x => (μ x : ℂ)) g

end VecDFT

/-! ## Section 2: Exact Zero-Tail Indicator Harmonic Analysis -/

section ZeroTailHarmonic

/-- Polynomials in `TruncPoly F m` of degree `< h` (all coefficients at index `≥ h` vanish). -/
def lowDegSet (F : Type*) [Zero F] [Fintype F] [DecidableEq F] (m h : ℕ) :
    Finset (TruncPoly F m) :=
  Finset.univ.filter (fun P : TruncPoly F m => ∀ i : Fin m, h ≤ i.1 → P.coeff i = 0)

@[simp] lemma mem_lowDegSet {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {m h : ℕ}
    {P : TruncPoly F m} :
    P ∈ lowDegSet F m h ↔ ∀ i : Fin m, h ≤ i.1 → P.coeff i = 0 := by
  simp [lowDegSet]

lemma zero_mem_lowDegSet (F : Type*) [Zero F] [Fintype F] [DecidableEq F] (m h : ℕ) :
    (0 : TruncPoly F m) ∈ lowDegSet F m h := by
  simp [lowDegSet]

lemma neg_mem_lowDegSet {F : Type*} [AddGroup F] [Fintype F] [DecidableEq F] {m h : ℕ}
    {P : TruncPoly F m} (hP : P ∈ lowDegSet F m h) :
    -P ∈ lowDegSet F m h := by
  rw [mem_lowDegSet] at hP ⊢
  intro i hi
  simp [hP i hi]

/-- Explicit coordinate equivalence `{P ∈ lowDegSet F m h} ≃ (Fin h → F)` for `h ≤ m`. -/
def lowDegEquiv (F : Type*) [Zero F] [Fintype F] [DecidableEq F] {m h : ℕ} (hhm : h ≤ m) :
    {P : TruncPoly F m // P ∈ lowDegSet F m h} ≃ (Fin h → F) where
  toFun := fun P j => P.1.coeff ⟨j.1, lt_of_lt_of_le j.2 hhm⟩
  invFun := fun c =>
    ⟨⟨fun i => if hi : i.1 < h then c ⟨i.1, hi⟩ else 0⟩,
      mem_lowDegSet.mpr fun i hi => by simp [not_lt.mpr hi]⟩
  left_inv := fun ⟨P, hP⟩ => by
    apply Subtype.ext
    ext i
    by_cases hi : i.1 < h
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]
      exact (mem_lowDegSet.mp hP i (not_lt.mp hi)).symm
  right_inv := fun c => by
    funext j
    simp [j.2]

lemma card_lowDegSet (F : Type*) [Zero F] [Fintype F] [DecidableEq F] {m h : ℕ} (hhm : h ≤ m) :
    (lowDegSet F m h).card = Fintype.card F ^ h := by
  rw [← Fintype.card_coe, Fintype.card_congr (lowDegEquiv F hhm), Fintype.card_fun, Fintype.card_fin]

/-- Zero-tail rational approximation set for a fixed unit denominator `Q : (TruncPoly F m)ˣ`
and numerator degree bound `< h`: all `x ∈ (TruncPoly F m)^d` with `Q * x_j` of degree `< h`. -/
def ratSet (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] {m d : ℕ}
    (Q : (TruncPoly F m)ˣ) (h : ℕ) : Finset (Fin d → TruncPoly F m) :=
  Finset.univ.filter (fun x : Fin d → TruncPoly F m => ∀ j : Fin d, Q.val * x j ∈ lowDegSet F m h)

@[simp] lemma mem_ratSet {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m d : ℕ}
    {Q : (TruncPoly F m)ˣ} {h : ℕ} {x : Fin d → TruncPoly F m} :
    x ∈ ratSet F Q h ↔ ∀ j : Fin d, Q.val * x j ∈ lowDegSet F m h := by
  simp [ratSet]

/-- Complex indicator function of `ratSet F Q h`. -/
def ratInd (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] {m d : ℕ}
    (Q : (TruncPoly F m)ˣ) (h : ℕ) (x : Fin d → TruncPoly F m) : ℂ :=
  if x ∈ ratSet F Q h then 1 else 0

/-- Dual annihilator subspace of `ratSet F Q h` in frequency space `(TruncPoly F m)^d`:
all `ξ` such that `(Q⁻¹ * ξ_j)` has degree `< m - h` for every `j : Fin d`. -/
def dualSubspace (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] {m d : ℕ}
    (Q : (TruncPoly F m)ˣ) (h : ℕ) : Finset (Fin d → TruncPoly F m) :=
  Finset.univ.filter (fun ξ : Fin d → TruncPoly F m =>
    ∀ j : Fin d, (Q⁻¹ : (TruncPoly F m)ˣ).val * ξ j ∈ lowDegSet F m (m - h))

@[simp] lemma mem_dualSubspace {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m d : ℕ}
    {Q : (TruncPoly F m)ˣ} {h : ℕ} {ξ : Fin d → TruncPoly F m} :
    ξ ∈ dualSubspace F Q h ↔
      ∀ j : Fin d, (Q⁻¹ : (TruncPoly F m)ˣ).val * ξ j ∈ lowDegSet F m (m - h) := by
  simp [dualSubspace]

lemma zero_mem_dualSubspace (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] {m d : ℕ}
    (Q : (TruncPoly F m)ˣ) (h : ℕ) :
    (0 : Fin d → TruncPoly F m) ∈ dualSubspace F Q h := by
  simp [dualSubspace]

lemma neg_mem_dualSubspace_iff {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m d : ℕ}
    {Q : (TruncPoly F m)ˣ} {h : ℕ} {ξ : Fin d → TruncPoly F m} :
    -ξ ∈ dualSubspace F Q h ↔ ξ ∈ dualSubspace F Q h := by
  constructor
  · intro hneg
    rw [mem_dualSubspace] at hneg ⊢
    intro j
    have hj := neg_mem_lowDegSet (hneg j)
    simpa [mul_neg, neg_neg] using hj
  · intro hpos
    rw [mem_dualSubspace] at hpos ⊢
    intro j
    have hj := neg_mem_lowDegSet (hpos j)
    simpa [mul_neg] using hj

/-- Exact cardinality `|ratSet F Q h| = |F|^(d * h)` for `h ≤ m`. -/
theorem card_ratSet (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] {m h : ℕ} (d : ℕ)
    (hhm : h ≤ m) (Q : (TruncPoly F m)ˣ) :
    (ratSet (d := d) F Q h).card = Fintype.card F ^ (d * h) := by
  let e : {x : Fin d → TruncPoly F m // x ∈ ratSet F Q h} ≃
      (Fin d → {P : TruncPoly F m // P ∈ lowDegSet F m h}) :=
    { toFun := fun x j => ⟨Q.val * x.1 j, (mem_ratSet.mp x.2) j⟩
      invFun := fun P =>
        ⟨fun j => (Q⁻¹ : (TruncPoly F m)ˣ).val * (P j).1,
          mem_ratSet.mpr fun j => by
            have hmul : Q.val * ((Q⁻¹ : (TruncPoly F m)ˣ).val * (P j).1) = (P j).1 := by
              rw [← mul_assoc, Units.mul_inv, one_mul]
            rw [hmul]
            exact (P j).2⟩
      left_inv := fun ⟨x, _⟩ => by
        apply Subtype.ext
        funext j
        simp [← mul_assoc]
      right_inv := fun P => by
        funext j
        apply Subtype.ext
        simp [← mul_assoc] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
    card_lowDegSet F hhm, Fintype.card_fin, ← pow_mul, mul_comm]

/-- Trace additive character `a ↦ stdAddChar (Tr_{F/𝔽_p}(b * a))` on a finite field `F`. -/
private noncomputable def fieldTraceChar
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (b : F) : AddChar F ℂ :=
  (ZMod.stdAddChar (N := p)).compAddMonoidHom
    ((Algebra.trace (ZMod p) F).toAddMonoidHom.comp (AddMonoidHom.mulLeft b))

/-- Exact orthogonality of `fieldTraceChar`: sums to `|F|` if `b = 0` and `0` otherwise. -/
private lemma sum_fieldTraceChar
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (b : F) :
    ∑ a : F, fieldTraceChar F b a = if b = 0 then (Fintype.card F : ℂ) else 0 := by
  by_cases hb : b = 0
  · subst hb
    simp [fieldTraceChar]
  · simp only [hb, ↓reduceIte]
    have htr := (traceForm_nondegenerate (ZMod p) F).1 b
    simp_rw [Algebra.traceForm_apply] at htr
    have hex : ∃ c : F, Algebra.trace (ZMod p) F (b * c) ≠ 0 := by
      by_contra! hf
      exact hb (htr hf)
    rcases hex with ⟨c, hc⟩
    have hne : fieldTraceChar F b ≠ 1 := by
      intro h1
      have hc1 : fieldTraceChar F b c = 1 := by
        simpa using DFunLike.congr_fun h1 c
      have htr0 : Algebra.trace (ZMod p) F (b * c) = 0 := by
        apply ZMod.injective_stdAddChar (N := p)
        simpa [fieldTraceChar] using hc1
      exact hc htr0
    exact AddChar.sum_eq_zero_of_ne_one hne

/-- Top-coefficient formula for `η * P` when `P ∈ lowDegSet F m h` (`h ≤ m`). -/
private lemma mul_lowDeg_topCoeff {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m h : ℕ} (hm : 0 < m) (hhm : h ≤ m) (η : TruncPoly F m)
    {P : TruncPoly F m} (hP : P ∈ lowDegSet F m h) :
    (η * P).coeff ⟨m - 1, by omega⟩ =
      ∑ j : Fin h, η.coeff ⟨m - 1 - j.1, by omega⟩ * P.coeff ⟨j.1, lt_of_lt_of_le j.2 hhm⟩ := by
  rw [TruncPoly.mul_coeff]
  have hinner (j : Fin m) :
      (∑ i : Fin m, if i.1 + j.1 = m - 1 then η.coeff i * P.coeff j else 0) =
        η.coeff ⟨m - 1 - j.1, by omega⟩ * P.coeff j := by
    let i₀ : Fin m := ⟨m - 1 - j.1, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · have hi0 : i₀.1 + j.1 = m - 1 := by dsimp [i₀]; omega
      simp [i₀, hi0]
    · intro i _ hne
      have hneq : i.1 + j.1 ≠ m - 1 := by
        intro heq
        apply hne
        exact Fin.ext (by dsimp [i₀]; omega)
      simp [hneq]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  rw [Finset.sum_comm]
  simp_rw [hinner]
  have hfilt :
      (∑ j : Fin m, η.coeff ⟨m - 1 - j.1, by omega⟩ * P.coeff j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < h),
          η.coeff ⟨m - 1 - j.1, by omega⟩ * P.coeff j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.1 < h
    · simp [hj]
    · simp [hj, mem_lowDegSet.mp hP j (not_lt.mp hj)]
  rw [hfilt]
  refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ _ j₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro j _
    exact ⟨⟨j.1, lt_of_lt_of_le j.2 hhm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
  · intro j _
    rfl

/-- Exact 1D character sum over `lowDegSet F m h`: equals `|F|^h` if `η ∈ lowDegSet F m (m - h)`
and `0` otherwise. -/
theorem sum_lowDegSet_residueChar
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m h : ℕ} (hm : 0 < m) (hhm : h ≤ m) (η : TruncPoly F m) :
    ∑ P ∈ lowDegSet F m h, residueChar F m hm (η * P) =
      if η ∈ lowDegSet F m (m - h) then ((Fintype.card F ^ h : ℕ) : ℂ) else 0 := by
  have hrew :
      (∑ P ∈ lowDegSet F m h, residueChar F m hm (η * P)) =
        ∑ c : Fin h → F, ∏ j : Fin h, fieldTraceChar F (η.coeff ⟨m - 1 - j.1, by omega⟩) (c j) := by
    rw [← Finset.sum_coe_sort (lowDegSet F m h)]
    refine Fintype.sum_equiv (lowDegEquiv F hhm) _ _ fun P => ?_
    rw [residueChar_apply, mul_lowDeg_topCoeff hm hhm η P.2, map_sum,
      addChar_map_sum]
    rfl
  rw [hrew, ← Fintype.prod_sum]
  simp_rw [sum_fieldTraceChar]
  by_cases hη : η ∈ lowDegSet F m (m - h)
  · simp only [hη, ↓reduceIte]
    have hall : ∀ j : Fin h, η.coeff ⟨m - 1 - j.1, by omega⟩ = 0 := fun j =>
      mem_lowDegSet.mp hη ⟨m - 1 - j.1, by omega⟩ (by dsimp; omega)
    simp [hall]
  · simp only [hη, ↓reduceIte]
    have hex : ∃ i : Fin m, m - h ≤ i.1 ∧ η.coeff i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hη (mem_lowDegSet.mpr hall)
    rcases hex with ⟨i, hi_ge, hi_ne⟩
    let j₀ : Fin h := ⟨m - 1 - i.1, by omega⟩
    have hj₀ : η.coeff ⟨m - 1 - j₀.1, by omega⟩ ≠ 0 := by
      have heq : (⟨m - 1 - j₀.1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp [j₀]; omega)
      rwa [heq]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- **Exact Zero-Tail Indicator DFT**:
`vecDFT (ratInd F Q h) ξ = |F|^(d * h)` if `ξ ∈ dualSubspace F Q h`, and `0` otherwise. -/
theorem ratSet_indicator_dft
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m d h : ℕ} (hm : 0 < m) (hhm : h ≤ m)
    (Q : (TruncPoly F m)ˣ) (ξ : Fin d → TruncPoly F m) :
    vecDFT F m hm (ratInd F Q h) ξ =
      if ξ ∈ dualSubspace F Q h then ((Fintype.card F ^ (d * h) : ℕ) : ℂ) else 0 := by
  have hsum_filt :
      vecDFT F m hm (ratInd F Q h) ξ = ∑ x ∈ ratSet F Q h, vecChar F m hm ξ x := by
    unfold vecDFT ratInd
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum_filt]
  let e : {x : Fin d → TruncPoly F m // x ∈ ratSet F Q h} ≃
      (Fin d → {P : TruncPoly F m // P ∈ lowDegSet F m h}) :=
    { toFun := fun x j => ⟨Q.val * x.1 j, (mem_ratSet.mp x.2) j⟩
      invFun := fun P =>
        ⟨fun j => (Q⁻¹ : (TruncPoly F m)ˣ).val * (P j).1,
          mem_ratSet.mpr fun j => by
            have hmul : Q.val * ((Q⁻¹ : (TruncPoly F m)ˣ).val * (P j).1) = (P j).1 := by
              rw [← mul_assoc, Units.mul_inv, one_mul]
            rw [hmul]
            exact (P j).2⟩
      left_inv := fun ⟨x, _⟩ => by
        apply Subtype.ext; funext j; simp [← mul_assoc]
      right_inv := fun P => by
        funext j; apply Subtype.ext; simp [← mul_assoc] }
  have hprod :
      (∑ x ∈ ratSet F Q h, vecChar F m hm ξ x) =
        ∏ j : Fin d, ∑ P ∈ lowDegSet F m h,
          residueChar F m hm (((Q⁻¹ : (TruncPoly F m)ˣ).val * ξ j) * P) := by
    rw [← Finset.sum_coe_sort (ratSet F Q h)]
    have h1 :
        (∑ x : {x : Fin d → TruncPoly F m // x ∈ ratSet F Q h}, vecChar F m hm ξ x.1) =
          ∑ P : Fin d → {P : TruncPoly F m // P ∈ lowDegSet F m h},
            ∏ j : Fin d, residueChar F m hm (((Q⁻¹ : (TruncPoly F m)ˣ).val * ξ j) * (P j).1) := by
      refine Fintype.sum_equiv e _ _ fun x => ?_
      rw [vecChar_eq_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      dsimp [e]
      calc
        ξ j * x.1 j = 1 * (ξ j * x.1 j) := (one_mul _).symm
        _ = ((Q⁻¹ : (TruncPoly F m)ˣ).val * Q.val) * (ξ j * x.1 j) := by rw [Units.inv_mul]
        _ = (Q⁻¹ : (TruncPoly F m)ˣ).val * ξ j * (Q.val * x.1 j) := by ring
    rw [h1, ← Fintype.prod_sum (fun j (P : {P : TruncPoly F m // P ∈ lowDegSet F m h}) =>
      residueChar F m hm (((Q⁻¹ : (TruncPoly F m)ˣ).val * ξ j) * P.1))]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact Finset.sum_coe_sort (lowDegSet F m h)
      (fun P => residueChar F m hm (((Q⁻¹ : (TruncPoly F m)ˣ).val * ξ j) * P))
  rw [hprod]
  simp_rw [sum_lowDegSet_residueChar F hm hhm]
  by_cases hξ : ξ ∈ dualSubspace F Q h
  · simp only [hξ, ↓reduceIte]
    have hall : ∀ j : Fin d, (Q⁻¹ : (TruncPoly F m)ˣ).val * ξ j ∈ lowDegSet F m (m - h) :=
      mem_dualSubspace.mp hξ
    simp only [hall, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [← pow_mul, mul_comm]
  · simp only [hξ, ↓reduceIte]
    have hex : ∃ j : Fin d, (Q⁻¹ : (TruncPoly F m)ˣ).val * ξ j ∉ lowDegSet F m (m - h) := by
      by_contra hall
      push Not at hall
      exact hξ (mem_dualSubspace.mpr hall)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Every unit `u : (TruncPoly F m)ˣ` (`m > 0`, `F` field) has nonzero constant term. -/
lemma unit_coeff_zero_ne_zero {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    (u : (TruncPoly F m)ˣ) :
    u.val.coeff ⟨0, hm⟩ ≠ 0 := by
  have h1 : (u.val * (u⁻¹ : (TruncPoly F m)ˣ).val).coeff ⟨0, hm⟩ = 1 := by
    rw [Units.mul_inv]
    simp
  have hmul :
      (u.val * (u⁻¹ : (TruncPoly F m)ˣ).val).coeff ⟨0, hm⟩ =
        u.val.coeff ⟨0, hm⟩ * (u⁻¹ : (TruncPoly F m)ˣ).val.coeff ⟨0, hm⟩ := by
    rw [TruncPoly.mul_coeff]
    let z : Fin m := ⟨0, hm⟩
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single z]
      · simp [z]
      · intro j _ hjne
        have hj0 : j.1 ≠ 0 := fun h => hjne (Fin.ext h)
        simp [z, hj0]
      · intro hmem; exact absurd (Finset.mem_univ z) hmem
    · intro i _ hine
      refine Finset.sum_eq_zero fun j _ => ?_
      have hi0 : i.1 ≠ 0 := fun h => hine (Fin.ext h)
      simp [hi0]
    · intro hmem; exact absurd (Finset.mem_univ z) hmem
  intro h0
  rw [h0, zero_mul] at hmul
  exact zero_ne_one (hmul.symm.trans h1)

/-- Multiplication by any element preserves vanishing of the bottom `k` coefficients. -/
lemma mul_vanish_below {F : Type*} [CommRing F] {m : ℕ} (b a : TruncPoly F m) {k : ℕ}
    (ha : ∀ i : Fin m, i.1 < k → a.coeff i = 0) :
    ∀ i : Fin m, i.1 < k → (b * a).coeff i = 0 := by
  intro l hl
  rw [TruncPoly.mul_coeff]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hij
  · have hjk : j.1 < k := by omega
    rw [ha j hjk, mul_zero]
  · rfl

/-- Multiplication by a unit preserves vanishing of the bottom `k` coefficients iff-wise. -/
lemma unit_mul_vanish_below_iff {F : Type*} [CommRing F] {m : ℕ} (u : (TruncPoly F m)ˣ)
    (a : TruncPoly F m) (k : ℕ) :
    (∀ i : Fin m, i.1 < k → (u.val * a).coeff i = 0) ↔
      (∀ i : Fin m, i.1 < k → a.coeff i = 0) := by
  constructor
  · intro h
    have h' := mul_vanish_below (u⁻¹ : (TruncPoly F m)ˣ).val (u.val * a) h
    simpa [← mul_assoc] using h'
  · exact mul_vanish_below u.val a

/-- Leading-coefficient formula: if all coefficients of `a` below `k` vanish, then
`(b * a).coeff k = b.coeff 0 * a.coeff k`. -/
lemma mul_coeff_at_val {F : Type*} [CommRing F] {m : ℕ} (hm : 0 < m)
    (b a : TruncPoly F m) {k : ℕ} (hk : k < m)
    (ha : ∀ i : Fin m, i.1 < k → a.coeff i = 0) :
    (b * a).coeff ⟨k, hk⟩ = b.coeff ⟨0, hm⟩ * a.coeff ⟨k, hk⟩ := by
  rw [TruncPoly.mul_coeff]
  let z : Fin m := ⟨0, hm⟩
  let kf : Fin m := ⟨k, hk⟩
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single kf]
    · simp [z, kf]
    · intro j _ hne
      have hjne : j.1 ≠ k := fun h => hne (Fin.ext h)
      simp [z, hjne]
    · intro hmem; exact absurd (Finset.mem_univ kf) hmem
  · intro i _ hine
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hij
    · have hi0 : i.1 ≠ 0 := fun h => hine (Fin.ext h)
      have hij' : i.1 + j.1 = k := hij
      have hjk : j.1 < k := by omega
      rw [ha j hjk, mul_zero]
    · rfl
  · intro hmem; exact absurd (Finset.mem_univ z) hmem

open Classical in
/-- Frequency scale `r ∈ {0, 1, ..., m}` of `ξ ∈ (TruncPoly F m)^d`:
the smallest `r` such that `(ξ j).coeff i = 0` for all `j` and all `i < m - r`
(equivalently `r = 0` iff `ξ = 0`, and `‖ξ‖_K = q^r` in `K = F((t))`). -/
noncomputable def freqScale {F : Type*} [Zero F] {m d : ℕ}
    (ξ : Fin d → TruncPoly F m) : ℕ :=
  Nat.find (⟨m, fun _ i hi => by omega⟩ :
    ∃ r : ℕ, ∀ j : Fin d, ∀ i : Fin m, i.1 < m - r → (ξ j).coeff i = 0)

open Classical in
lemma freqScale_le_iff {F : Type*} [Zero F] {m d : ℕ}
    (ξ : Fin d → TruncPoly F m) (r : ℕ) :
    freqScale ξ ≤ r ↔ ∀ j : Fin d, ∀ i : Fin m, i.1 < m - r → (ξ j).coeff i = 0 := by
  unfold freqScale
  constructor
  · intro hle j i hi
    have hspec := Nat.find_spec (⟨m, fun _ i hi => by omega⟩ :
      ∃ r : ℕ, ∀ j : Fin d, ∀ i : Fin m, i.1 < m - r → (ξ j).coeff i = 0)
    exact hspec j i (lt_of_lt_of_le hi (Nat.sub_le_sub_left hle m))
  · intro h
    exact Nat.find_min' _ h

lemma freqScale_le_m {F : Type*} [Zero F] {m d : ℕ} (ξ : Fin d → TruncPoly F m) :
    freqScale ξ ≤ m :=
  (freqScale_le_iff ξ m).mpr fun _ _ hi => by omega

lemma freqScale_eq_zero_iff {F : Type*} [Zero F] {m d : ℕ} (ξ : Fin d → TruncPoly F m) :
    freqScale ξ = 0 ↔ ξ = 0 := by
  rw [← Nat.le_zero, freqScale_le_iff]
  constructor
  · intro h
    funext j
    ext i
    exact h j i (by simp)
  · intro h j i _
    simp [h]

lemma freqScale_pos_of_ne_zero {F : Type*} [Zero F] {m d : ℕ} {ξ : Fin d → TruncPoly F m}
    (hξ : ξ ≠ 0) : 1 ≤ freqScale ξ := by
  have hne : freqScale ξ ≠ 0 := mt (freqScale_eq_zero_iff ξ).mp hξ
  omega

/-- If `freqScale ξ = r ≥ 1`, then some coordinate `ξ j` has nonzero coefficient at index `m - r`. -/
lemma freqScale_exists_nonzero_coeff {F : Type*} [Zero F] {m d : ℕ}
    {ξ : Fin d → TruncPoly F m} {r : ℕ} (hr1 : 1 ≤ r) (hscale : freqScale ξ = r) :
    ∃ j : Fin d, (ξ j).coeff ⟨m - r, by have := freqScale_le_m ξ; omega⟩ ≠ 0 := by
  have hrm : r ≤ m := hscale ▸ freqScale_le_m ξ
  have hnot : ¬ freqScale ξ ≤ r - 1 := by omega
  rw [freqScale_le_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨j, i, hi_lt, hi_ne⟩
  have hbelow := (freqScale_le_iff ξ r).mp hscale.le j i
  have hi_eq : i.1 = m - r := by
    by_contra hne
    have hlt : i.1 < m - r := by omega
    exact hi_ne (hbelow hlt)
  refine ⟨j, ?_⟩
  have hfin : (⟨m - r, by omega⟩ : Fin m) = i := Fin.ext hi_eq.symm
  rwa [hfin]

/-- **Low-Frequency Vanishing of the Zero-Tail Indicator DFT**:
for any unit `Q` and `h ≤ m`, `vecDFT (ratInd F Q h) ξ = 0` for every frequency `ξ` with
`1 ≤ freqScale ξ ≤ h`. -/
theorem zero_tail_low_freq_vanish
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m d h : ℕ} (hm : 0 < m) (hhm : h ≤ m)
    (Q : (TruncPoly F m)ˣ) {ξ : Fin d → TruncPoly F m}
    (hr1 : 1 ≤ freqScale ξ) (hrh : freqScale ξ ≤ h) :
    ξ ∉ dualSubspace F Q h ∧ vecDFT F m hm (ratInd F Q h) ξ = 0 := by
  set r := freqScale ξ
  have hrm : r ≤ m := le_trans hrh hhm
  have hnotmem : ξ ∉ dualSubspace F Q h := by
    intro hmem
    rcases freqScale_exists_nonzero_coeff hr1 rfl with ⟨j, hj_ne⟩
    have hbelow : ∀ i : Fin m, i.1 < m - r → (ξ j).coeff i = 0 :=
      (freqScale_le_iff ξ r).mp le_rfl j
    have hlead :
        (((Q⁻¹ : (TruncPoly F m)ˣ).val * ξ j).coeff ⟨m - r, by omega⟩) =
          (Q⁻¹ : (TruncPoly F m)ˣ).val.coeff ⟨0, hm⟩ * (ξ j).coeff ⟨m - r, by omega⟩ :=
      mul_coeff_at_val hm (Q⁻¹ : (TruncPoly F m)ˣ).val (ξ j) (by omega) hbelow
    have hlead_ne : (((Q⁻¹ : (TruncPoly F m)ˣ).val * ξ j).coeff ⟨m - r, by omega⟩) ≠ 0 := by
      rw [hlead]
      exact mul_ne_zero (unit_coeff_zero_ne_zero hm Q⁻¹) hj_ne
    have hzero :
        (((Q⁻¹ : (TruncPoly F m)ˣ).val * ξ j).coeff ⟨m - r, by omega⟩) = 0 :=
      mem_lowDegSet.mp (mem_dualSubspace.mp hmem j) ⟨m - r, by omega⟩ (by dsimp; omega)
    exact hlead_ne hzero
  refine ⟨hnotmem, ?_⟩
  simp [ratSet_indicator_dft F hm hhm Q ξ, hnotmem]

/-- Dual frequencies in `dualSubspace F Q h` of frequency scale `≤ r`. -/
noncomputable def dualBall (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] {m d : ℕ}
    (Q : (TruncPoly F m)ˣ) (h r : ℕ) : Finset (Fin d → TruncPoly F m) :=
  letI := Classical.decPred (fun ξ : Fin d → TruncPoly F m => freqScale ξ ≤ r)
  (dualSubspace F Q h).filter (fun ξ => freqScale ξ ≤ r)

/-- Dual frequencies in `dualSubspace F Q h` of exact frequency scale `= r`. -/
noncomputable def dualShell (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] {m d : ℕ}
    (Q : (TruncPoly F m)ˣ) (h r : ℕ) : Finset (Fin d → TruncPoly F m) :=
  letI := Classical.decPred (fun ξ : Fin d → TruncPoly F m => freqScale ξ = r)
  (dualSubspace F Q h).filter (fun ξ => freqScale ξ = r)

lemma mem_dualBall {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m d : ℕ}
    {Q : (TruncPoly F m)ˣ} {h r : ℕ} {ξ : Fin d → TruncPoly F m} :
    ξ ∈ dualBall F Q h r ↔ ξ ∈ dualSubspace F Q h ∧ freqScale ξ ≤ r := by
  classical
  simp [dualBall]

lemma mem_dualShell {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m d : ℕ}
    {Q : (TruncPoly F m)ˣ} {h r : ℕ} {ξ : Fin d → TruncPoly F m} :
    ξ ∈ dualShell F Q h r ↔ ξ ∈ dualSubspace F Q h ∧ freqScale ξ = r := by
  classical
  simp [dualShell]

/-- **Exact Dual Ball Cardinality**:
for any unit `Q` and `h ≤ r ≤ m`, `|dualBall F Q h r| = |F|^(d * (r - h))`. -/
theorem zero_tail_dual_ball_card
    (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] {m h r : ℕ} (d : ℕ)
    (hhr : h ≤ r) (hrm : r ≤ m) (Q : (TruncPoly F m)ˣ) :
    (dualBall (d := d) F Q h r).card = Fintype.card F ^ (d * (r - h)) := by
  let buildPoly : (Fin (r - h) → F) → TruncPoly F m := fun a =>
    ⟨fun i =>
      if hi : m - r ≤ i.1 ∧ i.1 < m - h then
        a ⟨i.1 - (m - r), by omega⟩
      else 0⟩
  have hbuild_mul (a : Fin (r - h) → F) :
      (Q⁻¹ : (TruncPoly F m)ˣ).val * (Q.val * buildPoly a) = buildPoly a := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  let e : {ξ : Fin d → TruncPoly F m // ξ ∈ dualBall F Q h r} ≃
      (Fin d → Fin (r - h) → F) :=
    { toFun := fun ξ j k =>
        ((Q⁻¹ : (TruncPoly F m)ˣ).val * ξ.1 j).coeff ⟨(m - r) + k.1, by omega⟩
      invFun := fun c =>
        ⟨fun j => Q.val * buildPoly (c j),
          by
            rw [mem_dualBall]
            refine ⟨mem_dualSubspace.mpr fun j => ?_, (freqScale_le_iff _ r).mpr fun j => ?_⟩
            · rw [hbuild_mul (c j), mem_lowDegSet]
              intro i hi
              dsimp only [buildPoly]
              split_ifs with h
              · omega
              · rfl
            · rw [← unit_mul_vanish_below_iff Q⁻¹ _ (m - r), hbuild_mul (c j)]
              intro i hi
              dsimp only [buildPoly]
              split_ifs with h
              · omega
              · rfl⟩
      left_inv := fun ⟨ξ, hξ⟩ => by
        rcases mem_dualBall.mp hξ with ⟨hdual, hscale⟩
        apply Subtype.ext
        funext j
        have hη :
            buildPoly (fun k => ((Q⁻¹ : (TruncPoly F m)ˣ).val * ξ j).coeff ⟨(m - r) + k.1, by omega⟩) =
              (Q⁻¹ : (TruncPoly F m)ˣ).val * ξ j := by
          ext i
          dsimp only [buildPoly]
          split_ifs with hi
          · congr 1
            ext
            dsimp
            omega
          · by_cases hlt : i.1 < m - r
            · have hbelow : ∀ l : Fin m, l.1 < m - r → (ξ j).coeff l = 0 :=
                (freqScale_le_iff ξ r).mp hscale j
              exact ((unit_mul_vanish_below_iff Q⁻¹ (ξ j) (m - r)).mpr hbelow i hlt).symm
            · have hge : m - h ≤ i.1 := by omega
              exact (mem_lowDegSet.mp (mem_dualSubspace.mp hdual j) i hge).symm
        dsimp only
        rw [hη, ← mul_assoc, Units.mul_inv, one_mul]
      right_inv := fun c => by
        funext j k
        dsimp only
        rw [hbuild_mul (c j)]
        dsimp [buildPoly]
        have hcond : m - r ≤ (m - r) + k.1 ∧ (m - r) + k.1 < m - h := by omega
        simp only [hcond, and_self, ↓reduceDIte]
        congr 1
        ext
        dsimp
        omega }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

/-- **Dual Shell Cardinality Upper Bound**:
for any unit `Q` and `h ≤ r ≤ m`, `|dualShell F Q h r| ≤ |F|^(d * (r - h))`. -/
theorem zero_tail_dual_shell_card
    (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] {m h r : ℕ} (d : ℕ)
    (hhr : h ≤ r) (hrm : r ≤ m) (Q : (TruncPoly F m)ˣ) :
    (dualShell (d := d) F Q h r).card ≤ Fintype.card F ^ (d * (r - h)) := by
  rw [← zero_tail_dual_ball_card F d hhr hrm Q]
  refine Finset.card_le_card fun ξ hξ => ?_
  rcases mem_dualShell.mp hξ with ⟨hd, hs⟩
  exact mem_dualBall.mpr ⟨hd, hs.le⟩

end ZeroTailHarmonic

/-! ## Section 3: Theorem 4(a) — Function-Field Quantitative Rational Counting -/

section Theorem4a

/-- Elementary finite geometric series upper bound:
for `0 ≤ ρ < 1` and any `n : ℕ`, `∑ j ∈ range n, ρ^j ≤ 1 / (1 - ρ)`. -/
private lemma geom_sum_le_inv_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, ρ ^ j ≤ 1 / (1 - ρ) := by
  have hpos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hmul : (1 - ρ) * ∑ j ∈ Finset.range n, ρ ^ j = 1 - ρ ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hle : (1 - ρ) * ∑ j ∈ Finset.range n, ρ ^ j ≤ 1 := by
    rw [hmul]
    linarith [pow_nonneg hρ0 n]
  exact (le_div_iff₀ hpos).mpr (by simpa [mul_comm] using hle)

/-- **Theorem 4(a) (Single-Denominator Shell-Sum Form)**:
for any probability measure `μ` on `(TruncPoly F m)^d` satisfying polynomial Fourier decay
`‖μ̂(ξ)‖ ≤ C_F |F|^{-δ r}` across scales `1 ≤ r ≤ m`, and any unit denominator `Q` with `h ≤ m`:
`|∑_{x ∈ ratSet Q h} μ x - |F|^{-d(m-h)}| ≤ C_F * ∑_{r = h+1}^{m} |F|^{-d(m-r) - δ r}`. -/
theorem theorem4a_single_denom_shell_bound
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m d h : ℕ} (hm : 0 < m) (hhm : h ≤ m)
    (μ : (Fin d → TruncPoly F m) → ℝ)
    (C_F δ : ℝ) (hCF : 0 ≤ C_F)
    (hμ1 : ∑ x : Fin d → TruncPoly F m, μ x = 1)
    (hdecay : ∀ r : ℕ, 1 ≤ r → r ≤ m → ∀ ξ : Fin d → TruncPoly F m,
      freqScale ξ = r →
      ‖vecDFT F m hm (fun x => (μ x : ℂ)) ξ‖ ≤ C_F * (Fintype.card F : ℝ) ^ (-δ * (r : ℝ)))
    (Q : (TruncPoly F m)ˣ) :
    |(∑ x ∈ ratSet F Q h, μ x) - (Fintype.card F : ℝ) ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))| ≤
      C_F * ∑ r ∈ Finset.Icc (h + 1) m,
        (Fintype.card F : ℝ) ^ (-(d : ℝ) * ((m - r : ℕ) : ℝ) - δ * (r : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt_one : (1 : ℝ) < q := by
    show (1 : ℝ) < (Fintype.card F : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < q := lt_trans zero_lt_one hq_gt_one
  have hqdm_pos : (0 : ℝ) < q ^ (d * m) := pow_pos hq_pos _
  -- Step 1: Apply exact Parseval pairing to `μ` and `ratInd F Q h`.
  have hpars := vecDFT_parseval_pair F m hm μ (ratInd F Q h)
  have hlhs :
      ∑ x : Fin d → TruncPoly F m, (μ x : ℂ) * ratInd F Q h x =
        ((∑ x ∈ ratSet F Q h, μ x : ℝ) : ℂ) := by
    unfold ratInd
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp
  rw [hlhs] at hpars
  -- Step 2: Split off the zero frequency `ξ = 0`.
  have hsplit :
      (∑ ξ : Fin d → TruncPoly F m,
          vecDFT F m hm (fun x => (μ x : ℂ)) ξ * vecDFT F m hm (ratInd F Q h) (-ξ)) =
        ((Fintype.card F ^ (d * h) : ℕ) : ℂ) +
          ∑ ξ ∈ (dualSubspace F Q h).erase 0,
            vecDFT F m hm (fun x => (μ x : ℂ)) ξ * ((Fintype.card F ^ (d * h) : ℕ) : ℂ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d → TruncPoly F m))]
    congr 1
    · have hμ0 : vecDFT F m hm (fun x => (μ x : ℂ)) 0 = 1 := by
        unfold vecDFT
        simp only [vecChar_zero_left, mul_one, ← Complex.ofReal_sum, hμ1, Complex.ofReal_one]
      have hind0 :
          vecDFT F m hm (ratInd (d := d) F Q h) (-(0 : Fin d → TruncPoly F m)) =
            ((Fintype.card F ^ (d * h) : ℕ) : ℂ) := by
        simp [ratSet_indicator_dft F hm hhm Q 0]
      rw [hμ0, hind0, one_mul]
    · have hfilt :
          (∑ ξ ∈ (Finset.univ : Finset (Fin d → TruncPoly F m)).erase 0,
              vecDFT F m hm (fun x => (μ x : ℂ)) ξ * vecDFT F m hm (ratInd F Q h) (-ξ)) =
            ∑ ξ ∈ ((Finset.univ : Finset (Fin d → TruncPoly F m)).erase 0).filter
                (fun ξ => ξ ∈ dualSubspace F Q h),
              vecDFT F m hm (fun x => (μ x : ℂ)) ξ * ((Fintype.card F ^ (d * h) : ℕ) : ℂ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        simp only [ratSet_indicator_dft F hm hhm Q (-ξ), neg_mem_dualSubspace_iff]
        split_ifs <;> simp
      rw [hfilt]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ξ
      simp [and_comm]
  rw [hsplit] at hpars
  -- Step 3: Subtract the main term and pass to absolute values.
  have hmain_eq :
      q ^ (d * m) * q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ)) = q ^ (d * h) := by
    rw [← Real.rpow_natCast q (d * m), ← Real.rpow_add hq_pos, ← Real.rpow_natCast q (d * h)]
    congr 1
    have hmh : ((m - h : ℕ) : ℝ) = (m : ℝ) - (h : ℝ) := Nat.cast_sub hhm
    rw [hmh, Nat.cast_mul, Nat.cast_mul]
    ring
  have hdiff_c :
      (((q ^ (d * m) *
          ((∑ x ∈ ratSet F Q h, μ x) - q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))) : ℝ)) : ℂ) =
        ((Fintype.card F ^ (d * h) : ℕ) : ℂ) *
          ∑ ξ ∈ (dualSubspace F Q h).erase 0, vecDFT F m hm (fun x => (μ x : ℂ)) ξ := by
    have hsub :
        ((Fintype.card F ^ (d * m) : ℕ) : ℂ) * ((∑ x ∈ ratSet F Q h, μ x : ℝ) : ℂ) -
            ((Fintype.card F ^ (d * h) : ℕ) : ℂ) =
          ∑ ξ ∈ (dualSubspace F Q h).erase 0,
            vecDFT F m hm (fun x => (μ x : ℂ)) ξ * ((Fintype.card F ^ (d * h) : ℕ) : ℂ) :=
      sub_eq_of_eq_add' hpars
    rw [Finset.mul_sum]
    have hcomm :
        (∑ ξ ∈ (dualSubspace F Q h).erase 0,
            ((Fintype.card F ^ (d * h) : ℕ) : ℂ) * vecDFT F m hm (fun x => (μ x : ℂ)) ξ) =
          ∑ ξ ∈ (dualSubspace F Q h).erase 0,
            vecDFT F m hm (fun x => (μ x : ℂ)) ξ * ((Fintype.card F ^ (d * h) : ℕ) : ℂ) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, ← hsub, Complex.ofReal_mul, Complex.ofReal_sub, mul_sub]
    have h1c : ((q ^ (d * m) : ℝ) : ℂ) = ((Fintype.card F ^ (d * m) : ℕ) : ℂ) := by
      simp [q]
    have h2c :
        ((q ^ (d * m) : ℝ) : ℂ) * ((q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ)) : ℝ) : ℂ) =
          ((Fintype.card F ^ (d * h) : ℕ) : ℂ) := by
      rw [← Complex.ofReal_mul, hmain_eq]
      simp [q]
    rw [h2c, h1c]
  have habs_mul :
      q ^ (d * m) * |(∑ x ∈ ratSet F Q h, μ x) - q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))| ≤
        q ^ (d * h) *
          ∑ ξ ∈ (dualSubspace F Q h).erase 0, ‖vecDFT F m hm (fun x => (μ x : ℂ)) ξ‖ := by
    have hnorm := congrArg (fun z : ℂ => ‖z‖) hdiff_c
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hqdm_pos, norm_mul,
      Complex.norm_natCast, Nat.cast_pow] at hnorm
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hq_pos.le _)
  -- Step 4: Partition nonzero dual frequencies into shells `h + 1 ≤ r ≤ m`.
  have hmaps :
      ∀ ξ : Fin d → TruncPoly F m, ξ ∈ (dualSubspace F Q h).erase 0 →
        freqScale ξ ∈ Finset.Icc (h + 1) m := by
    intro ξ hξ
    rcases Finset.mem_erase.mp hξ with ⟨hne, hmem⟩
    have hr1 : 1 ≤ freqScale ξ := freqScale_pos_of_ne_zero hne
    have hrm : freqScale ξ ≤ m := freqScale_le_m ξ
    have hgt : h < freqScale ξ := by
      by_contra hle
      exact (zero_tail_low_freq_vanish F hm hhm Q hr1 (not_lt.mp hle)).1 hmem
    exact Finset.mem_Icc.mpr ⟨by omega, hrm⟩
  have hpart :
      (∑ ξ ∈ (dualSubspace F Q h).erase 0, ‖vecDFT F m hm (fun x => (μ x : ℂ)) ξ‖) =
        ∑ r ∈ Finset.Icc (h + 1) m,
          ∑ ξ ∈ dualShell F Q h r, ‖vecDFT F m hm (fun x => (μ x : ℂ)) ξ‖ := by
    classical
    rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun ξ => ‖vecDFT F m hm (fun x => (μ x : ℂ)) ξ‖)]
    refine Finset.sum_congr rfl fun r hr => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ξ
    have hr1 : 1 ≤ r := by
      have := (Finset.mem_Icc.mp hr).1
      omega
    simp only [Finset.mem_filter, Finset.mem_erase, mem_dualShell]
    constructor
    · rintro ⟨⟨_, hd⟩, hs⟩; exact ⟨hd, hs⟩
    · rintro ⟨hd, hs⟩
      have hne : ξ ≠ 0 := by
        intro h0
        have := (freqScale_eq_zero_iff ξ).mpr h0
        omega
      exact ⟨⟨hne, hd⟩, hs⟩
  -- Step 5: Bound each shell `r ∈ [h + 1, m]` using `zero_tail_dual_shell_card` and `hdecay`.
  have hshell_sum :
      (∑ ξ ∈ (dualSubspace F Q h).erase 0, ‖vecDFT F m hm (fun x => (μ x : ℂ)) ξ‖) ≤
        ∑ r ∈ Finset.Icc (h + 1) m,
          q ^ (d * (r - h)) * (C_F * q ^ (-δ * (r : ℝ))) := by
    rw [hpart]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
    have hhr : h ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
    have hrm : r ≤ m := (Finset.mem_Icc.mp hr).2
    calc
      ∑ ξ ∈ dualShell F Q h r, ‖vecDFT F m hm (fun x => (μ x : ℂ)) ξ‖
          ≤ ∑ _ξ ∈ dualShell F Q h r, (C_F * q ^ (-δ * (r : ℝ))) := by
            refine Finset.sum_le_sum fun ξ hξ => ?_
            exact hdecay r hr1 hrm ξ (mem_dualShell.mp hξ).2
      _ = ((dualShell F Q h r).card : ℝ) * (C_F * q ^ (-δ * (r : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ q ^ (d * (r - h)) * (C_F * q ^ (-δ * (r : ℝ))) := by
            have hcard : ((dualShell (d := d) F Q h r).card : ℝ) ≤ q ^ (d * (r - h)) := by
              show ((dualShell (d := d) F Q h r).card : ℝ) ≤ (Fintype.card F : ℝ) ^ (d * (r - h))
              have hc := zero_tail_dual_shell_card F d hhr hrm Q
              exact_mod_cast hc
            exact mul_le_mul_of_nonneg_right hcard
              (mul_nonneg hCF (Real.rpow_nonneg hq_pos.le _))
  -- Step 6: Combine and divide by `q ^ (d * m)`.
  have hcombined :
      q ^ (d * m) * |(∑ x ∈ ratSet F Q h, μ x) - q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))| ≤
        q ^ (d * m) *
          (C_F * ∑ r ∈ Finset.Icc (h + 1) m,
            q ^ (-(d : ℝ) * ((m - r : ℕ) : ℝ) - δ * (r : ℝ))) := by
    calc
      q ^ (d * m) * |(∑ x ∈ ratSet F Q h, μ x) - q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))|
          ≤ q ^ (d * h) *
              ∑ ξ ∈ (dualSubspace F Q h).erase 0, ‖vecDFT F m hm (fun x => (μ x : ℂ)) ξ‖ :=
            habs_mul
      _ ≤ q ^ (d * h) *
            ∑ r ∈ Finset.Icc (h + 1) m, q ^ (d * (r - h)) * (C_F * q ^ (-δ * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hshell_sum (pow_nonneg hq_pos.le _)
      _ = q ^ (d * m) *
            (C_F * ∑ r ∈ Finset.Icc (h + 1) m,
              q ^ (-(d : ℝ) * ((m - r : ℕ) : ℝ) - δ * (r : ℝ))) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hhr : h ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
            have hrm : r ≤ m := (Finset.mem_Icc.mp hr).2
            have hrh : ((r - h : ℕ) : ℝ) = (r : ℝ) - (h : ℝ) := Nat.cast_sub hhr
            have hmr : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hrm
            have hpow :
                q ^ (d * h) * q ^ (d * (r - h)) * q ^ (-δ * (r : ℝ)) =
                  q ^ (d * m) * q ^ (-(d : ℝ) * ((m - r : ℕ) : ℝ) - δ * (r : ℝ)) := by
              rw [← Real.rpow_natCast q (d * h), ← Real.rpow_natCast q (d * (r - h)),
                ← Real.rpow_natCast q (d * m), ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos,
                ← Real.rpow_add hq_pos]
              congr 1
              rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hrh, hmr]
              ring
            calc
              q ^ (d * h) * (q ^ (d * (r - h)) * (C_F * q ^ (-δ * (r : ℝ))))
                  = C_F * (q ^ (d * h) * q ^ (d * (r - h)) * q ^ (-δ * (r : ℝ))) := by ring
              _ = C_F * (q ^ (d * m) * q ^ (-(d : ℝ) * ((m - r : ℕ) : ℝ) - δ * (r : ℝ))) := by
                    rw [hpow]
              _ = q ^ (d * m) * (C_F * q ^ (-(d : ℝ) * ((m - r : ℕ) : ℝ) - δ * (r : ℝ))) := by
                    ring
  exact le_of_mul_le_mul_left hcombined hqdm_pos

/-- Closed-form geometric-series bound on the Theorem 4(a) shell sum for `0 < d - δ`. -/
lemma theorem4a_shell_sum_le
    (F : Type*) [Field F] [Fintype F] {m d h : ℕ} (hhm : h ≤ m) {δ : ℝ} (hδd : δ < (d : ℝ)) :
    ∑ r ∈ Finset.Icc (h + 1) m,
        (Fintype.card F : ℝ) ^ (-(d : ℝ) * ((m - r : ℕ) : ℝ) - δ * (r : ℝ)) ≤
      (1 / (1 - (Fintype.card F : ℝ) ^ (-((d : ℝ) - δ)))) *
        (Fintype.card F : ℝ) ^ (-δ * (m : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt_one : (1 : ℝ) < q := by
    show (1 : ℝ) < (Fintype.card F : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < q := lt_trans zero_lt_one hq_gt_one
  set ρ : ℝ := q ^ (-((d : ℝ) - δ))
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hq_pos.le _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq_gt_one (by linarith)
  have hbij :
      (∑ r ∈ Finset.Icc (h + 1) m, q ^ (-(d : ℝ) * ((m - r : ℕ) : ℝ) - δ * (r : ℝ))) =
        q ^ (-δ * (m : ℝ)) * ∑ j ∈ Finset.range (m - h), ρ ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => m - r) ?_ ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
      exact Finset.mem_range.mpr (by omega)
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_Icc.mp hr₁).2
      have h2 := (Finset.mem_Icc.mp hr₂).2
      omega
    · intro j hj
      have hj' : j < m - h := Finset.mem_range.mp hj
      refine ⟨m - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr
      have hrm : r ≤ m := (Finset.mem_Icc.mp hr).2
      have hmr : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hrm
      dsimp only [ρ]
      rw [← Real.rpow_natCast (q ^ (-((d : ℝ) - δ))) (m - r), ← Real.rpow_mul hq_pos.le,
        ← Real.rpow_add hq_pos]
      congr 1
      rw [hmr]
      ring
  rw [hbij, mul_comm (1 / (1 - ρ))]
  exact mul_le_mul_of_nonneg_left (geom_sum_le_inv_sub hρ0 hρ1 (m - h))
    (Real.rpow_nonneg hq_pos.le _)

/-- **Theorem 4(a) (Single-Denominator Closed-Form Quantitative Counting Bound)**:
for any probability measure `μ` on `(TruncPoly F m)^d` with polynomial Fourier decay
`‖μ̂(ξ)‖ ≤ C_F |F|^{-δ r}` (`0 ≤ C_F`, `δ < d`), and any unit denominator `Q` with `h ≤ m`:
`|∑_{x ∈ ratSet Q h} μ x - |F|^{-d(m-h)}| ≤ (C_F / (1 - |F|^{-(d-δ)})) * |F|^{-δ m}`. -/
theorem theorem4a_single_denom_counting
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m d h : ℕ} (hm : 0 < m) (hhm : h ≤ m)
    (μ : (Fin d → TruncPoly F m) → ℝ)
    (C_F δ : ℝ) (hCF : 0 ≤ C_F) (hδd : δ < (d : ℝ))
    (hμ1 : ∑ x : Fin d → TruncPoly F m, μ x = 1)
    (hdecay : ∀ r : ℕ, 1 ≤ r → r ≤ m → ∀ ξ : Fin d → TruncPoly F m,
      freqScale ξ = r →
      ‖vecDFT F m hm (fun x => (μ x : ℂ)) ξ‖ ≤ C_F * (Fintype.card F : ℝ) ^ (-δ * (r : ℝ)))
    (Q : (TruncPoly F m)ˣ) :
    |(∑ x ∈ ratSet F Q h, μ x) - (Fintype.card F : ℝ) ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))| ≤
      (C_F / (1 - (Fintype.card F : ℝ) ^ (-((d : ℝ) - δ)))) *
        (Fintype.card F : ℝ) ^ (-δ * (m : ℝ)) := by
  have hshell := theorem4a_single_denom_shell_bound F hm hhm μ C_F δ hCF hμ1 hdecay Q
  have hgeom := theorem4a_shell_sum_le F hhm hδd
  calc
    |(∑ x ∈ ratSet F Q h, μ x) - (Fintype.card F : ℝ) ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))|
        ≤ C_F * ∑ r ∈ Finset.Icc (h + 1) m,
            (Fintype.card F : ℝ) ^ (-(d : ℝ) * ((m - r : ℕ) : ℝ) - δ * (r : ℝ)) := hshell
    _ ≤ C_F * ((1 / (1 - (Fintype.card F : ℝ) ^ (-((d : ℝ) - δ)))) *
          (Fintype.card F : ℝ) ^ (-δ * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hgeom hCF
    _ = (C_F / (1 - (Fintype.card F : ℝ) ^ (-((d : ℝ) - δ)))) *
          (Fintype.card F : ℝ) ^ (-δ * (m : ℝ)) := by ring

/-- **Theorem 4(a) (Summed over Any Finite Denominator Family `S_Q`)**:
for any finite set `S_Q` of unit denominators in `(TruncPoly F m)ˣ`:
`|∑_{Q ∈ S_Q} μ(ratSet Q h) - |S_Q| |F|^{-d(m-h)}| ≤ |S_Q| * (C_F / (1 - |F|^{-(d-δ)})) |F|^{-δ m}`. -/
theorem theorem4a_function_field_rational_counting
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m d h : ℕ} (hm : 0 < m) (hhm : h ≤ m)
    (μ : (Fin d → TruncPoly F m) → ℝ)
    (C_F δ : ℝ) (hCF : 0 ≤ C_F) (hδd : δ < (d : ℝ))
    (hμ1 : ∑ x : Fin d → TruncPoly F m, μ x = 1)
    (hdecay : ∀ r : ℕ, 1 ≤ r → r ≤ m → ∀ ξ : Fin d → TruncPoly F m,
      freqScale ξ = r →
      ‖vecDFT F m hm (fun x => (μ x : ℂ)) ξ‖ ≤ C_F * (Fintype.card F : ℝ) ^ (-δ * (r : ℝ)))
    (S_Q : Finset (TruncPoly F m)ˣ) :
    |(∑ Q ∈ S_Q, ∑ x ∈ ratSet F Q h, μ x) -
        (S_Q.card : ℝ) * (Fintype.card F : ℝ) ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))| ≤
      (S_Q.card : ℝ) *
        ((C_F / (1 - (Fintype.card F : ℝ) ^ (-((d : ℝ) - δ)))) *
          (Fintype.card F : ℝ) ^ (-δ * (m : ℝ))) := by
  have hrew :
      (∑ Q ∈ S_Q, ∑ x ∈ ratSet F Q h, μ x) -
          (S_Q.card : ℝ) * (Fintype.card F : ℝ) ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ)) =
        ∑ Q ∈ S_Q,
          ((∑ x ∈ ratSet F Q h, μ x) - (Fintype.card F : ℝ) ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hrew]
  calc
    |∑ Q ∈ S_Q,
        ((∑ x ∈ ratSet F Q h, μ x) - (Fintype.card F : ℝ) ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ)))|
        ≤ ∑ Q ∈ S_Q,
            |(∑ x ∈ ratSet F Q h, μ x) -
              (Fintype.card F : ℝ) ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _Q ∈ S_Q,
          ((C_F / (1 - (Fintype.card F : ℝ) ^ (-((d : ℝ) - δ)))) *
            (Fintype.card F : ℝ) ^ (-δ * (m : ℝ))) :=
          Finset.sum_le_sum fun Q _ =>
            theorem4a_single_denom_counting F hm hhm μ C_F δ hCF hδd hμ1 hdecay Q
    _ = (S_Q.card : ℝ) *
          ((C_F / (1 - (Fintype.card F : ℝ) ^ (-((d : ℝ) - δ)))) *
            (Fintype.card F : ℝ) ^ (-δ * (m : ℝ))) := by
          simp

/-- Corollary of Theorem 4(a) when `|S_Q| ≤ |F|^h` (all degree-`h` monic denominators). -/
theorem theorem4a_function_field_rational_counting_family
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m d h : ℕ} (hm : 0 < m) (hhm : h ≤ m)
    (μ : (Fin d → TruncPoly F m) → ℝ)
    (C_F δ : ℝ) (hCF : 0 ≤ C_F) (hδd : δ < (d : ℝ))
    (hμ1 : ∑ x : Fin d → TruncPoly F m, μ x = 1)
    (hdecay : ∀ r : ℕ, 1 ≤ r → r ≤ m → ∀ ξ : Fin d → TruncPoly F m,
      freqScale ξ = r →
      ‖vecDFT F m hm (fun x => (μ x : ℂ)) ξ‖ ≤ C_F * (Fintype.card F : ℝ) ^ (-δ * (r : ℝ)))
    (S_Q : Finset (TruncPoly F m)ˣ) (hSQ : S_Q.card ≤ Fintype.card F ^ h) :
    |(∑ Q ∈ S_Q, ∑ x ∈ ratSet F Q h, μ x) -
        (S_Q.card : ℝ) * (Fintype.card F : ℝ) ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))| ≤
      (C_F / (1 - (Fintype.card F : ℝ) ^ (-((d : ℝ) - δ)))) *
        (Fintype.card F : ℝ) ^ ((h : ℝ) - δ * (m : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt_one : (1 : ℝ) < q := by
    show (1 : ℝ) < (Fintype.card F : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < q := lt_trans zero_lt_one hq_gt_one
  have hden_pos : 0 < 1 - q ^ (-((d : ℝ) - δ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq_gt_one (by linarith))
  have hfac_nn : 0 ≤ (C_F / (1 - q ^ (-((d : ℝ) - δ)))) * q ^ (-δ * (m : ℝ)) :=
    mul_nonneg (div_nonneg hCF hden_pos.le) (Real.rpow_nonneg hq_pos.le _)
  have hcard_le : (S_Q.card : ℝ) ≤ q ^ (h : ℝ) := by
    show (S_Q.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (h : ℝ)
    rw [Real.rpow_natCast]
    exact_mod_cast hSQ
  calc
    |(∑ Q ∈ S_Q, ∑ x ∈ ratSet F Q h, μ x) - (S_Q.card : ℝ) * q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))|
        ≤ (S_Q.card : ℝ) * ((C_F / (1 - q ^ (-((d : ℝ) - δ)))) * q ^ (-δ * (m : ℝ))) :=
          theorem4a_function_field_rational_counting F hm hhm μ C_F δ hCF hδd hμ1 hdecay S_Q
    _ ≤ q ^ (h : ℝ) * ((C_F / (1 - q ^ (-((d : ℝ) - δ)))) * q ^ (-δ * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_le hfac_nn
    _ = (C_F / (1 - q ^ (-((d : ℝ) - δ)))) * (q ^ (h : ℝ) * q ^ (-δ * (m : ℝ))) := by ring
    _ = (C_F / (1 - q ^ (-((d : ℝ) - δ)))) * q ^ ((h : ℝ) - δ * (m : ℝ)) := by
          rw [← Real.rpow_add hq_pos]
          congr 2
          ring

/-- **Supercritical Relative-Error Decay (Breaking the Trivial Scale `m = h`)**:
whenever `m ≤ (d / (d - δ) - ε) * h` (with `δ < d`), the relative counting error for EVERY
unit denominator `Q` decays exponentially as `O(|F|^{-ε (d - δ) h})`. -/
theorem theorem4a_relative_error_vanishes
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m d h : ℕ} (hm : 0 < m) (hhm : h ≤ m)
    (μ : (Fin d → TruncPoly F m) → ℝ)
    (C_F δ ε : ℝ) (hCF : 0 ≤ C_F) (hδd : δ < (d : ℝ))
    (hm_thresh : (m : ℝ) ≤ ((d : ℝ) / ((d : ℝ) - δ) - ε) * (h : ℝ))
    (hμ1 : ∑ x : Fin d → TruncPoly F m, μ x = 1)
    (hdecay : ∀ r : ℕ, 1 ≤ r → r ≤ m → ∀ ξ : Fin d → TruncPoly F m,
      freqScale ξ = r →
      ‖vecDFT F m hm (fun x => (μ x : ℂ)) ξ‖ ≤ C_F * (Fintype.card F : ℝ) ^ (-δ * (r : ℝ)))
    (Q : (TruncPoly F m)ˣ) :
    |(∑ x ∈ ratSet F Q h, μ x) /
          (Fintype.card F : ℝ) ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ)) - 1| ≤
      (C_F / (1 - (Fintype.card F : ℝ) ^ (-((d : ℝ) - δ)))) *
        (Fintype.card F : ℝ) ^ (-ε * ((d : ℝ) - δ) * (h : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt_one : (1 : ℝ) < q := by
    show (1 : ℝ) < (Fintype.card F : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < q := lt_trans zero_lt_one hq_gt_one
  have hmain_pos : 0 < q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ)) := Real.rpow_pos_of_pos hq_pos _
  have hden_pos : 0 < 1 - q ^ (-((d : ℝ) - δ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq_gt_one (by linarith))
  have hbase := theorem4a_single_denom_counting F hm hhm μ C_F δ hCF hδd hμ1 hdecay Q
  have hdiv :
      |(∑ x ∈ ratSet F Q h, μ x) / q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ)) - 1| =
        |(∑ x ∈ ratSet F Q h, μ x) - q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))| /
          q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ)) := by
    calc
      |(∑ x ∈ ratSet F Q h, μ x) / q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ)) - 1|
          = |((∑ x ∈ ratSet F Q h, μ x) - q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))) /
              q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))| := by
            rw [sub_div, div_self hmain_pos.ne']
      _ = |(∑ x ∈ ratSet F Q h, μ x) - q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))| /
            q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ)) := by
            rw [abs_div, abs_of_pos hmain_pos]
  have hexp_le :
      -δ * (m : ℝ) - -(d : ℝ) * ((m - h : ℕ) : ℝ) ≤ -ε * ((d : ℝ) - δ) * (h : ℝ) := by
    have hmh : ((m - h : ℕ) : ℝ) = (m : ℝ) - (h : ℝ) := Nat.cast_sub hhm
    have hdδ_pos : 0 < (d : ℝ) - δ := sub_pos.mpr hδd
    have hmul := mul_le_mul_of_nonneg_left hm_thresh hdδ_pos.le
    have hsimp : ((d : ℝ) - δ) * (((d : ℝ) / ((d : ℝ) - δ) - ε) * (h : ℝ)) =
        (d : ℝ) * (h : ℝ) - ε * ((d : ℝ) - δ) * (h : ℝ) := by
      field_simp [hdδ_pos.ne']
    rw [hsimp] at hmul
    rw [hmh]
    linarith
  rw [hdiv]
  calc
    |(∑ x ∈ ratSet F Q h, μ x) - q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))| /
          q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))
        ≤ ((C_F / (1 - q ^ (-((d : ℝ) - δ)))) * q ^ (-δ * (m : ℝ))) /
            q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hbase hmain_pos.le
    _ = (C_F / (1 - q ^ (-((d : ℝ) - δ)))) *
          (q ^ (-δ * (m : ℝ)) / q ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))) := by
          rw [mul_div_assoc]
    _ = (C_F / (1 - q ^ (-((d : ℝ) - δ)))) *
          q ^ (-δ * (m : ℝ) - -(d : ℝ) * ((m - h : ℕ) : ℝ)) := by
          rw [← Real.rpow_sub hq_pos]
    _ ≤ (C_F / (1 - q ^ (-((d : ℝ) - δ)))) * q ^ (-ε * ((d : ℝ) - δ) * (h : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hq_gt_one.le hexp_le)
            (div_nonneg hCF hden_pos.le)

/-- **Supercritical Relative-Error Decay for Any Nonempty Denominator Family `S_Q`**. -/
theorem theorem4a_family_relative_error_vanishes
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m d h : ℕ} (hm : 0 < m) (hhm : h ≤ m)
    (μ : (Fin d → TruncPoly F m) → ℝ)
    (C_F δ ε : ℝ) (hCF : 0 ≤ C_F) (hδd : δ < (d : ℝ))
    (hm_thresh : (m : ℝ) ≤ ((d : ℝ) / ((d : ℝ) - δ) - ε) * (h : ℝ))
    (hμ1 : ∑ x : Fin d → TruncPoly F m, μ x = 1)
    (hdecay : ∀ r : ℕ, 1 ≤ r → r ≤ m → ∀ ξ : Fin d → TruncPoly F m,
      freqScale ξ = r →
      ‖vecDFT F m hm (fun x => (μ x : ℂ)) ξ‖ ≤ C_F * (Fintype.card F : ℝ) ^ (-δ * (r : ℝ)))
    (S_Q : Finset (TruncPoly F m)ˣ) (hSQ_ne : S_Q.Nonempty) :
    |(∑ Q ∈ S_Q, ∑ x ∈ ratSet F Q h, μ x) /
          ((S_Q.card : ℝ) * (Fintype.card F : ℝ) ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))) - 1| ≤
      (C_F / (1 - (Fintype.card F : ℝ) ^ (-((d : ℝ) - δ)))) *
        (Fintype.card F : ℝ) ^ (-ε * ((d : ℝ) - δ) * (h : ℝ)) := by
  set M : ℝ := (Fintype.card F : ℝ) ^ (-(d : ℝ) * ((m - h : ℕ) : ℝ))
  have hcard_pos : (0 : ℝ) < (S_Q.card : ℝ) := Nat.cast_pos.mpr hSQ_ne.card_pos
  have hrew :
      (∑ Q ∈ S_Q, ∑ x ∈ ratSet F Q h, μ x) / ((S_Q.card : ℝ) * M) - 1 =
        (∑ Q ∈ S_Q, ((∑ x ∈ ratSet F Q h, μ x) / M - 1)) / (S_Q.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div,
      sub_div, div_div, mul_comm M (S_Q.card : ℝ), div_self hcard_pos.ne']
  rw [hrew, abs_div, abs_of_pos hcard_pos, div_le_iff₀ hcard_pos]
  calc
    |∑ Q ∈ S_Q, ((∑ x ∈ ratSet F Q h, μ x) / M - 1)|
        ≤ ∑ Q ∈ S_Q, |(∑ x ∈ ratSet F Q h, μ x) / M - 1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _Q ∈ S_Q,
          ((C_F / (1 - (Fintype.card F : ℝ) ^ (-((d : ℝ) - δ)))) *
            (Fintype.card F : ℝ) ^ (-ε * ((d : ℝ) - δ) * (h : ℝ))) :=
          Finset.sum_le_sum fun Q _ =>
            theorem4a_relative_error_vanishes F hm hhm μ C_F δ ε hCF hδd hm_thresh hμ1 hdecay Q
    _ = ((C_F / (1 - (Fintype.card F : ℝ) ^ (-((d : ℝ) - δ)))) *
          (Fintype.card F : ℝ) ^ (-ε * ((d : ℝ) - δ) * (h : ℝ))) * (S_Q.card : ℝ) := by
          simp [mul_comm]

end Theorem4a

/-! ## Section 4: Corollary 3 — `L²` Davenport–Erdős–LeVeque Criterion -/

section Corollary3DEL

/-- **Corollary 3 (`L²` Davenport–Erdős–LeVeque Mean-Square Bound)**:
for any finite space `X`, nonnegative sub-probability measure `μ : X → ℝ`, sequence
`f : ℕ → X → ℂ` with `‖f n x‖ ≤ 1`, and geometric off-diagonal pair correlation decay
`‖∑ x, μ x * f m x * conj (f n x)‖ ≤ C * ρ^(n - m)` (`m < n`, `0 ≤ C`, `0 ≤ ρ < 1`):
`∑ x, μ x * ‖(1 / N) ∑_{n < N} f n x‖² ≤ (1 / N) * (1 + 2 C ρ / (1 - ρ))`. -/
theorem cor3_del_l2_mean_square_bound
    {X : Type*} [Fintype X]
    (μ : X → ℝ) (f : ℕ → X → ℂ) (C ρ : ℝ) (N : ℕ)
    (hN : 0 < N)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x : X, μ x ≤ 1)
    (hf : ∀ n x, ‖f n x‖ ≤ 1)
    (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcorr : ∀ m n : ℕ, m < n →
      ‖∑ x : X, (μ x : ℂ) * f m x * starRingEnd ℂ (f n x)‖ ≤ C * ρ ^ (n - m)) :
    ∑ x : X, μ x * ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, f n x‖ ^ 2 ≤
      (1 / (N : ℝ)) * (1 + 2 * C * ρ / (1 - ρ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let S : ℕ → ℕ → ℂ := fun m n => ∑ x : X, (μ x : ℂ) * f m x * starRingEnd ℂ (f n x)
  -- Step 1: Complex second-moment identity `∑ x, μ x * ‖∑ f_n x‖² = ∑ m, ∑ n, S m n`.
  have hms_c :
      ((∑ x : X, μ x * ‖∑ n ∈ Finset.range N, f n x‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, S m n := by
    have hterm (x : X) :
        ((μ x * ‖∑ n ∈ Finset.range N, f n x‖ ^ 2 : ℝ) : ℂ) =
          ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (μ x : ℂ) * f m x * starRingEnd ℂ (f n x) := by
      have hsq : ((‖∑ n ∈ Finset.range N, f n x‖ ^ 2 : ℝ) : ℂ) =
          (∑ m ∈ Finset.range N, f m x) * starRingEnd ℂ (∑ n ∈ Finset.range N, f n x) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul, hsq, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [Complex.ofReal_sum]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
  -- Step 2: Take norms to bound the real nonnegative LHS by `∑ m, ∑ n, ‖S m n‖`.
  have hms_nn : 0 ≤ ∑ x : X, μ x * ‖∑ n ∈ Finset.range N, f n x‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hμ0 x) (sq_nonneg _)
  have hms_le :
      ∑ x : X, μ x * ‖∑ n ∈ Finset.range N, f n x‖ ^ 2 ≤
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, ‖S m n‖ := by
    have hnorm := congrArg (fun z : ℂ => ‖z‖) hms_c
    rw [Complex.norm_real, Real.norm_of_nonneg hms_nn] at hnorm
    rw [hnorm]
    calc
      ‖∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, S m n‖
          ≤ ∑ m ∈ Finset.range N, ‖∑ n ∈ Finset.range N, S m n‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, ‖S m n‖ :=
            Finset.sum_le_sum fun m _ => norm_sum_le _ _
  -- Step 3: Symmetry `‖S n m‖ = ‖S m n‖` and diagonal bound `‖S m m‖ ≤ 1`.
  have hsymm (m n : ℕ) : ‖S n m‖ = ‖S m n‖ := by
    have hconj : starRingEnd ℂ (S m n) = S n m := by
      dsimp only [S]
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [mul_assoc, mul_comm]
    rw [← hconj, RCLike.norm_conj]
  have hdiag (m : ℕ) : ‖S m m‖ ≤ 1 := by
    dsimp only [S]
    calc
      ‖∑ x : X, (μ x : ℂ) * f m x * starRingEnd ℂ (f m x)‖
          ≤ ∑ x : X, ‖(μ x : ℂ) * f m x * starRingEnd ℂ (f m x)‖ := norm_sum_le _ _
      _ ≤ ∑ x : X, μ x := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ0 x), RCLike.norm_conj]
            have h1 : ‖f m x‖ * ‖f m x‖ ≤ 1 := by
              nlinarith [hf m x, norm_nonneg (f m x)]
            nlinarith [hμ0 x]
      _ ≤ 1 := hμ1
  -- Step 4: Split the double sum into diagonal (`m = n`), upper (`m < n`), and lower (`n < m`).
  have hsplit_double :
      (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, ‖S m n‖) =
        (∑ m ∈ Finset.range N, ‖S m m‖) +
          2 * ∑ m ∈ Finset.range N, ∑ n ∈ (Finset.range N).filter (m < ·), ‖S m n‖ := by
    have hrow (m : ℕ) (hm : m ∈ Finset.range N) :
        (∑ n ∈ Finset.range N, ‖S m n‖) =
          ‖S m m‖ + (∑ n ∈ (Finset.range N).filter (m < ·), ‖S m n‖) +
            (∑ n ∈ (Finset.range N).filter (· < m), ‖S m n‖) := by
      have hne_split :
          (∑ n ∈ Finset.range N, ‖S m n‖) =
            ‖S m m‖ + ∑ n ∈ (Finset.range N).erase m, ‖S m n‖ :=
        (Finset.add_sum_erase _ _ hm).symm
      rw [hne_split, add_assoc]
      congr 1
      have hpart := (Finset.sum_filter_add_sum_filter_not ((Finset.range N).erase m)
        (fun n => m < n) (fun n => ‖S m n‖)).symm
      rw [hpart]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext n
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hn⟩, hlt⟩; exact ⟨hn, hlt⟩
        · rintro ⟨hn, hlt⟩; exact ⟨⟨by omega, hn⟩, hlt⟩
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext n
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hne, hn⟩, hnot⟩; exact ⟨hn, by omega⟩
        · rintro ⟨hn, hlt⟩; exact ⟨⟨by omega, hn⟩, by omega⟩
    have hlow_eq_up :
        (∑ m ∈ Finset.range N, ∑ n ∈ (Finset.range N).filter (· < m), ‖S m n‖) =
          ∑ m ∈ Finset.range N, ∑ n ∈ (Finset.range N).filter (m < ·), ‖S m n‖ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      rw [hsymm]
    calc
      (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, ‖S m n‖)
          = ∑ m ∈ Finset.range N,
              (‖S m m‖ + (∑ n ∈ (Finset.range N).filter (m < ·), ‖S m n‖) +
                (∑ n ∈ (Finset.range N).filter (· < m), ‖S m n‖)) :=
            Finset.sum_congr rfl fun m hm => hrow m hm
      _ = (∑ m ∈ Finset.range N, ‖S m m‖) +
            (∑ m ∈ Finset.range N, ∑ n ∈ (Finset.range N).filter (m < ·), ‖S m n‖) +
            (∑ m ∈ Finset.range N, ∑ n ∈ (Finset.range N).filter (· < m), ‖S m n‖) := by
            simp only [Finset.sum_add_distrib]
      _ = (∑ m ∈ Finset.range N, ‖S m m‖) +
            2 * ∑ m ∈ Finset.range N, ∑ n ∈ (Finset.range N).filter (m < ·), ‖S m n‖ := by
            rw [hlow_eq_up]; ring
  -- Step 5: Bound the upper-triangle geometric tail for each `m`.
  have hup_row (m : ℕ) :
      (∑ n ∈ (Finset.range N).filter (m < ·), ‖S m n‖) ≤ C * ρ / (1 - ρ) := by
    have h1 :
        (∑ n ∈ (Finset.range N).filter (m < ·), ‖S m n‖) ≤
          ∑ n ∈ (Finset.range N).filter (m < ·), C * ρ ^ (n - m) :=
      Finset.sum_le_sum fun n hn => hcorr m n (Finset.mem_filter.mp hn).2
    have h2 :
        (∑ n ∈ (Finset.range N).filter (m < ·), C * ρ ^ (n - m)) =
          (C * ρ) * ∑ j ∈ Finset.range (N - 1 - m), ρ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n - m - 1) ?_ ?_ ?_ ?_
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnN, hmn⟩
        have hlt := Finset.mem_range.mp hnN
        exact Finset.mem_range.mpr (by omega)
      · intro n₁ hn₁ n₂ hn₂ heq
        have h1 := (Finset.mem_filter.mp hn₁).2
        have h2 := (Finset.mem_filter.mp hn₂).2
        omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        refine ⟨m + j + 1,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro n hn
        have hmn := (Finset.mem_filter.mp hn).2
        have hpow : ρ ^ (n - m) = ρ * ρ ^ (n - m - 1) := by
          conv_lhs => rw [show n - m = (n - m - 1) + 1 by omega]
          rw [pow_succ']
        rw [hpow]
        ring
    calc
      ∑ n ∈ (Finset.range N).filter (m < ·), ‖S m n‖
          ≤ (C * ρ) * ∑ j ∈ Finset.range (N - 1 - m), ρ ^ j := h2 ▸ h1
      _ ≤ (C * ρ) * (1 / (1 - ρ)) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv_sub hρ0 hρ1 _) (mul_nonneg hC hρ0)
      _ = C * ρ / (1 - ρ) := by ring
  -- Step 6: Assemble the full bound and scale by `1 / N^2`.
  have htotal :
      ∑ x : X, μ x * ‖∑ n ∈ Finset.range N, f n x‖ ^ 2 ≤
        (N : ℝ) * (1 + 2 * C * ρ / (1 - ρ)) := by
    calc
      ∑ x : X, μ x * ‖∑ n ∈ Finset.range N, f n x‖ ^ 2
          ≤ (∑ m ∈ Finset.range N, ‖S m m‖) +
              2 * ∑ m ∈ Finset.range N, ∑ n ∈ (Finset.range N).filter (m < ·), ‖S m n‖ :=
            hsplit_double ▸ hms_le
      _ ≤ (∑ _m ∈ Finset.range N, (1 : ℝ)) +
            2 * ∑ _m ∈ Finset.range N, (C * ρ / (1 - ρ)) := by
            gcongr with m _ m _
            · exact hdiag m
            · exact hup_row m
      _ = (N : ℝ) * (1 + 2 * C * ρ / (1 - ρ)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
  have hscale :
      (∑ x : X, μ x * ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, f n x‖ ^ 2) =
        ((N : ℝ) ^ 2)⁻¹ * ∑ x : X, μ x * ‖∑ n ∈ Finset.range N, f n x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    ring
  rw [hscale]
  calc
    ((N : ℝ) ^ 2)⁻¹ * ∑ x : X, μ x * ‖∑ n ∈ Finset.range N, f n x‖ ^ 2
        ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * (1 + 2 * C * ρ / (1 - ρ))) :=
          mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr (sq_nonneg _))
    _ = (1 / (N : ℝ)) * (1 + 2 * C * ρ / (1 - ρ)) := by
          field_simp [hN_pos.ne']

/-- Specialization of Corollary 3 along squares `N = (k + 1)^2`, yielding an `O(1 / (k + 1)^2)`
summable `L²` bound for the Borel–Cantelli almost-sure normality step. -/
theorem cor3_del_l2_squares_bound
    {X : Type*} [Fintype X]
    (μ : X → ℝ) (f : ℕ → X → ℂ) (C ρ : ℝ) (k : ℕ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x : X, μ x ≤ 1)
    (hf : ∀ n x, ‖f n x‖ ≤ 1)
    (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcorr : ∀ m n : ℕ, m < n →
      ‖∑ x : X, (μ x : ℂ) * f m x * starRingEnd ℂ (f n x)‖ ≤ C * ρ ^ (n - m)) :
    ∑ x : X, μ x * ‖((((k + 1) ^ 2 : ℕ) : ℂ)⁻¹) * ∑ n ∈ Finset.range ((k + 1) ^ 2), f n x‖ ^ 2 ≤
      (1 + 2 * C * ρ / (1 - ρ)) / ((k + 1 : ℝ) ^ 2) := by
  have h := cor3_del_l2_mean_square_bound μ f C ρ ((k + 1) ^ 2) (by positivity)
    hμ0 hμ1 hf hC hρ0 hρ1 hcorr
  simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_comm] using h

/-- Direct specialization of Corollary 3 to a sequence of characters `vecChar F m hm (ξ n)`
on `(TruncPoly F m)^d` whose difference frequencies satisfy geometric Fourier decay. -/
theorem cor3_del_vecChar_mean_square_bound
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m d : ℕ} (hm : 0 < m)
    (μ : (Fin d → TruncPoly F m) → ℝ)
    (ξ : ℕ → Fin d → TruncPoly F m)
    (C ρ : ℝ) (N : ℕ) (hN : 0 < N)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x : Fin d → TruncPoly F m, μ x ≤ 1)
    (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hdecay : ∀ i j : ℕ, i < j →
      ‖vecDFT F m hm (fun x => (μ x : ℂ)) (ξ i - ξ j)‖ ≤ C * ρ ^ (j - i)) :
    ∑ x : Fin d → TruncPoly F m,
        μ x * ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, vecChar F m hm (ξ n) x‖ ^ 2 ≤
      (1 / (N : ℝ)) * (1 + 2 * C * ρ / (1 - ρ)) := by
  refine cor3_del_l2_mean_square_bound μ (fun n x => vecChar F m hm (ξ n) x) C ρ N hN
    hμ0 hμ1 (fun n x => (vecChar_norm F m hm (ξ n) x).le) hC hρ0 hρ1 ?_
  intro i j hij
  have heq :
      (∑ x : Fin d → TruncPoly F m,
          (μ x : ℂ) * vecChar F m hm (ξ i) x * starRingEnd ℂ (vecChar F m hm (ξ j) x)) =
        vecDFT F m hm (fun x => (μ x : ℂ)) (ξ i - ξ j) := by
    unfold vecDFT
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [vecChar_sub_left, mul_assoc]
  rw [heq]
  exact hdecay i j hij

end Corollary3DEL

end CharpSelfAffine
