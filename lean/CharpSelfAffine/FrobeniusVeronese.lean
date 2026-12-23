module

public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic

@[expose] public section

namespace CharpSelfAffine

open scoped Matrix

/-!
# Frobenius-Truncated Veronese Representations and Subfield Dichotomy

This self-contained module formalizes:
1. The inseparable-vs-separable subfield dichotomy for fields `F` of prime
   characteristic `p` with `[F : F^p] = p`.
2. The universal Frobenius-truncated degree-`p` Veronese representation
   `gammaPowMat` for all primes `p` and all dimensions `d`, its exact
   block-lower-triangular structure with Frobenius top-left block, invariance
   of the `F^p`-subspace `frobTruncSubspace`, the exact hyperplane criterion
   for `F^p`, and cross-ratio bilinear factorization.
3. The separable-branch Galois tensor representation `galoisTensorRep` and
   its exact hyperplane fixing criterion.
4. Concrete characteristic-2 witnesses: the explicit 4×4 representation
   `rhoE_d2_p2` over `E[u]/(u^2 = t_val)` and the Steinberg `d = 4, p = 2`
   off-support trapping vs. dual-support escape witnesses.
-/

/-! ## Section 1: Inseparable vs. Separable Subfield Dichotomy -/

/-- The Frobenius subfield `F^p` of a field `F` of prime characteristic `p`. -/
def frobSubfield (F : Type*) [Field F] (p : ℕ) [CharP F p] [Fact p.Prime] : Subfield F :=
  (frobenius F p).fieldRange

/-- The `k`-fold iterate of the Frobenius endomorphism `x ↦ x^(p^k)`. -/
def frobIterHom (F : Type*) [Field F] (p : ℕ) [CharP F p] [Fact p.Prime] : ℕ → (F →+* F)
  | 0 => RingHom.id F
  | k + 1 => (frobenius F p).comp (frobIterHom F p k)

lemma frobIterHom_apply {F : Type*} [Field F] {p : ℕ} [CharP F p] [Fact p.Prime]
    (k : ℕ) (x : F) :
    frobIterHom F p k x = x ^ (p ^ k) := by
  induction k with
  | zero => simp [frobIterHom]
  | succ k ih =>
    simp only [frobIterHom, RingHom.comp_apply, frobenius_def, ih, ← pow_mul, pow_succ]

/-- The iterated Frobenius subfield `F^(p^k)`. -/
def frobIterSubfield (F : Type*) [Field F] (p : ℕ) [CharP F p] [Fact p.Prime] (k : ℕ) :
    Subfield F :=
  (frobIterHom F p k).fieldRange

lemma mem_frobSubfield_iff {F : Type*} [Field F] {p : ℕ} [CharP F p] [Fact p.Prime] {x : F} :
    x ∈ frobSubfield F p ↔ ∃ y : F, y ^ p = x := by
  simp [frobSubfield, RingHom.mem_fieldRange, frobenius_def]

lemma pow_mem_frobSubfield {F : Type*} [Field F] {p : ℕ} [CharP F p] [Fact p.Prime] (x : F) :
    x ^ p ∈ frobSubfield F p :=
  mem_frobSubfield_iff.mpr ⟨x, rfl⟩

lemma mem_frobIterSubfield_iff {F : Type*} [Field F] {p : ℕ} [CharP F p] [Fact p.Prime]
    {k : ℕ} {x : F} :
    x ∈ frobIterSubfield F p k ↔ ∃ y : F, y ^ (p ^ k) = x := by
  simp [frobIterSubfield, RingHom.mem_fieldRange, frobIterHom_apply]

lemma frobIterSubfield_one (F : Type*) [Field F] (p : ℕ) [CharP F p] [Fact p.Prime] :
    frobIterSubfield F p 1 = frobSubfield F p := by
  ext x
  simp [mem_frobIterSubfield_iff, mem_frobSubfield_iff]

private lemma linearIndependent_one_pair {F : Type*} [Field F] {K : Subfield F}
    {x : F} (hx : x ∉ K) :
    LinearIndependent K ![((1 : F)), x] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : F) + (g 1 : F) * x = 0 := by
    have h0 := hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Subfield.smul_def, smul_eq_mul, mul_one] at h0
    exact h0
  have hg1 : g 1 = 0 := by
    by_contra hne
    have hneF : (g 1 : F) ≠ 0 := by
      intro h0
      exact hne (Subtype.ext h0)
    have hx_eq : x = -((g 1 : F)⁻¹ * (g 0 : F)) := by
      have h1 : (g 1 : F) * x = -(g 0 : F) := eq_neg_of_add_eq_zero_right hsum
      calc
        x = (g 1 : F)⁻¹ * ((g 1 : F) * x) := by rw [inv_mul_cancel_left₀ hneF]
        _ = (g 1 : F)⁻¹ * -(g 0 : F) := by rw [h1]
        _ = -((g 1 : F)⁻¹ * (g 0 : F)) := by ring
    apply hx
    rw [hx_eq]
    exact K.neg_mem (K.mul_mem (K.inv_mem (g 1).2) (g 0).2)
  have hg0 : g 0 = 0 := by
    have h0 : (g 0 : F) = 0 := by
      simpa [hg1] using hsum
    exact Subtype.ext h0
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

private lemma eq_top_of_finrank_eq_one {F : Type*} [Field F] {L : Subfield F}
    (hfin : Module.finrank L F = 1) : L = ⊤ := by
  have : FiniteDimensional L F := Module.finite_of_finrank_pos (by omega)
  rw [eq_top_iff]
  intro x _
  by_contra hx
  have hli := linearIndependent_one_pair hx
  have hle : Fintype.card (Fin 2) ≤ Module.finrank L F := hli.fintype_card_le_finrank
  simp [hfin] at hle

private lemma eq_top_of_gt_prime_degree {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    {K L : Subfield F} (hdeg : Module.finrank K F = p) (hKL : K < L) : L = ⊤ := by
  have hle : K ≤ L := hKL.le
  let _ : Algebra K L := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower K L F := ⟨fun k l x => mul_assoc (k : F) (l : F) x⟩
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : FiniteDimensional K F := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional L F :=
    Module.Finite.of_restrictScalars_finite K L F
  have _ : FiniteDimensional K L := by
    let f : L →ₗ[K] F :=
      { toFun := Subtype.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_injective f Subtype.val_injective
  have htower : Module.finrank K L * Module.finrank L F = p := by
    rw [Module.finrank_mul_finrank K L F, hdeg]
  have hdvd : Module.finrank K L ∣ p := ⟨Module.finrank L F, htower.symm⟩
  have htwo_le : 2 ≤ Module.finrank K L := by
    obtain ⟨x, hxL, hxK⟩ := IsConcreteLE.exists_of_lt hKL
    have hliF : LinearIndependent K ![((1 : F)), x] := linearIndependent_one_pair hxK
    have hsmul : ∀ (k : K) (y : L), ((k • y : L) : F) = k • (y : F) := by
      intro k y
      change ((Subfield.inclusion hle k) * y : L).1 = (k : F) * (y : F)
      rfl
    have hliL : LinearIndependent K ![((1 : L)), ⟨x, hxL⟩] := by
      rw [Fintype.linearIndependent_iff] at hliF ⊢
      intro g hg
      apply hliF g
      have hval := congrArg Subtype.val hg
      simpa [Fin.sum_univ_two, hsmul] using hval
    have hle2 : Fintype.card (Fin 2) ≤ Module.finrank K L := hliL.fintype_card_le_finrank
    simpa using hle2
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · omega
  · have hLF_one : Module.finrank L F = 1 := by
      have : p * Module.finrank L F = p * 1 := by simpa [hp_eq] using htower
      exact Nat.eq_of_mul_eq_mul_left hp_pos this
    exact eq_top_of_finrank_eq_one hLF_one

private lemma sup_frobIterSubfield_eq_top {F : Type*} [Field F] {p : ℕ}
    [CharP F p] [Fact p.Prime] {M : Subfield F} (h1 : M ⊔ frobSubfield F p = ⊤) (k : ℕ) :
    M ⊔ frobIterSubfield F p k = ⊤ := by
  induction k with
  | zero =>
    rw [eq_top_iff]
    intro x _
    exact IsConcreteLE.le_iff.mp le_sup_right (mem_frobIterSubfield_iff.mpr ⟨x, by simp⟩)
  | succ k ih =>
    set S : Subfield F := M ⊔ frobIterSubfield F p (k + 1)
    have hcomap : M ⊔ frobIterSubfield F p k ≤ S.comap (frobenius F p) := by
      refine sup_le ?_ ?_
      · intro m hm
        change frobenius F p m ∈ S
        rw [frobenius_def]
        exact IsConcreteLE.le_iff.mp le_sup_left (M.pow_mem hm p)
      · intro z hz
        change frobenius F p z ∈ S
        rw [mem_frobIterSubfield_iff] at hz
        rcases hz with ⟨w, rfl⟩
        rw [frobenius_def, ← pow_mul, ← pow_succ]
        exact IsConcreteLE.le_iff.mp le_sup_right (mem_frobIterSubfield_iff.mpr ⟨w, rfl⟩)
    have hfrob_le : frobSubfield F p ≤ S := by
      intro y hy
      rw [mem_frobSubfield_iff] at hy
      rcases hy with ⟨x, rfl⟩
      have hx : x ∈ S.comap (frobenius F p) := hcomap (by rw [ih]; trivial)
      simpa [frobenius_def] using hx
    have htop_le : (⊤ : Subfield F) ≤ S := by
      rw [← h1]
      exact sup_le le_sup_left hfrob_le
    exact top_unique htop_le

/-- If `F / M` is purely inseparable of finite exponent and `[F : F^p] = p` with `M < ⊤`,
then `M ≤ F^p` (and hence any `E ≤ M` satisfies `E ≤ F^p`). -/
theorem purely_inseparable_le_frobSubfield
    {F : Type*} [Field F] {p : ℕ} [CharP F p] [Fact p.Prime]
    (hdeg : Module.finrank (frobSubfield F p) F = p)
    (E M : Subfield F) (hEM : E ≤ M) (hM : M < ⊤)
    (hinsep : ∃ r : ℕ, ∀ x : F, x ^ (p ^ r) ∈ M) :
    M ≤ frobSubfield F p ∧ E ≤ frobSubfield F p := by
  have hMle : M ≤ frobSubfield F p := by
    by_contra hnot
    have hlt : frobSubfield F p < M ⊔ frobSubfield F p :=
      lt_of_le_of_ne le_sup_right (fun heq => hnot (heq ▸ le_sup_left))
    have hsup1 : M ⊔ frobSubfield F p = ⊤ := eq_top_of_gt_prime_degree hdeg hlt
    rcases hinsep with ⟨r, hr⟩
    have hsupr : M ⊔ frobIterSubfield F p r = ⊤ := sup_frobIterSubfield_eq_top hsup1 r
    have hfr_le : frobIterSubfield F p r ≤ M := by
      intro y hy
      rw [mem_frobIterSubfield_iff] at hy
      rcases hy with ⟨x, rfl⟩
      exact hr x
    have hMeq : M = ⊤ := by
      simpa [sup_eq_left.mpr hfr_le] using hsupr
    exact hM.ne hMeq
  exact ⟨hMle, hEM.trans hMle⟩

/-- Exact inseparable-vs-separable subfield dichotomy when `[F : F^p] = p`:
for any proper subfield `M < ⊤` containing `E`, either `M ≤ F^p` (and `E ≤ F^p`),
or `F / M` is not purely inseparable of any finite exponent `r`. -/
theorem subfield_dichotomy_inseparable_or_separable
    {F : Type*} [Field F] {p : ℕ} [CharP F p] [Fact p.Prime]
    (hdeg : Module.finrank (frobSubfield F p) F = p)
    (E M : Subfield F) (hEM : E ≤ M) (hM : M < ⊤) :
    (M ≤ frobSubfield F p ∧ E ≤ frobSubfield F p) ∨
      (∀ r : ℕ, ∃ x : F, x ^ (p ^ r) ∉ M) := by
  by_cases hinsep : ∃ r : ℕ, ∀ x : F, x ^ (p ^ r) ∈ M
  · exact Or.inl (purely_inseparable_le_frobSubfield hdeg E M hEM hM hinsep)
  · push Not at hinsep
    exact Or.inr hinsep

/-! ## Section 2: Universal Frobenius-Truncated Degree-`p` Veronese Representation -/

/-- Multi-indices `α : Fin d → ℕ` of total degree `p`. -/
abbrev DegP (d p : ℕ) := { α : Fin d → ℕ // ∑ i : Fin d, α i = p }

/-- Explicit equivalence placing `DegP d p` inside the finite type `Fin d → Fin (p + 1)`. -/
def degPEquivFin (d p : ℕ) :
    DegP d p ≃ { β : Fin d → Fin (p + 1) // ∑ i : Fin d, (β i : ℕ) = p } where
  toFun α :=
    ⟨fun i =>
      ⟨α.1 i, Nat.lt_succ_of_le
        (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) α.2.le)⟩,
      α.2⟩
  invFun β := ⟨fun i => (β.1 i : ℕ), β.2⟩
  left_inv α := by ext i; rfl
  right_inv β := by ext i; rfl

instance instFintypeDegP (d p : ℕ) : Fintype (DegP d p) :=
  Fintype.ofEquiv _ (degPEquivFin d p).symm

/-- The pure multi-index with `p` in coordinate `i` and `0` elsewhere. -/
def pureIdx {d p : ℕ} (i : Fin d) : DegP d p :=
  ⟨fun j => if j = i then p else 0, by simp⟩

/-- Predicate asserting that a multi-index is pure (`p` in one coordinate, `0` elsewhere). -/
def IsPure {d p : ℕ} (α : DegP d p) : Prop :=
  ∃ i : Fin d, α = pureIdx i

lemma pureIdx_injective {d p : ℕ} (hp : p ≠ 0) : Function.Injective (@pureIdx d p) := by
  intro i j hij
  have hval : (pureIdx (p := p) i).1 i = (pureIdx (p := p) j).1 i :=
    congrFun (congrArg Subtype.val hij) i
  simp only [pureIdx, ↓reduceIte] at hval
  by_contra hne
  simp [hne] at hval
  exact hp hval

/-- Convert a degree-`p` multi-index to a finitely supported exponent vector `Fin d →₀ ℕ`. -/
noncomputable def degPToFinsupp {d p : ℕ} (α : DegP d p) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm α.1

lemma degPToFinsupp_apply {d p : ℕ} (α : DegP d p) (i : Fin d) :
    degPToFinsupp α i = α.1 i := rfl

lemma degPToFinsupp_injective {d p : ℕ} : Function.Injective (@degPToFinsupp d p) := by
  intro α β h
  ext i
  exact congrFun (congrArg DFunLike.coe h) i

lemma degPToFinsupp_sum {d p : ℕ} (α : DegP d p) :
    (degPToFinsupp α).sum (fun _ k => k) = p := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact α.2

/-- Degree-`p` Veronese monomial evaluation map `z ↦ (∏ i, z i ^ α i)_α`. -/
def veroneseMap {F : Type*} [CommSemiring F] {d p : ℕ} (z : Fin d → F) : DegP d p → F :=
  fun α => ∏ i : Fin d, z i ^ α.1 i

/-- Linear form `∑ j, g i j * X j` in `MvPolynomial (Fin d) F`. -/
noncomputable def linSubstPoly {F : Type*} [CommSemiring F] {d : ℕ}
    (g : Matrix (Fin d) (Fin d) F) (i : Fin d) : MvPolynomial (Fin d) F :=
  ∑ j : Fin d, MvPolynomial.C (g i j) * MvPolynomial.X j

/-- Image of the monomial `X^α` under the linear substitution `X i ↦ ∑ j, g i j * X j`. -/
noncomputable def degPMonomialImage {F : Type*} [CommSemiring F] {d p : ℕ}
    (g : Matrix (Fin d) (Fin d) F) (α : DegP d p) : MvPolynomial (Fin d) F :=
  ∏ i : Fin d, (linSubstPoly g i) ^ α.1 i

/-- Canonical degree-`p` symmetric power matrix representation `Γ_p(g)`. -/
noncomputable def gammaPowMat {F : Type*} [CommSemiring F] {d p : ℕ}
    (g : Matrix (Fin d) (Fin d) F) : Matrix (DegP d p) (DegP d p) F :=
  fun α β => (degPMonomialImage g α).coeff (degPToFinsupp β)

lemma linSubstPoly_isHomogeneous {F : Type*} [CommSemiring F] {d : ℕ}
    (g : Matrix (Fin d) (Fin d) F) (i : Fin d) :
    (linSubstPoly g i).IsHomogeneous 1 := by
  unfold linSubstPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun j _ => ?_)
  simpa using (MvPolynomial.isHomogeneous_C (Fin d) (g i j)).mul (MvPolynomial.isHomogeneous_X F j)

lemma degPMonomialImage_isHomogeneous {F : Type*} [CommSemiring F] {d p : ℕ}
    (g : Matrix (Fin d) (Fin d) F) (α : DegP d p) :
    (degPMonomialImage g α).IsHomogeneous p := by
  unfold degPMonomialImage
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i => (linSubstPoly g i) ^ α.1 i) (fun i => α.1 i)
    (fun i _ => by simpa using (linSubstPoly_isHomogeneous g i).pow (α.1 i))
  simpa [α.2] using h

lemma homog_degP_eq_sum {F : Type*} [CommSemiring F] {d p : ℕ}
    {P : MvPolynomial (Fin d) F} (hP : P.IsHomogeneous p) :
    P = ∑ β : DegP d p,
      MvPolynomial.monomial (degPToFinsupp β) (P.coeff (degPToFinsupp β)) := by
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : ∑ i : Fin d, m i = p
  · let β0 : DegP d p := ⟨fun i => m i, hm⟩
    have hβ0 : degPToFinsupp β0 = m := by
      ext i
      rfl
    rw [Finset.sum_eq_single β0]
    · simp [hβ0]
    · intro β _ hne
      have hne' : degPToFinsupp β ≠ m := fun heq =>
        hne (degPToFinsupp_injective (heq.trans hβ0.symm))
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_univ β0) hmem
  · have hzero : P.coeff m = 0 := by
      apply hP.coeff_eq_zero
      rw [Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
      exact hm
    rw [hzero]
    symm
    refine Finset.sum_eq_zero (fun β _ => ?_)
    have hne : degPToFinsupp β ≠ m := by
      intro heq
      apply hm
      have hsum : ∑ i : Fin d, degPToFinsupp β i = ∑ i : Fin d, m i := by
        congr 1; ext i; exact congrFun (congrArg DFunLike.coe heq) i
      exact hsum.symm.trans β.2
    simp [hne]

lemma degPMonomialImage_eq_sum {F : Type*} [CommSemiring F] {d p : ℕ}
    (g : Matrix (Fin d) (Fin d) F) (α : DegP d p) :
    degPMonomialImage g α =
      ∑ β : DegP d p, MvPolynomial.monomial (degPToFinsupp β) (gammaPowMat g α β) :=
  homog_degP_eq_sum (degPMonomialImage_isHomogeneous g α)

lemma eval_monomial_degP {F : Type*} [CommSemiring F] {d p : ℕ}
    (z : Fin d → F) (β : DegP d p) (c : F) :
    MvPolynomial.eval z (MvPolynomial.monomial (degPToFinsupp β) c) =
      c * veroneseMap z β := by
  rw [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

/-- Exact intertwining of `gammaPowMat g` with the degree-`p` Veronese map. -/
theorem gammaPowMat_intertwines {F : Type*} [CommSemiring F] {d p : ℕ}
    (g : Matrix (Fin d) (Fin d) F) (z : Fin d → F) :
    gammaPowMat (p := p) g *ᵥ veroneseMap (p := p) z = veroneseMap (p := p) (g *ᵥ z) := by
  ext α
  have h1 := congrArg (MvPolynomial.eval z) (degPMonomialImage_eq_sum g α)
  rw [map_sum] at h1
  simp only [eval_monomial_degP] at h1
  have hlhs : MvPolynomial.eval z (degPMonomialImage g α) = veroneseMap (g *ᵥ z) α := by
    simp only [degPMonomialImage, linSubstPoly, map_prod, map_pow, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, veroneseMap, Matrix.mulVec, dotProduct]
  rw [hlhs] at h1
  exact h1.symm

/-- `gammaPowMat` sends the identity matrix to the identity matrix. -/
theorem gammaPowMat_one {F : Type*} [CommSemiring F] {d p : ℕ} :
    gammaPowMat (F := F) (d := d) (p := p) (1 : Matrix (Fin d) (Fin d) F) = 1 := by
  ext α β
  have hlin : ∀ i : Fin d, linSubstPoly (1 : Matrix (Fin d) (Fin d) F) i = MvPolynomial.X i := by
    intro i
    simp [linSubstPoly, Matrix.one_apply]
  have himg : degPMonomialImage (1 : Matrix (Fin d) (Fin d) F) α =
      MvPolynomial.monomial (degPToFinsupp α) 1 := by
    simp only [degPMonomialImage, hlin]
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  rw [gammaPowMat, himg, MvPolynomial.coeff_monomial, Matrix.one_apply]
  by_cases h : α = β
  · subst h; simp
  · have hne : degPToFinsupp α ≠ degPToFinsupp β := fun heq => h (degPToFinsupp_injective heq)
    simp [h, hne]

/-- `gammaPowMat` is a multiplicative matrix representation for all `d, p` and commutative semirings `F`. -/
theorem gammaPowMat_mul {F : Type*} [CommSemiring F] {d p : ℕ}
    (g₁ g₂ : Matrix (Fin d) (Fin d) F) :
    gammaPowMat (p := p) (g₁ * g₂) = gammaPowMat (p := p) g₁ * gammaPowMat (p := p) g₂ := by
  let φ : MvPolynomial (Fin d) F →ₐ[F] MvPolynomial (Fin d) F :=
    MvPolynomial.aeval (linSubstPoly g₂)
  have hφ_lin : ∀ i : Fin d, φ (linSubstPoly g₁ i) = linSubstPoly (g₁ * g₂) i := by
    intro i
    simp only [φ, linSubstPoly, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_mul, ← map_sum]
    simp [Matrix.mul_apply]
  have hφ_img : ∀ α : DegP d p,
      φ (degPMonomialImage g₁ α) = degPMonomialImage (g₁ * g₂) α := by
    intro α
    simp only [degPMonomialImage, map_prod, map_pow, hφ_lin]
  have hφ_mon : ∀ γ : DegP d p, ∀ c : F,
      φ (MvPolynomial.monomial (degPToFinsupp γ) c) =
        MvPolynomial.C c * degPMonomialImage g₂ γ := by
    intro γ c
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [φ, degPMonomialImage, degPToFinsupp_apply]
  ext α β
  have heq := congrArg φ (degPMonomialImage_eq_sum g₁ α)
  rw [hφ_img, map_sum] at heq
  simp only [hφ_mon] at heq
  have hcoeff := congrArg (fun P => P.coeff (degPToFinsupp β)) heq
  rw [MvPolynomial.coeff_sum] at hcoeff
  simp only [MvPolynomial.coeff_C_mul] at hcoeff
  simpa [gammaPowMat, Matrix.mul_apply] using hcoeff

lemma degPMonomialImage_pure {F : Type*} [CommSemiring F] {d p : ℕ} [CharP F p] [Fact p.Prime]
    (g : Matrix (Fin d) (Fin d) F) (i : Fin d) :
    degPMonomialImage (p := p) g (pureIdx i) =
      ∑ j : Fin d, MvPolynomial.monomial (degPToFinsupp (pureIdx (p := p) j)) (g i j ^ p) := by
  have hprod : degPMonomialImage (p := p) g (pureIdx i) = (linSubstPoly g i) ^ p := by
    unfold degPMonomialImage
    rw [Finset.prod_eq_single i]
    · simp [pureIdx]
    · intro k _ hki
      simp [pureIdx, hki]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  rw [hprod, linSubstPoly]
  have hfrob :
      (∑ j : Fin d, MvPolynomial.C (g i j) * MvPolynomial.X j) ^ p =
        ∑ j : Fin d, (MvPolynomial.C (g i j) * MvPolynomial.X j) ^ p := by
    have h := map_sum (frobenius (MvPolynomial (Fin d) F) p)
      (fun j : Fin d => MvPolynomial.C (g i j) * MvPolynomial.X j) Finset.univ
    simp only [frobenius_def] at h
    exact h
  rw [hfrob]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_pow, ← map_pow, MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [Finset.prod_eq_single j]
  · simp [degPToFinsupp_apply, pureIdx]
  · intro k _ hkj
    simp [degPToFinsupp_apply, pureIdx, hkj]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

/-- Exact pure-row block formula for `gammaPowMat`: block-lower-triangular with
Frobenius top-left block `g i j ^ p`. -/
theorem gammaPowMat_pure_block {F : Type*} [CommSemiring F] {d p : ℕ} [CharP F p] [Fact p.Prime]
    (g : Matrix (Fin d) (Fin d) F) (i : Fin d) (β : DegP d p) :
    gammaPowMat (p := p) g (pureIdx i) β =
      ∑ j : Fin d, if β = pureIdx j then g i j ^ p else 0 := by
  rw [gammaPowMat, degPMonomialImage_pure, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [MvPolynomial.coeff_monomial]
  by_cases h : β = pureIdx j
  · subst h; simp
  · have hne : degPToFinsupp (pureIdx (p := p) j) ≠ degPToFinsupp β :=
      fun heq => h (degPToFinsupp_injective heq).symm
    simp [h, hne]

theorem gammaPowMat_pure_pure {F : Type*} [CommSemiring F] {d p : ℕ} [CharP F p] [Fact p.Prime]
    (g : Matrix (Fin d) (Fin d) F) (i j : Fin d) :
    gammaPowMat (p := p) g (pureIdx i) (pureIdx j) = g i j ^ p := by
  rw [gammaPowMat_pure_block]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    have hne : pureIdx (p := p) j ≠ pureIdx (p := p) k :=
      fun heq => hkj (pureIdx_injective (Fact.out : p.Prime).ne_zero heq).symm
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

theorem gammaPowMat_pure_of_not_isPure {F : Type*} [CommSemiring F] {d p : ℕ}
    [CharP F p] [Fact p.Prime] (g : Matrix (Fin d) (Fin d) F) (i : Fin d)
    {β : DegP d p} (hβ : ¬ IsPure β) :
    gammaPowMat (p := p) g (pureIdx i) β = 0 := by
  rw [gammaPowMat_pure_block]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have hne : β ≠ pureIdx j := fun heq => hβ ⟨j, heq⟩
  simp [hne]

/-- The `F^p`-subspace `W_{E,p}` of vectors whose pure coordinates lie in `F^p`. -/
def frobTruncSubspace (F : Type*) [Field F] (d p : ℕ) [CharP F p] [Fact p.Prime] :
    Submodule (frobSubfield F p) (DegP d p → F) where
  carrier := { v | ∀ i : Fin d, v (pureIdx i) ∈ frobSubfield F p }
  add_mem' ha hb i := (frobSubfield F p).add_mem (ha i) (hb i)
  zero_mem' _ := (frobSubfield F p).zero_mem
  smul_mem' c _ hv i := (frobSubfield F p).mul_mem c.2 (hv i)

theorem veroneseMap_mem_frobTruncSubspace {F : Type*} [Field F] {d p : ℕ}
    [CharP F p] [Fact p.Prime] (z : Fin d → F) :
    veroneseMap (p := p) z ∈ frobTruncSubspace F d p := by
  intro i
  have hval : veroneseMap (p := p) z (pureIdx i) = z i ^ p := by
    unfold veroneseMap
    rw [Finset.prod_eq_single i]
    · simp [pureIdx]
    · intro k _ hki
      simp [pureIdx, hki]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  rw [hval]
  exact pow_mem_frobSubfield (z i)

/-- Invariance of the `F^p`-subspace `frobTruncSubspace` under `gammaPowMat g`. -/
theorem frobTruncSubspace_invariant {F : Type*} [Field F] {d p : ℕ} [CharP F p] [Fact p.Prime]
    (g : Matrix (Fin d) (Fin d) F) {v : DegP d p → F} (hv : v ∈ frobTruncSubspace F d p) :
    gammaPowMat (p := p) g *ᵥ v ∈ frobTruncSubspace F d p := by
  intro i
  have hsum : (gammaPowMat (p := p) g *ᵥ v) (pureIdx i) =
      ∑ j : Fin d, g i j ^ p * v (pureIdx j) := by
    simp only [Matrix.mulVec, dotProduct, gammaPowMat_pure_block, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_eq_single (pureIdx j)]
    · simp
    · intro β _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ (pureIdx j)) hmem
  rw [hsum]
  exact (frobSubfield F p).sum_mem (fun j _ =>
    (frobSubfield F p).mul_mem (pow_mem_frobSubfield (g i j)) (hv j))

/-- Exact hyperplane criterion for `F^p`: a ratio of linear forms lies in `F^p` iff
its degree-`p` clearing `⟨w₁, z⟩ * ⟨w₂, z⟩^(p-1)` lies in `F^p`. -/
theorem frobVeronese_ratio_mem_frobSubfield_iff {F : Type*} [Field F] {d p : ℕ}
    [CharP F p] [Fact p.Prime] (w₁ w₂ z : Fin d → F) (h₂ : dotProduct w₂ z ≠ 0) :
    dotProduct w₁ z / dotProduct w₂ z ∈ frobSubfield F p ↔
      dotProduct w₁ z * (dotProduct w₂ z) ^ (p - 1) ∈ frobSubfield F p := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hpow : (dotProduct w₂ z) ^ p = dotProduct w₂ z * (dotProduct w₂ z) ^ (p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ']
  have hmul :
      (dotProduct w₁ z / dotProduct w₂ z) * (dotProduct w₂ z) ^ p =
        dotProduct w₁ z * (dotProduct w₂ z) ^ (p - 1) := by
    rw [hpow, ← mul_assoc, div_mul_cancel₀ _ h₂]
  have hbp : (dotProduct w₂ z) ^ p ∈ frobSubfield F p := pow_mem_frobSubfield (dotProduct w₂ z)
  constructor
  · intro hr
    rw [← hmul]
    exact (frobSubfield F p).mul_mem hr hbp
  · intro hm
    have hbp_ne : (dotProduct w₂ z) ^ p ≠ 0 := pow_ne_zero p h₂
    have hdiv :
        dotProduct w₁ z / dotProduct w₂ z =
          (dotProduct w₁ z * (dotProduct w₂ z) ^ (p - 1)) * ((dotProduct w₂ z) ^ p)⁻¹ := by
      rw [← hmul, mul_inv_cancel_right₀ hbp_ne]
    rw [hdiv]
    exact (frobSubfield F p).mul_mem hm ((frobSubfield F p).inv_mem hbp)

/-- Every cleared degree-`p` ratio `⟨w₁, z⟩ * ⟨w₂, z⟩^(p-1)` is an exact `F`-linear
functional evaluated on `veroneseMap z`, with covector depending only on `w₁, w₂`. -/
theorem exists_covector_frobVeronese_eval {F : Type*} [CommSemiring F] {d p : ℕ} [Fact p.Prime]
    (w₁ w₂ : Fin d → F) :
    ∃ c : DegP d p → F, ∀ z : Fin d → F,
      dotProduct c (veroneseMap z) = dotProduct w₁ z * (dotProduct w₂ z) ^ (p - 1) := by
  let L₁ : MvPolynomial (Fin d) F := ∑ i : Fin d, MvPolynomial.C (w₁ i) * MvPolynomial.X i
  let L₂ : MvPolynomial (Fin d) F := ∑ i : Fin d, MvPolynomial.C (w₂ i) * MvPolynomial.X i
  let P : MvPolynomial (Fin d) F := L₁ * L₂ ^ (p - 1)
  have hL₁ : L₁.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => by
      simpa using (MvPolynomial.isHomogeneous_C (Fin d) (w₁ i)).mul (MvPolynomial.isHomogeneous_X F i))
  have hL₂ : L₂.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => by
      simpa using (MvPolynomial.isHomogeneous_C (Fin d) (w₂ i)).mul (MvPolynomial.isHomogeneous_X F i))
  have hP : P.IsHomogeneous p := by
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
    have hdeg : 1 + (p - 1) = p := by omega
    rw [← hdeg]
    exact hL₁.mul (by simpa using hL₂.pow (p - 1))
  refine ⟨fun α => P.coeff (degPToFinsupp α), fun z => ?_⟩
  have h1 := congrArg (MvPolynomial.eval z) (homog_degP_eq_sum hP)
  rw [map_sum] at h1
  simp only [eval_monomial_degP] at h1
  have heval : MvPolynomial.eval z P = dotProduct w₁ z * (dotProduct w₂ z) ^ (p - 1) := by
    simp [P, L₁, L₂, dotProduct]
  rw [heval] at h1
  exact h1.symm

/-- Cross-ratio bilinear factorization showing simultaneous degree-`p` linearity
in `veroneseMap z₁` and `veroneseMap w₁`. -/
theorem crossRatio_frobVeronese_factorization {F : Type*} [CommRing F] {d p : ℕ}
    (w₁ w₂ z₁ z₂ : Fin d → F) :
    (dotProduct w₂ z₂ * dotProduct w₁ z₁) * (dotProduct w₁ z₂ * dotProduct w₂ z₁) ^ (p - 1) =
      (dotProduct w₁ z₁ * (dotProduct w₁ z₂) ^ (p - 1)) *
        (dotProduct w₂ z₂ * (dotProduct w₂ z₁) ^ (p - 1)) := by
  rw [mul_pow]
  ring

/-! ## Section 3: Separable-Branch Galois Tensor Representation -/

/-- Separable-branch Galois Veronese map `z ↦ (ι(z_i) * σ(z_j))_{i,j}`. -/
def galoisVeronese {F L : Type*} [CommSemiring F] [CommSemiring L] {d : ℕ}
    (ι σ : F →+* L) (z : Fin d → F) : Fin d × Fin d → L :=
  fun ij => ι (z ij.1) * σ (z ij.2)

/-- Separable-branch Galois tensor representation `g ↦ ι(g) ⊗ σ(g)`. -/
def galoisTensorRep {F L : Type*} [CommSemiring F] [CommSemiring L] {d : ℕ}
    (ι σ : F →+* L) (g : Matrix (Fin d) (Fin d) F) : Matrix (Fin d × Fin d) (Fin d × Fin d) L :=
  Matrix.kroneckerMap (· * ·) (g.map ι) (g.map σ)

/-- Explicit bilinear covector detecting whether `σ(⟨w₁, z⟩ / ⟨w₂, z⟩) = ι(⟨w₁, z⟩ / ⟨w₂, z⟩)`. -/
def galoisTensorCovector {F L : Type*} [CommRing F] [CommRing L] {d : ℕ}
    (ι σ : F →+* L) (w₁ w₂ : Fin d → F) : Fin d × Fin d → L :=
  fun ij => ι (w₁ ij.1) * σ (w₂ ij.2) - ι (w₂ ij.1) * σ (w₁ ij.2)

theorem galoisTensorRep_one {F L : Type*} [CommSemiring F] [CommSemiring L] {d : ℕ}
    (ι σ : F →+* L) :
    galoisTensorRep (d := d) ι σ (1 : Matrix (Fin d) (Fin d) F) = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [galoisTensorRep, Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

theorem galoisTensorRep_mul {F L : Type*} [CommSemiring F] [CommSemiring L] {d : ℕ}
    (ι σ : F →+* L) (g₁ g₂ : Matrix (Fin d) (Fin d) F) :
    galoisTensorRep ι σ (g₁ * g₂) = galoisTensorRep ι σ g₁ * galoisTensorRep ι σ g₂ := by
  have hmap : ∀ (f : F →+* L), (g₁ * g₂).map f = g₁.map f * g₂.map f := by
    intro f
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]
  rw [galoisTensorRep, galoisTensorRep, galoisTensorRep, hmap ι, hmap σ]
  exact Matrix.mul_kronecker_mul (g₁.map ι) (g₂.map ι) (g₁.map σ) (g₂.map σ)

theorem galoisTensorRep_intertwines {F L : Type*} [CommSemiring F] [CommSemiring L] {d : ℕ}
    (ι σ : F →+* L) (g : Matrix (Fin d) (Fin d) F) (z : Fin d → F) :
    galoisTensorRep ι σ g *ᵥ galoisVeronese ι σ z = galoisVeronese ι σ (g *ᵥ z) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, galoisTensorRep, galoisVeronese,
    Matrix.kroneckerMap_apply, Matrix.map_apply, Fintype.sum_prod_type]
  have hterm :
      (∑ k : Fin d, ∑ l : Fin d, (ι (g i k) * σ (g j l)) * (ι (z k) * σ (z l))) =
        (∑ k : Fin d, ι (g i k) * ι (z k)) * (∑ l : Fin d, σ (g j l) * σ (z l)) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    ring
  rw [hterm]
  simp [map_sum, map_mul]

/-- Exact hyperplane fixing criterion for the separable Galois tensor representation. -/
theorem galoisTensor_ratio_fixed_iff {F L : Type*} [Field F] [Field L] {d : ℕ}
    (ι σ : F →+* L) (w₁ w₂ z : Fin d → F) (h₂ : dotProduct w₂ z ≠ 0) :
    σ (dotProduct w₁ z / dotProduct w₂ z) = ι (dotProduct w₁ z / dotProduct w₂ z) ↔
      dotProduct (galoisTensorCovector ι σ w₁ w₂) (galoisVeronese ι σ z) = 0 := by
  have hdot :
      dotProduct (galoisTensorCovector ι σ w₁ w₂) (galoisVeronese ι σ z) =
        ι (dotProduct w₁ z) * σ (dotProduct w₂ z) - ι (dotProduct w₂ z) * σ (dotProduct w₁ z) := by
    simp only [dotProduct, galoisTensorCovector, galoisVeronese, Fintype.sum_prod_type]
    have hsplit :
        (∑ i : Fin d, ∑ j : Fin d,
          (ι (w₁ i) * σ (w₂ j) - ι (w₂ i) * σ (w₁ j)) * (ι (z i) * σ (z j))) =
        (∑ i : Fin d, ∑ j : Fin d, (ι (w₁ i) * ι (z i)) * (σ (w₂ j) * σ (z j))) -
        (∑ i : Fin d, ∑ j : Fin d, (ι (w₂ i) * ι (z i)) * (σ (w₁ j) * σ (z j))) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1 <;>
        (refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)); ring)
    rw [hsplit, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
    simp [map_sum, map_mul]
  rw [hdot, sub_eq_zero, map_div₀, map_div₀]
  have hι : ι (dotProduct w₂ z) ≠ 0 := map_ne_zero_iff ι ι.injective |>.mpr h₂
  have hσ : σ (dotProduct w₂ z) ≠ 0 := map_ne_zero_iff σ σ.injective |>.mpr h₂
  rw [div_eq_div_iff hσ hι]
  constructor <;> intro h
  · rw [← h, mul_comm]
  · rw [mul_comm, ← h]

/-! ## Section 4: Concrete Characteristic-2 Witnesses -/

/-- Explicit quadratic extension `E[u] / (u^2 = t_val)` represented as pairs `(re, im) : E × E`. -/
@[ext]
structure Char2QuadExt (E : Type*) (t_val : E) where
  re : E
  im : E

namespace Char2QuadExt

variable {E : Type*} {t_val : E}

instance [Zero E] : Zero (Char2QuadExt E t_val) := ⟨⟨0, 0⟩⟩
instance [Zero E] [One E] : One (Char2QuadExt E t_val) := ⟨⟨1, 0⟩⟩
instance [Add E] : Add (Char2QuadExt E t_val) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance [Neg E] : Neg (Char2QuadExt E t_val) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance [Sub E] : Sub (Char2QuadExt E t_val) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance [Add E] [Mul E] : Mul (Char2QuadExt E t_val) :=
  ⟨fun x y => ⟨x.re * y.re + t_val * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] lemma zero_re [Zero E] : (0 : Char2QuadExt E t_val).re = 0 := rfl
@[simp] lemma zero_im [Zero E] : (0 : Char2QuadExt E t_val).im = 0 := rfl
@[simp] lemma one_re [Zero E] [One E] : (1 : Char2QuadExt E t_val).re = 1 := rfl
@[simp] lemma one_im [Zero E] [One E] : (1 : Char2QuadExt E t_val).im = 0 := rfl
@[simp] lemma add_re [Add E] (x y : Char2QuadExt E t_val) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im [Add E] (x y : Char2QuadExt E t_val) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re [Neg E] (x : Char2QuadExt E t_val) : (-x).re = -x.re := rfl
@[simp] lemma neg_im [Neg E] (x : Char2QuadExt E t_val) : (-x).im = -x.im := rfl
@[simp] lemma sub_re [Sub E] (x y : Char2QuadExt E t_val) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im [Sub E] (x y : Char2QuadExt E t_val) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re [Add E] [Mul E] (x y : Char2QuadExt E t_val) :
    (x * y).re = x.re * y.re + t_val * x.im * y.im := rfl
@[simp] lemma mul_im [Add E] [Mul E] (x y : Char2QuadExt E t_val) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl

instance instCommRing [CommRing E] : CommRing (Char2QuadExt E t_val) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instCharP [CommRing E] [CharP E 2] : CharP (Char2QuadExt E t_val) 2 := by
  refine ⟨fun n => ?_⟩
  have hcast : ∀ k : ℕ, ((k : Char2QuadExt E t_val).re = (k : E)) ∧
      ((k : Char2QuadExt E t_val).im = 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp [Nat.cast_succ, ih.1, ih.2]
  constructor
  · intro hn
    have hre : (n : E) = 0 := by
      have := congrArg Char2QuadExt.re hn
      simpa [(hcast n).1] using this
    exact (CharP.cast_eq_zero_iff E 2 n).mp hre
  · intro hdvd
    have hre : (n : E) = 0 := (CharP.cast_eq_zero_iff E 2 n).mpr hdvd
    ext
    · simpa [(hcast n).1] using hre
    · simp [(hcast n).2]

lemma sq_im_eq_zero [CommRing E] [CharP E 2] (x : Char2QuadExt E t_val) :
    (x ^ 2).im = 0 := by
  rw [sq, mul_im, mul_comm x.im x.re, CharTwo.add_self_eq_zero]

lemma sq_re_eq [CommRing E] [CharP E 2] (x : Char2QuadExt E t_val) :
    (x ^ 2).re = x.re ^ 2 + t_val * x.im ^ 2 := by
  rw [sq, mul_re]
  ring

lemma mul_sq_re [CommRing E] [CharP E 2] (x y : Char2QuadExt E t_val) :
    (x * y ^ 2).re = x.re * (y ^ 2).re := by
  rw [mul_re, sq_im_eq_zero, mul_zero, add_zero]

lemma mul_sq_im [CommRing E] [CharP E 2] (x y : Char2QuadExt E t_val) :
    (x * y ^ 2).im = x.im * (y ^ 2).re := by
  rw [mul_im, sq_im_eq_zero, mul_zero, zero_add]

end Char2QuadExt

/-- Explicit 4×4 `E`-linear degree-2 Veronese vector for `z ∈ (E[u]/(u^2 = t_val))^2`. -/
def veroneseE_d2_p2 {E : Type*} [CommRing E] (t_val : E)
    (z : Fin 2 → Char2QuadExt E t_val) : Fin 4 → E :=
  ![(z 0 ^ 2).re, (z 1 ^ 2).re, (z 0 * z 1).re, (z 0 * z 1).im]

/-- Explicit 4×4 characteristic-2 representation `ρ_E(g)` over `E` for `d = 2, p = 2`. -/
def rhoE_d2_p2 {E : Type*} [CommRing E] (t_val : E)
    (g : Matrix (Fin 2) (Fin 2) (Char2QuadExt E t_val)) : Matrix (Fin 4) (Fin 4) E :=
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  let ac := a * c
  let bd := b * d
  let det := a * d + b * c
  !![(a ^ 2).re, (b ^ 2).re, 0, 0;
     (c ^ 2).re, (d ^ 2).re, 0, 0;
     ac.re,      bd.re,      det.re, t_val * det.im;
     ac.im,      bd.im,      det.im, det.re]

/-- `rhoE_d2_p2` sends the identity matrix to the identity matrix. -/
theorem rhoE_d2_p2_one {E : Type*} [CommRing E] (t_val : E) :
    rhoE_d2_p2 t_val (1 : Matrix (Fin 2) (Fin 2) (Char2QuadExt E t_val)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhoE_d2_p2]

/-- `rhoE_d2_p2` is an exact multiplicative 4×4 representation over any `CharP E 2` ring. -/
theorem rhoE_d2_p2_mul {E : Type*} [CommRing E] [CharP E 2] (t_val : E)
    (g₁ g₂ : Matrix (Fin 2) (Fin 2) (Char2QuadExt E t_val)) :
    rhoE_d2_p2 t_val (g₁ * g₂) = rhoE_d2_p2 t_val g₁ * rhoE_d2_p2 t_val g₂ := by
  set a₁ := g₁ 0 0; set b₁ := g₁ 0 1; set c₁ := g₁ 1 0; set d₁ := g₁ 1 1
  set a₂ := g₂ 0 0; set b₂ := g₂ 0 1; set c₂ := g₂ 1 0; set d₂ := g₂ 1 1
  set det₁ := a₁ * d₁ + b₁ * c₁
  set det₂ := a₂ * d₂ + b₂ * c₂
  have h00 : (g₁ * g₂) 0 0 = a₁ * a₂ + b₁ * c₂ := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, a₁, b₁, a₂, c₂]
  have h01 : (g₁ * g₂) 0 1 = a₁ * b₂ + b₁ * d₂ := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, a₁, b₁, b₂, d₂]
  have h10 : (g₁ * g₂) 1 0 = c₁ * a₂ + d₁ * c₂ := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, c₁, d₁, a₂, c₂]
  have h11 : (g₁ * g₂) 1 1 = c₁ * b₂ + d₁ * d₂ := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, c₁, d₁, b₂, d₂]
  have hsq : ∀ x y : Char2QuadExt E t_val,
      ((x + y) ^ 2).re = (x ^ 2).re + (y ^ 2).re := by
    intro x y
    rw [add_pow_char]
    rfl
  have hmulsq : ∀ x y : Char2QuadExt E t_val,
      ((x * y) ^ 2).re = (x ^ 2).re * (y ^ 2).re := by
    intro x y
    rw [mul_pow, Char2QuadExt.mul_sq_re]
  have hdet :
      (a₁ * a₂ + b₁ * c₂) * (c₁ * b₂ + d₁ * d₂) + (a₁ * b₂ + b₁ * d₂) * (c₁ * a₂ + d₁ * c₂) =
        det₁ * det₂ := by
    have h2 : (2 : Char2QuadExt E t_val) = 0 := CharP.cast_eq_zero _ 2
    linear_combination (a₁ * c₁ * a₂ * b₂ + b₁ * d₁ * c₂ * d₂) * h2
  have hcol0 :
      (a₁ * a₂ + b₁ * c₂) * (c₁ * a₂ + d₁ * c₂) =
        (a₁ * c₁) * a₂ ^ 2 + (b₁ * d₁) * c₂ ^ 2 + det₁ * (a₂ * c₂) := by
    ring
  have hcol1 :
      (a₁ * b₂ + b₁ * d₂) * (c₁ * b₂ + d₁ * d₂) =
        (a₁ * c₁) * b₂ ^ 2 + (b₁ * d₁) * d₂ ^ 2 + det₁ * (b₂ * d₂) := by
    ring
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j
  · change ((g₁ * g₂) 0 0 ^ 2).re =
      (a₁ ^ 2).re * (a₂ ^ 2).re + (b₁ ^ 2).re * (c₂ ^ 2).re + 0 * (a₂ * c₂).re + 0 * (a₂ * c₂).im
    rw [h00]; simp only [hsq, hmulsq]; ring
  · change ((g₁ * g₂) 0 1 ^ 2).re =
      (a₁ ^ 2).re * (b₂ ^ 2).re + (b₁ ^ 2).re * (d₂ ^ 2).re + 0 * (b₂ * d₂).re + 0 * (b₂ * d₂).im
    rw [h01]; simp only [hsq, hmulsq]; ring
  · change (0 : E) =
      (a₁ ^ 2).re * 0 + (b₁ ^ 2).re * 0 + 0 * det₂.re + 0 * det₂.im
    ring
  · change (0 : E) =
      (a₁ ^ 2).re * 0 + (b₁ ^ 2).re * 0 + 0 * (t_val * det₂.im) + 0 * det₂.re
    ring
  · change ((g₁ * g₂) 1 0 ^ 2).re =
      (c₁ ^ 2).re * (a₂ ^ 2).re + (d₁ ^ 2).re * (c₂ ^ 2).re + 0 * (a₂ * c₂).re + 0 * (a₂ * c₂).im
    rw [h10]; simp only [hsq, hmulsq]; ring
  · change ((g₁ * g₂) 1 1 ^ 2).re =
      (c₁ ^ 2).re * (b₂ ^ 2).re + (d₁ ^ 2).re * (d₂ ^ 2).re + 0 * (b₂ * d₂).re + 0 * (b₂ * d₂).im
    rw [h11]; simp only [hsq, hmulsq]; ring
  · change (0 : E) =
      (c₁ ^ 2).re * 0 + (d₁ ^ 2).re * 0 + 0 * det₂.re + 0 * det₂.im
    ring
  · change (0 : E) =
      (c₁ ^ 2).re * 0 + (d₁ ^ 2).re * 0 + 0 * (t_val * det₂.im) + 0 * det₂.re
    ring
  · change ((g₁ * g₂) 0 0 * (g₁ * g₂) 1 0).re =
      (a₁ * c₁).re * (a₂ ^ 2).re + (b₁ * d₁).re * (c₂ ^ 2).re +
        det₁.re * (a₂ * c₂).re + (t_val * det₁.im) * (a₂ * c₂).im
    rw [h00, h10, hcol0]
    simp only [Char2QuadExt.add_re, Char2QuadExt.mul_re, Char2QuadExt.sq_im_eq_zero]
    ring
  · change ((g₁ * g₂) 0 1 * (g₁ * g₂) 1 1).re =
      (a₁ * c₁).re * (b₂ ^ 2).re + (b₁ * d₁).re * (d₂ ^ 2).re +
        det₁.re * (b₂ * d₂).re + (t_val * det₁.im) * (b₂ * d₂).im
    rw [h01, h11, hcol1]
    simp only [Char2QuadExt.add_re, Char2QuadExt.mul_re, Char2QuadExt.sq_im_eq_zero]
    ring
  · change ((g₁ * g₂) 0 0 * (g₁ * g₂) 1 1 + (g₁ * g₂) 0 1 * (g₁ * g₂) 1 0).re =
      (a₁ * c₁).re * 0 + (b₁ * d₁).re * 0 + det₁.re * det₂.re + (t_val * det₁.im) * det₂.im
    rw [h00, h01, h10, h11, hdet]
    simp only [Char2QuadExt.mul_re]
    ring
  · change t_val * ((g₁ * g₂) 0 0 * (g₁ * g₂) 1 1 + (g₁ * g₂) 0 1 * (g₁ * g₂) 1 0).im =
      (a₁ * c₁).re * 0 + (b₁ * d₁).re * 0 + det₁.re * (t_val * det₂.im) + (t_val * det₁.im) * det₂.re
    rw [h00, h01, h10, h11, hdet]
    simp only [Char2QuadExt.mul_im]
    ring
  · change ((g₁ * g₂) 0 0 * (g₁ * g₂) 1 0).im =
      (a₁ * c₁).im * (a₂ ^ 2).re + (b₁ * d₁).im * (c₂ ^ 2).re +
        det₁.im * (a₂ * c₂).re + det₁.re * (a₂ * c₂).im
    rw [h00, h10, hcol0]
    simp only [Char2QuadExt.add_im, Char2QuadExt.mul_im, Char2QuadExt.sq_im_eq_zero]
    ring
  · change ((g₁ * g₂) 0 1 * (g₁ * g₂) 1 1).im =
      (a₁ * c₁).im * (b₂ ^ 2).re + (b₁ * d₁).im * (d₂ ^ 2).re +
        det₁.im * (b₂ * d₂).re + det₁.re * (b₂ * d₂).im
    rw [h01, h11, hcol1]
    simp only [Char2QuadExt.add_im, Char2QuadExt.mul_im, Char2QuadExt.sq_im_eq_zero]
    ring
  · change ((g₁ * g₂) 0 0 * (g₁ * g₂) 1 1 + (g₁ * g₂) 0 1 * (g₁ * g₂) 1 0).im =
      (a₁ * c₁).im * 0 + (b₁ * d₁).im * 0 + det₁.im * det₂.re + det₁.re * det₂.im
    rw [h00, h01, h10, h11, hdet]
    simp only [Char2QuadExt.mul_im]
    ring
  · change ((g₁ * g₂) 0 0 * (g₁ * g₂) 1 1 + (g₁ * g₂) 0 1 * (g₁ * g₂) 1 0).re =
      (a₁ * c₁).im * 0 + (b₁ * d₁).im * 0 + det₁.im * (t_val * det₂.im) + det₁.re * det₂.re
    rw [h00, h01, h10, h11, hdet]
    simp only [Char2QuadExt.mul_re]
    ring

/-- `rhoE_d2_p2` intertwines the 4-coordinate Veronese map `veroneseE_d2_p2`. -/
theorem rhoE_d2_p2_intertwines {E : Type*} [CommRing E] [CharP E 2] (t_val : E)
    (g : Matrix (Fin 2) (Fin 2) (Char2QuadExt E t_val)) (z : Fin 2 → Char2QuadExt E t_val) :
    rhoE_d2_p2 t_val g *ᵥ veroneseE_d2_p2 t_val z = veroneseE_d2_p2 t_val (g *ᵥ z) := by
  set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
  set z₀ := z 0; set z₁ := z 1
  set det := a * d + b * c
  have hz0 : (g *ᵥ z) 0 = a * z₀ + b * z₁ := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b, z₀, z₁]
  have hz1 : (g *ᵥ z) 1 = c * z₀ + d * z₁ := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c, d, z₀, z₁]
  have hsq : ∀ x y : Char2QuadExt E t_val,
      ((x + y) ^ 2).re = (x ^ 2).re + (y ^ 2).re := by
    intro x y
    rw [add_pow_char]
    rfl
  have hmulsq : ∀ x y : Char2QuadExt E t_val,
      ((x * y) ^ 2).re = (x ^ 2).re * (y ^ 2).re := by
    intro x y
    rw [mul_pow, Char2QuadExt.mul_sq_re]
  have hprod :
      (a * z₀ + b * z₁) * (c * z₀ + d * z₁) =
        (a * c) * z₀ ^ 2 + (b * d) * z₁ ^ 2 + det * (z₀ * z₁) := by
    ring
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i
  · change (a ^ 2).re * (z₀ ^ 2).re + (b ^ 2).re * (z₁ ^ 2).re +
        0 * (z₀ * z₁).re + 0 * (z₀ * z₁).im = ((g *ᵥ z) 0 ^ 2).re
    rw [hz0]; simp only [hsq, hmulsq]; ring
  · change (c ^ 2).re * (z₀ ^ 2).re + (d ^ 2).re * (z₁ ^ 2).re +
        0 * (z₀ * z₁).re + 0 * (z₀ * z₁).im = ((g *ᵥ z) 1 ^ 2).re
    rw [hz1]; simp only [hsq, hmulsq]; ring
  · change (a * c).re * (z₀ ^ 2).re + (b * d).re * (z₁ ^ 2).re +
        det.re * (z₀ * z₁).re + (t_val * det.im) * (z₀ * z₁).im =
      ((g *ᵥ z) 0 * (g *ᵥ z) 1).re
    rw [hz0, hz1, hprod]
    simp only [Char2QuadExt.add_re, Char2QuadExt.mul_re, Char2QuadExt.sq_im_eq_zero]
    ring
  · change (a * c).im * (z₀ ^ 2).re + (b * d).im * (z₁ ^ 2).re +
        det.im * (z₀ * z₁).re + det.re * (z₀ * z₁).im =
      ((g *ᵥ z) 0 * (g *ᵥ z) 1).im
    rw [hz0, hz1, hprod]
    simp only [Char2QuadExt.add_im, Char2QuadExt.mul_im, Char2QuadExt.sq_im_eq_zero]
    ring

/-! ### Steinberg `d = 4, p = 2` Witness -/

/-- The twisted Segre curve `s ↦ (1, s, s^2, s^3)` in `K^4`. -/
def segreCurve {K : Type*} [CommRing K] (s : K) : Fin 4 → K :=
  ![1, s, s ^ 2, s ^ 3]

/-- The dual Segre curve `a ↦ (a^3, a^2, a, 1)` in `(K^4)*`. -/
def dualSegre {K : Type*} [CommRing K] (a : K) : Fin 4 → K :=
  ![a ^ 3, a ^ 2, a, 1]

/-- Off-support trapping witness for Steinberg `d = 4, p = 2`:
covectors `e₂* = ![0, 0, 1, 0]` and `e₀* = ![1, 0, 0, 0]` produce ratio `s^2 ∈ K^2`
for every `s : K`. -/
theorem steinberg_d4_off_support_trapped {K : Type*} [Field K] [CharP K 2] (s : K) :
    dotProduct (![(0 : K), 0, 1, 0]) (segreCurve s) /
      dotProduct (![(1 : K), 0, 0, 0]) (segreCurve s) ∈ frobSubfield K 2 := by
  have hval :
      dotProduct (![(0 : K), 0, 1, 0]) (segreCurve s) /
        dotProduct (![(1 : K), 0, 0, 0]) (segreCurve s) = s ^ 2 := by
    simp [segreCurve, dotProduct, Fin.sum_univ_four]
  rw [hval]
  exact pow_mem_frobSubfield s

/-- Dual-support escape witness for Steinberg `d = 4, p = 2`:
for any `s ∈ K \ K^2`, the dual Segre covectors `dualSegre 0` and `dualSegre 1`
pair nonvanishingly with `segreCurve s` and yield a ratio outside `K^2`. -/
theorem steinberg_d4_dual_support_escapes {K : Type*} [Field K] [CharP K 2]
    {s : K} (hs : s ∉ frobSubfield K 2) :
    dotProduct (dualSegre (1 : K)) (segreCurve s) ≠ 0 ∧
      dotProduct (dualSegre (0 : K)) (segreCurve s) /
        dotProduct (dualSegre (1 : K)) (segreCurve s) ∉ frobSubfield K 2 := by
  have hs0 : s ≠ 0 := by
    intro h
    exact hs (h ▸ (frobSubfield K 2).zero_mem)
  have hs1 : s ≠ 1 := by
    intro h
    exact hs (h ▸ (frobSubfield K 2).one_mem)
  have h1s : (1 : K) + s ≠ 0 := by
    intro h
    apply hs1
    have : s = -(1 : K) := eq_neg_of_add_eq_zero_right h
    simpa [CharTwo.neg_eq] using this
  have h1s2 : (1 : K) + s ^ 2 ≠ 0 := by
    have heq : (1 : K) + s ^ 2 = (1 + s) ^ 2 := by
      rw [add_pow_char]
      simp
    rw [heq]
    exact pow_ne_zero 2 h1s
  have hd0 : dotProduct (dualSegre (0 : K)) (segreCurve s) = s ^ 3 := by
    simp [dualSegre, segreCurve, dotProduct, Fin.sum_univ_four]
  have hd1 : dotProduct (dualSegre (1 : K)) (segreCurve s) = (1 + s) * (1 + s ^ 2) := by
    simp [dualSegre, segreCurve, dotProduct, Fin.sum_univ_four]
    ring
  have hd1_ne : dotProduct (dualSegre (1 : K)) (segreCurve s) ≠ 0 := by
    rw [hd1]
    exact mul_ne_zero h1s h1s2
  refine ⟨hd1_ne, ?_⟩
  rw [hd0, hd1]
  intro hmem
  have hsq_eq : s ^ 2 / (1 + s ^ 2) = (s / (1 + s)) ^ 2 := by
    rw [div_pow, add_pow_char]
    simp
  have hsq_mem : s ^ 2 / (1 + s ^ 2) ∈ frobSubfield K 2 := by
    rw [hsq_eq]
    exact pow_mem_frobSubfield (s / (1 + s))
  have hsq_ne : s ^ 2 / (1 + s ^ 2) ≠ 0 := div_ne_zero (pow_ne_zero 2 hs0) h1s2
  have hratio_eq : s ^ 3 / ((1 + s) * (1 + s ^ 2)) = (s ^ 2 / (1 + s ^ 2)) * (s / (1 + s)) := by
    field_simp
  have hfrac_mem : s / (1 + s) ∈ frobSubfield K 2 := by
    have hcalc : s / (1 + s) =
        (s ^ 3 / ((1 + s) * (1 + s ^ 2))) * (s ^ 2 / (1 + s ^ 2))⁻¹ := by
      rw [hratio_eq, mul_comm, inv_mul_cancel_left₀ hsq_ne]
    rw [hcalc]
    exact (frobSubfield K 2).mul_mem hmem ((frobSubfield K 2).inv_mem hsq_mem)
  have hinv_eq : (1 : K) + s / (1 + s) = (1 + s)⁻¹ := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    field_simp
    linear_combination s * h2
  have hinv_mem : (1 + s)⁻¹ ∈ frobSubfield K 2 := by
    rw [← hinv_eq]
    exact (frobSubfield K 2).add_mem (frobSubfield K 2).one_mem hfrac_mem
  have h1s_mem : 1 + s ∈ frobSubfield K 2 := by
    simpa using (frobSubfield K 2).inv_mem hinv_mem
  have hs_mem : s ∈ frobSubfield K 2 := by
    have : s = (1 + s) - 1 := by ring
    rw [this]
    exact (frobSubfield K 2).sub_mem h1s_mem (frobSubfield K 2).one_mem
  exact hs hs_mem

end CharpSelfAffine
