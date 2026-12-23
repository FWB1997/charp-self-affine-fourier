module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace CharpSelfAffine

open scoped Matrix BigOperators

/-!
# Dual Subfields, Matrix-Unit Schur Descent, and Exponential Drift Contraction

This module formalizes four core algebraic and probabilistic pillars:
1. Projective cross-ratios and exact `GL_d`-conjugation invariance (Theorem 1(a) core).
2. Exact matrix-unit Schur descent into `Kˣ · GL_d(F)` and scalar-twist conjugation
   preservation (Theorem 1(b) core).
3. Minimal-subfield affine IFS hyperplane obstruction vs. `F`-spanning dichotomy
   (Theorem 1(c) core).
4. Power-law contraction recursion and discrete-time Azuma–Hoeffding exponential drift
   tail bounds (Theorem 2(b) engine).
-/

/-! ## Section 1: Projective Cross-Ratio & Exact `GL_d`-Conjugation Invariance -/

/-- Projective cross-ratio of two covectors `w₁, w₂` and two vectors `z₁, z₂` in `K^d`. -/
def projCrossRatio {K : Type*} [Field K] {d : ℕ} (w₁ w₂ z₁ z₂ : Fin d → K) : K :=
  (dotProduct w₁ z₁ * dotProduct w₂ z₂) / (dotProduct w₁ z₂ * dotProduct w₂ z₁)

/-- Scaling any of the four arguments by nonzero scalars leaves `projCrossRatio` unchanged. -/
theorem projCrossRatio_scale_invariant {K : Type*} [Field K] {d : ℕ}
    (w₁ w₂ z₁ z₂ : Fin d → K) (c₁ c₂ d₁ d₂ : Kˣ) :
    projCrossRatio (c₁.val • w₁) (c₂.val • w₂) (d₁.val • z₁) (d₂.val • z₂) =
      projCrossRatio w₁ w₂ z₁ z₂ := by
  unfold projCrossRatio
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hnum :
      d₁.val * (c₁.val * dotProduct w₁ z₁) * (d₂.val * (c₂.val * dotProduct w₂ z₂)) =
        (c₁.val * c₂.val * d₁.val * d₂.val) * (dotProduct w₁ z₁ * dotProduct w₂ z₂) := by
    ring
  have hden :
      d₂.val * (c₁.val * dotProduct w₁ z₂) * (d₁.val * (c₂.val * dotProduct w₂ z₁)) =
        (c₁.val * c₂.val * d₁.val * d₂.val) * (dotProduct w₁ z₂ * dotProduct w₂ z₁) := by
    ring
  have hne : c₁.val * c₂.val * d₁.val * d₂.val ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero c₁.ne_zero c₂.ne_zero) d₁.ne_zero) d₂.ne_zero
  rw [hnum, hden, mul_div_mul_left _ _ hne]

/-- The natural duality pairing `⟨w, z⟩` is invariant under `(w, z) ↦ (g⁻¹ᵀ w, g z)`. -/
lemma dotProduct_gl_invariant {K : Type*} [Field K] {d : ℕ}
    (g : (Matrix (Fin d) (Fin d) K)ˣ) (w z : Fin d → K) :
    dotProduct (g.invᵀ *ᵥ w) (g.val *ᵥ z) = dotProduct w z := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    g.inv_val, Matrix.one_mulVec]

/-- `projCrossRatio` is strictly invariant under simultaneous `GL_d(K)`-action on vectors
and contragredient action on covectors. -/
theorem projCrossRatio_gl_invariant {K : Type*} [Field K] {d : ℕ}
    (g : (Matrix (Fin d) (Fin d) K)ˣ) (w₁ w₂ z₁ z₂ : Fin d → K) :
    projCrossRatio (g.invᵀ *ᵥ w₁) (g.invᵀ *ᵥ w₂) (g.val *ᵥ z₁) (g.val *ᵥ z₂) =
      projCrossRatio w₁ w₂ z₁ z₂ := by
  unfold projCrossRatio
  simp only [dotProduct_gl_invariant]

/-- If an invertible matrix `h ∈ GL_d(K)` sends vectors `z₁, z₂` and covectors `w₁, w₂`
into scalar multiples of `F`-rational vectors/covectors, then `projCrossRatio w₁ w₂ z₁ z₂ ∈ F`. -/
theorem projCrossRatio_mem_subfield_of_conjugate {K : Type*} [Field K] {d : ℕ}
    (F : Subfield K) (h : (Matrix (Fin d) (Fin d) K)ˣ)
    (w₁ w₂ z₁ z₂ : Fin d → K)
    (c₁ c₂ d₁ d₂ : Kˣ)
    (w₁' w₂' z₁' z₂' : Fin d → K)
    (hw₁' : ∀ i, w₁' i ∈ F) (hw₂' : ∀ i, w₂' i ∈ F)
    (hz₁' : ∀ i, z₁' i ∈ F) (hz₂' : ∀ i, z₂' i ∈ F)
    (hw₁ : h.invᵀ *ᵥ w₁ = c₁.val • w₁')
    (hw₂ : h.invᵀ *ᵥ w₂ = c₂.val • w₂')
    (hz₁ : h.val *ᵥ z₁ = d₁.val • z₁')
    (hz₂ : h.val *ᵥ z₂ = d₂.val • z₂') :
    projCrossRatio w₁ w₂ z₁ z₂ ∈ F := by
  rw [← projCrossRatio_gl_invariant h, hw₁, hw₂, hz₁, hz₂, projCrossRatio_scale_invariant]
  unfold projCrossRatio
  have hdot : ∀ u v : Fin d → K, (∀ i, u i ∈ F) → (∀ i, v i ∈ F) → dotProduct u v ∈ F := by
    intro u v hu hv
    unfold dotProduct
    exact F.sum_mem fun i _ => F.mul_mem (hu i) (hv i)
  exact F.div_mem
    (F.mul_mem (hdot w₁' z₁' hw₁' hz₁') (hdot w₂' z₂' hw₂' hz₂'))
    (F.mul_mem (hdot w₁' z₂' hw₁' hz₂') (hdot w₂' z₁' hw₂' hz₁'))

/-! ## Section 2: Exact Matrix-Unit Schur Descent -/

/-- Entrywise formula for conjugating a matrix unit `E_{i, j}` by `h` and `h⁻¹`. -/
lemma mul_single_one_mul_apply {K : Type*} [Field K] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) K) (i j k l : Fin d) :
    (A * Matrix.single i j (1 : K) * B) k l = A k i * B j l := by
  simp only [Matrix.mul_apply, Matrix.single]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hri
      simp [hri.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro m _ hmj
    simp [hmj.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **Exact Matrix-Unit Schur Descent**: if `h ∈ GL_d(K)` conjugates every matrix unit
`E_{i, j}` into `M_d(F)`, then `h ∈ Kˣ · GL_d(F)`. -/
theorem schur_scalar_twist_descent {K : Type*} [Field K] {d : ℕ}
    (F : Subfield K) (h : (Matrix (Fin d) (Fin d) K)ˣ)
    (hconj : ∀ i j k l : Fin d, (h.val * Matrix.single i j (1 : K) * h.inv) k l ∈ F) :
    ∃ (c : Kˣ) (B : (Matrix (Fin d) (Fin d) F)ˣ), h.val = c.val • B.val.map F.subtype := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, 1, ?_⟩
    ext i
    exact Fin.elim0 i
  · have hpos : 0 < d := Nat.pos_of_ne_zero hd
    let j₀ : Fin d := ⟨0, hpos⟩
    have hdiag : (h.inv * h.val) j₀ j₀ = 1 := by
      rw [h.inv_val]
      simp
    have hrow_ne : ∃ l₀ : Fin d, h.inv j₀ l₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : (h.inv * h.val) j₀ j₀ = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun l _ => by simp [hall l]
      rw [hdiag] at h0
      exact one_ne_zero h0
    have hcol_ne : ∃ k₀ : Fin d, h.val k₀ j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : (h.inv * h.val) j₀ j₀ = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ => by simp [hall k]
      rw [hdiag] at h0
      exact one_ne_zero h0
    rcases hrow_ne with ⟨l₀, hl₀⟩
    rcases hcol_ne with ⟨k₀, hk₀⟩
    let c : Kˣ := (Units.mk0 (h.inv j₀ l₀) hl₀)⁻¹
    have hc_val : c.val = (h.inv j₀ l₀)⁻¹ := rfl
    have hB_mem : ∀ k i : Fin d, h.val k i * h.inv j₀ l₀ ∈ F := by
      intro k i
      simpa [mul_single_one_mul_apply] using hconj i j₀ k l₀
    have hBinv_mem : ∀ j l : Fin d, c.val * h.inv j l ∈ F := by
      intro j l
      have hnum : h.val k₀ j₀ * h.inv j l ∈ F := by
        simpa [mul_single_one_mul_apply] using hconj j₀ j k₀ l
      have hden : h.val k₀ j₀ * h.inv j₀ l₀ ∈ F := by
        simpa [mul_single_one_mul_apply] using hconj j₀ j₀ k₀ l₀
      have hdiv : (h.val k₀ j₀ * h.inv j l) / (h.val k₀ j₀ * h.inv j₀ l₀) ∈ F :=
        F.div_mem hnum hden
      have heq : (h.val k₀ j₀ * h.inv j l) / (h.val k₀ j₀ * h.inv j₀ l₀) = c.val * h.inv j l := by
        rw [mul_div_mul_left _ _ hk₀, div_eq_inv_mul, hc_val]
      rwa [heq] at hdiv
    let Bmat : Matrix (Fin d) (Fin d) F := fun k i => ⟨h.val k i * h.inv j₀ l₀, hB_mem k i⟩
    let Binv : Matrix (Fin d) (Fin d) F := fun j l => ⟨c.val * h.inv j l, hBinv_mem j l⟩
    have hBmat_map : Bmat.map F.subtype = h.inv j₀ l₀ • h.val := by
      ext k i
      exact mul_comm (h.val k i) (h.inv j₀ l₀)
    have hBinv_map : Binv.map F.subtype = c.val • h.inv := by
      ext j l
      rfl
    have hmul_eq_one : Bmat * Binv = 1 := by
      apply Matrix.map_injective F.subtype_injective
      dsimp only
      rw [Matrix.map_mul, Matrix.map_one F.subtype (map_zero _) (map_one _),
        hBmat_map, hBinv_map, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hc_val, mul_inv_cancel₀ hl₀, one_smul, h.val_inv]
    have hinv_mul_eq_one : Binv * Bmat = 1 := by
      apply Matrix.map_injective F.subtype_injective
      dsimp only
      rw [Matrix.map_mul, Matrix.map_one F.subtype (map_zero _) (map_one _),
        hBinv_map, hBmat_map, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hc_val, inv_mul_cancel₀ hl₀, one_smul, h.inv_val]
    let B : (Matrix (Fin d) (Fin d) F)ˣ := ⟨Bmat, Binv, hmul_eq_one, hinv_mul_eq_one⟩
    refine ⟨c, B, ?_⟩
    change h.val = c.val • Bmat.map F.subtype
    rw [hBmat_map, smul_smul, hc_val, inv_mul_cancel₀ hl₀, one_smul]

/-- Conjugating a family of scalar-twisted `GL_d(F)` matrices `c_a • B_a` by an element
`h ∈ Kˣ · GL_d(F)` preserves both `GL_d(F)` membership and the exact scalar twists `c_a`. -/
theorem scalar_twist_conjugate_in_Fproj {K : Type*} [Field K] {d : ℕ} {ι : Type*}
    (F : Subfield K)
    (h : (Matrix (Fin d) (Fin d) K)ˣ) (c_h : Kˣ) (B_h : (Matrix (Fin d) (Fin d) F)ˣ)
    (hh : h.val = c_h.val • B_h.val.map F.subtype)
    (A : ι → Matrix (Fin d) (Fin d) K)
    (c : ι → Kˣ) (B : ι → (Matrix (Fin d) (Fin d) F)ˣ)
    (hA : ∀ a, A a = (c a).val • (B a).val.map F.subtype) :
    ∃ B' : ι → (Matrix (Fin d) (Fin d) F)ˣ,
      ∀ a, h.val * A a * h.inv = (c a).val • (B' a).val.map F.subtype := by
  have hh_inv : h.inv = c_h⁻¹.val • B_h.inv.map F.subtype := by
    have hmul : h.val * (c_h⁻¹.val • B_h.inv.map F.subtype) = 1 := by
      rw [hh, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Units.mul_inv, one_smul, ← Matrix.map_mul, B_h.val_inv,
        Matrix.map_one F.subtype (map_zero _) (map_one _)]
    calc
      h.inv = h.inv * 1 := (mul_one _).symm
      _ = h.inv * (h.val * (c_h⁻¹.val • B_h.inv.map F.subtype)) := by rw [hmul]
      _ = (h.inv * h.val) * (c_h⁻¹.val • B_h.inv.map F.subtype) := by rw [mul_assoc]
      _ = c_h⁻¹.val • B_h.inv.map F.subtype := by rw [h.inv_val, one_mul]
  refine ⟨fun a => B_h * B a * B_h⁻¹, fun a => ?_⟩
  rw [hh, hA a, hh_inv]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Matrix.map_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hscalar : (c_h.val)⁻¹ * ((c a).val * c_h.val) = (c a).val := by
    rw [mul_comm (c a).val c_h.val, ← mul_assoc, inv_mul_cancel₀ c_h.ne_zero, one_mul]
  rw [hscalar]
  rfl

/-! ## Section 3: Minimal-Subfield Affine IFS Dichotomy Algebra -/

/-- One affine IFS step `x ↦ A_a x + t_a` with linear part `A_a ∈ M_d(F)`. -/
def affineStep {K : Type*} [Field K] {F : Subfield K} {d : ℕ} {ι : Type*}
    (A : ι → Matrix (Fin d) (Fin d) F) (t : ι → Fin d → K)
    (a : ι) (x : Fin d → K) : Fin d → K :=
  (A a).map F.subtype *ᵥ x + t a

/-- Forward orbit of `x` along a finite word `w : List ι`. -/
def affineOrbit {K : Type*} [Field K] {F : Subfield K} {d : ℕ} {ι : Type*}
    (A : ι → Matrix (Fin d) (Fin d) F) (t : ι → Fin d → K) :
    List ι → (Fin d → K) → (Fin d → K)
  | [], x => x
  | a :: w, x => affineStep A t a (affineOrbit A t w x)

/-- The `F`-subspace spanned by pairwise differences of points in the forward orbit of `0`. -/
def orbitDiffSpan {K : Type*} [Field K] {F : Subfield K} {d : ℕ} {ι : Type*}
    (A : ι → Matrix (Fin d) (Fin d) F) (t : ι → Fin d → K) :
    Submodule F (Fin d → K) :=
  Submodule.span F { v | ∃ w₁ w₂ : List ι, v = affineOrbit A t w₁ 0 - affineOrbit A t w₂ 0 }

/-- An `F`-subspace `W ≤ K^d` is proper (`W ≠ ⊤`) if and only if there exists a nonzero
`F`-linear functional `φ : K^d →ₗ[F] F` vanishing identically on `W`. -/
theorem proper_F_subspace_iff_nonzero_annihilator {K : Type*} [Field K] {d : ℕ}
    (F : Subfield K) (W : Submodule F (Fin d → K)) :
    W ≠ ⊤ ↔ ∃ φ : (Fin d → K) →ₗ[F] F, φ ≠ 0 ∧ ∀ x ∈ W, φ x = 0 := by
  constructor
  · intro hW
    have hex : ∃ x : Fin d → K, x ∉ W := by
      by_contra hall
      push Not at hall
      apply hW
      ext x
      simp [hall x]
    rcases hex with ⟨x, hx⟩
    let b := Module.Basis.ofVectorSpace F ((Fin d → K) ⧸ W)
    have hqx : W.mkQ x ≠ 0 := by
      intro h0
      exact hx ((Submodule.Quotient.mk_eq_zero W).mp h0)
    have hcoord : ∃ i, b.repr (W.mkQ x) i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hqx
      apply b.repr.injective
      ext i
      simpa using hall i
    rcases hcoord with ⟨i, hi⟩
    refine ⟨(b.coord i).comp W.mkQ, ?_, ?_⟩
    · intro hzero
      have h0 : ((b.coord i).comp W.mkQ) x = 0 := by rw [hzero]; rfl
      exact hi h0
    · intro w hw
      simp only [LinearMap.comp_apply]
      have h0 : W.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
      rw [h0, map_zero]
  · rintro ⟨φ, hφ_ne, hφ_zero⟩ htop
    apply hφ_ne
    refine LinearMap.ext fun x => ?_
    have hx : x ∈ W := by rw [htop]; trivial
    exact hφ_zero x hx

/-- **Hyperplane Obstruction Criterion**: if an `A`-invariant proper `F`-subspace `W ⊊ K^d`
contains every translation `t_a`, then the entire forward orbit of `0` remains inside `W`,
and there exists a nonzero `F`-linear functional vanishing on the entire orbit. -/
theorem fmin_hyperplane_obstruction_criterion {K : Type*} [Field K] {d : ℕ} {ι : Type*}
    (F : Subfield K) (A : ι → Matrix (Fin d) (Fin d) F) (t : ι → Fin d → K)
    (W : Submodule F (Fin d → K))
    (hW_inv : ∀ a : ι, ∀ x ∈ W, (A a).map F.subtype *ᵥ x ∈ W)
    (hW_t : ∀ a : ι, t a ∈ W)
    (hW_ne : W ≠ ⊤) :
    (∀ w : List ι, affineOrbit A t w 0 ∈ W) ∧
      ∃ φ : (Fin d → K) →ₗ[F] F, φ ≠ 0 ∧ ∀ w : List ι, φ (affineOrbit A t w 0) = 0 := by
  have horbit : ∀ w : List ι, affineOrbit A t w 0 ∈ W := by
    intro w
    induction w with
    | nil => exact W.zero_mem
    | cons a w ih =>
      exact W.add_mem (hW_inv a _ ih) (hW_t a)
  obtain ⟨φ, hφ_ne, hφ_zero⟩ := (proper_F_subspace_iff_nonzero_annihilator F W).mp hW_ne
  exact ⟨horbit, φ, hφ_ne, fun w => hφ_zero _ (horbit w)⟩

/-- **F-Spanning Dichotomy**: if the `F`-span of the orbit differences is all of `K^d`,
then no nonzero `F`-linear functional vanishes on the forward orbit of `0`. -/
theorem f_spanning_translation_surjective {K : Type*} [Field K] {d : ℕ} {ι : Type*}
    (F : Subfield K) (A : ι → Matrix (Fin d) (Fin d) F) (t : ι → Fin d → K)
    (hspan : orbitDiffSpan A t = ⊤) :
    ∀ φ : (Fin d → K) →ₗ[F] F, (∀ w : List ι, φ (affineOrbit A t w 0) = 0) → φ = 0 := by
  intro φ hφ
  have hle : orbitDiffSpan A t ≤ LinearMap.ker φ := by
    rw [orbitDiffSpan, Submodule.span_le]
    rintro v ⟨w₁, w₂, rfl⟩
    change φ (affineOrbit A t w₁ 0 - affineOrbit A t w₂ 0) = 0
    rw [map_sub, hφ w₁, hφ w₂, sub_self]
  rw [hspan] at hle
  refine LinearMap.ext fun x => ?_
  exact hle (by trivial : x ∈ (⊤ : Submodule F (Fin d → K)))

/-! ## Section 4: Power-Law Contraction Recursion & Azuma–Hoeffding Drift Tail -/

/-- Auxiliary iteration of the multiplicative contraction `φ(r) ≤ (1 - p₁) φ(M r)`. -/
lemma contraction_iter {φ : ℝ → ℝ} {M p₁ r₀ : ℝ}
    (hM : 1 < M) (hp₁_lt : p₁ < 1)
    (hstep : ∀ r : ℝ, 0 < r → r ≤ r₀ → φ r ≤ (1 - p₁) * φ (M * r)) :
    ∀ k : ℕ, ∀ r : ℝ, 0 < r → M ^ k * r ≤ M * r₀ →
      φ r ≤ (1 - p₁) ^ k * φ (M ^ k * r) := by
  intro k
  induction k with
  | zero =>
    intro r _ _
    simp
  | succ k ih =>
    intro r hr hbound
    have hM_pos : 0 < M := by linarith
    have hq_nonneg : 0 ≤ 1 - p₁ := by linarith
    have hMk_ge_one : (1 : ℝ) ≤ M ^ k := one_le_pow₀ (le_of_lt hM)
    have hMk_r : M ^ k * r ≤ r₀ := by
      have h1 : M * (M ^ k * r) ≤ M * r₀ := by
        calc
          M * (M ^ k * r) = M ^ (k + 1) * r := by rw [pow_succ']; ring
          _ ≤ M * r₀ := hbound
      exact le_of_mul_le_mul_left h1 hM_pos
    have hr_le : r ≤ r₀ := by
      calc
        r = 1 * r := (one_mul r).symm
        _ ≤ M ^ k * r := mul_le_mul_of_nonneg_right hMk_ge_one (le_of_lt hr)
        _ ≤ r₀ := hMk_r
    have h1 : φ r ≤ (1 - p₁) * φ (M * r) := hstep r hr hr_le
    have h2 : φ (M * r) ≤ (1 - p₁) ^ k * φ (M ^ k * (M * r)) := by
      apply ih (M * r) (mul_pos hM_pos hr)
      calc
        M ^ k * (M * r) = M ^ (k + 1) * r := by rw [pow_succ]; ring
        _ ≤ M * r₀ := hbound
    have h3 : (1 - p₁) * φ (M * r) ≤ (1 - p₁) * ((1 - p₁) ^ k * φ (M ^ k * (M * r))) :=
      mul_le_mul_of_nonneg_left h2 hq_nonneg
    calc
      φ r ≤ (1 - p₁) * ((1 - p₁) ^ k * φ (M ^ k * (M * r))) := le_trans h1 h3
      _ = (1 - p₁) ^ (k + 1) * φ (M ^ (k + 1) * r) := by
        rw [pow_succ', pow_succ]
        ring_nf

/-- **Power-Law Contraction Recursion**: any bounded nonnegative function satisfying
`φ(r) ≤ (1 - p₁) φ(M r)` on `(0, r₀]` satisfies `φ(r) ≤ C * r^α` with explicit
`α = -log(1 - p₁) / log M > 0` and `C = r₀ ^ (-α) > 0`. -/
theorem power_law_contraction_recursion
    (φ : ℝ → ℝ) (M p₁ r₀ : ℝ)
    (hφ_le : ∀ r : ℝ, 0 < r → φ r ≤ 1)
    (hM : 1 < M) (hp₁_pos : 0 < p₁) (hp₁_lt : p₁ < 1) (hr₀ : 0 < r₀)
    (hstep : ∀ r : ℝ, 0 < r → r ≤ r₀ → φ r ≤ (1 - p₁) * φ (M * r)) :
    ∃ C > 0, ∃ α > 0, α = -Real.log (1 - p₁) / Real.log M ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → φ r ≤ C * r ^ α := by
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM
  have hq_pos : 0 < 1 - p₁ := by linarith
  have hq_lt : 1 - p₁ < 1 := by linarith
  have hlogq_neg : Real.log (1 - p₁) < 0 := Real.log_neg hq_pos hq_lt
  let α : ℝ := -Real.log (1 - p₁) / Real.log M
  have hα_pos : 0 < α := div_pos (neg_pos.mpr hlogq_neg) hlogM_pos
  let C : ℝ := r₀ ^ (-α)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hr₀ (-α)
  refine ⟨C, hC_pos, α, hα_pos, rfl, fun r hr hr_le => ?_⟩
  let x : ℝ := Real.log (r₀ / r) / Real.log M
  let k : ℕ := ⌊x⌋₊ + 1
  have hdiv_ge_one : 1 ≤ r₀ / r := (one_le_div hr).mpr hr_le
  have hx_nonneg : 0 ≤ x := div_nonneg (Real.log_nonneg hdiv_ge_one) (le_of_lt hlogM_pos)
  have hM_pos : 0 < M := by linarith
  have hk_le : (k : ℝ) ≤ x + 1 := by
    have : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_nonneg
    push_cast [k]
    linarith
  have hk_gt : x < (k : ℝ) := by
    push_cast [k]
    exact Nat.lt_floor_add_one x
  have hMk_bound : M ^ k * r ≤ M * r₀ := by
    have hlog_le : (k : ℝ) * Real.log M ≤ Real.log (M * r₀ / r) := by
      have h1 : (k : ℝ) * Real.log M ≤ (x + 1) * Real.log M :=
        mul_le_mul_of_nonneg_right hk_le (le_of_lt hlogM_pos)
      have h2 : (x + 1) * Real.log M = Real.log (r₀ / r) + Real.log M := by
        dsimp [x]
        field_simp [ne_of_gt hlogM_pos]
      have h3 : Real.log (r₀ / r) + Real.log M = Real.log (M * r₀ / r) := by
        rw [← Real.log_mul (ne_of_gt (div_pos hr₀ hr)) (ne_of_gt hM_pos)]
        congr 1
        ring
      linarith
    have hexp_le : Real.exp ((k : ℝ) * Real.log M) ≤ M * r₀ / r := by
      calc
        Real.exp ((k : ℝ) * Real.log M) ≤ Real.exp (Real.log (M * r₀ / r)) :=
          Real.exp_le_exp.mpr hlog_le
        _ = M * r₀ / r := Real.exp_log (div_pos (mul_pos hM_pos hr₀) hr)
    have hMk_eq : M ^ k = Real.exp ((k : ℝ) * Real.log M) := by
      rw [← Real.rpow_natCast M k, Real.rpow_def_of_pos hM_pos, mul_comm]
    rw [hMk_eq]
    exact (le_div_iff₀ hr).mp hexp_le
  have hiter := contraction_iter hM hp₁_lt hstep k r hr hMk_bound
  have hφ_top : φ (M ^ k * r) ≤ 1 := hφ_le (M ^ k * r) (mul_pos (pow_pos hM_pos k) hr)
  have hφ_pow : φ r ≤ (1 - p₁) ^ k := by
    calc
      φ r ≤ (1 - p₁) ^ k * φ (M ^ k * r) := hiter
      _ ≤ (1 - p₁) ^ k * 1 :=
        mul_le_mul_of_nonneg_left hφ_top (pow_nonneg (le_of_lt hq_pos) k)
      _ = (1 - p₁) ^ k := mul_one _
  have hpow_le : (1 - p₁) ^ k ≤ C * r ^ α := by
    have h1 : Real.log (r₀ / r) < (k : ℝ) * Real.log M :=
      (div_lt_iff₀ hlogM_pos).mp hk_gt
    have h2 : (k : ℝ) * Real.log (1 - p₁) < -α * Real.log (r₀ / r) := by
      have hmul : -α * ((k : ℝ) * Real.log M) < -α * Real.log (r₀ / r) := by
        have hneg : -α < 0 := neg_lt_zero.mpr hα_pos
        exact mul_lt_mul_of_neg_left h1 hneg
      have hsimp : -α * ((k : ℝ) * Real.log M) = (k : ℝ) * Real.log (1 - p₁) := by
        dsimp [α]
        field_simp [ne_of_gt hlogM_pos]
      linarith
    have h3 : -α * Real.log (r₀ / r) = (-α) * Real.log r₀ + α * Real.log r := by
      rw [Real.log_div (ne_of_gt hr₀) (ne_of_gt hr)]
      ring
    have hexp : Real.exp ((k : ℝ) * Real.log (1 - p₁)) ≤
        Real.exp ((-α) * Real.log r₀ + α * Real.log r) :=
      Real.exp_le_exp.mpr (le_of_lt (h3 ▸ h2))
    have hlhs : (1 - p₁) ^ k = Real.exp ((k : ℝ) * Real.log (1 - p₁)) := by
      rw [← Real.rpow_natCast (1 - p₁) k, Real.rpow_def_of_pos hq_pos, mul_comm]
    have hrhs : C * r ^ α = Real.exp ((-α) * Real.log r₀ + α * Real.log r) := by
      dsimp [C]
      rw [Real.rpow_def_of_pos hr₀, Real.rpow_def_of_pos hr, ← Real.exp_add]
      congr 1
      ring
    rw [hlhs, hrhs]
    exact hexp
  exact le_trans hφ_pow hpow_le

/-- Elementary quadratic upper bound `exp(u) ≤ 1 + u + u²` for `|u| ≤ 1`. -/
lemma exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hb := Real.exp_bound hu (n := 2) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, u ^ m / (m.factorial : ℝ)) = 1 + u := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hb
  have habs : Real.exp u - (1 + u) ≤ |Real.exp u - (1 + u)| := le_abs_self _
  have hcoeff : |u| ^ 2 * ((Nat.succ 2 : ℝ) / ((Nat.factorial 2 : ℝ) * 2)) ≤ u ^ 2 := by
    rw [sq_abs]
    have hle : ((Nat.succ 2 : ℝ) / ((Nat.factorial 2 : ℝ) * 2)) ≤ 1 := by norm_num
    nlinarith [sq_nonneg u]
  linarith

/-- **Bounded-Increment MGF Lemma**: for `|x| ≤ B` and `0 ≤ t` with `t * B ≤ 1`,
`exp(-t x) ≤ 1 - t x + t² B²`. -/
theorem hoeffding_bounded_mgf_bound {x B t : ℝ}
    (hx : |x| ≤ B) (ht : 0 ≤ t) (htB : t * B ≤ 1) :
    Real.exp (-t * x) ≤ 1 - t * x + t ^ 2 * B ^ 2 := by
  have hu : |-t * x| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg ht]
    calc
      t * |x| ≤ t * B := mul_le_mul_of_nonneg_left hx ht
      _ ≤ 1 := htB
  have h1 := exp_le_one_add_add_sq hu
  have hsq : (-t * x) ^ 2 ≤ t ^ 2 * B ^ 2 := by
    have hxsq : x ^ 2 ≤ B ^ 2 := by
      have : |x| ^ 2 ≤ B ^ 2 := by
        nlinarith [abs_nonneg x, hx]
      rwa [sq_abs] at this
    calc
      (-t * x) ^ 2 = t ^ 2 * x ^ 2 := by ring
      _ ≤ t ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hxsq (sq_nonneg t)
  linarith

/-- Path probability along a length-`n` word in a finite-alphabet probability tree. -/
def pathProb {V α : Type*} (P : V → α → ℝ) (next : V → α → V) :
    ∀ {n : ℕ}, V → (Fin n → α) → ℝ
  | 0, _, _ => 1
  | _ + 1, v, w => P v (w 0) * pathProb P next (next v (w 0)) (Fin.tail w)

/-- Cumulative increment along a length-`n` word in a finite-alphabet probability tree. -/
def pathSum {V α : Type*} (X : V → α → ℝ) (next : V → α → V) :
    ∀ {n : ℕ}, V → (Fin n → α) → ℝ
  | 0, _, _ => 0
  | _ + 1, v, w => X v (w 0) + pathSum X next (next v (w 0)) (Fin.tail w)

lemma pathProb_nonneg {V α : Type*} {P : V → α → ℝ} {next : V → α → V}
    (hP_nonneg : ∀ v a, 0 ≤ P v a) :
    ∀ {n : ℕ} (v : V) (w : Fin n → α), 0 ≤ pathProb P next v w
  | 0, _, _ => zero_le_one
  | _ + 1, v, w => mul_nonneg (hP_nonneg v (w 0)) (pathProb_nonneg hP_nonneg _ _)

/-- One-step exponential supermartingale contraction for bounded positive-drift increments. -/
lemma single_step_drift_mgf_bound {V α : Type*} [Fintype α]
    (P : V → α → ℝ) (X : V → α → ℝ) (B δ : ℝ)
    (hB : 0 < B) (hδ : 0 < δ)
    (hP_nonneg : ∀ v a, 0 ≤ P v a)
    (hP_sum : ∀ v, ∑ a : α, P v a = 1)
    (hX_bound : ∀ v a, |X v a| ≤ B)
    (hX_drift : ∀ v, δ ≤ ∑ a : α, P v a * X v a)
    (v : V) :
    let t := min (1 / B) (δ / (4 * B ^ 2))
    let c := min (δ / (4 * B)) (δ ^ 2 / (16 * B ^ 2))
    ∑ a : α, P v a * Real.exp (-t * (X v a - δ / 2)) ≤ Real.exp (-c) := by
  intro t c
  have ht_pos : 0 < t := lt_min (one_div_pos.mpr hB) (div_pos hδ (by positivity))
  have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
  have htB : t * B ≤ 1 := by
    have h1 : t ≤ 1 / B := min_le_left _ _
    calc
      t * B ≤ (1 / B) * B := mul_le_mul_of_nonneg_right h1 (le_of_lt hB)
      _ = 1 := one_div_mul_cancel (ne_of_gt hB)
  have hsum_mgf : ∑ a : α, P v a * Real.exp (-t * X v a) ≤
      Real.exp (-t * δ + t ^ 2 * B ^ 2) := by
    have hpoint : ∀ a : α, P v a * Real.exp (-t * X v a) ≤
        P v a * (1 - t * X v a + t ^ 2 * B ^ 2) := fun a =>
      mul_le_mul_of_nonneg_left (hoeffding_bounded_mgf_bound (hX_bound v a) ht_nonneg htB)
        (hP_nonneg v a)
    have hlin : ∑ a : α, P v a * (1 - t * X v a + t ^ 2 * B ^ 2) =
        (1 + t ^ 2 * B ^ 2) * (∑ a : α, P v a) - t * (∑ a : α, P v a * X v a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have h1 : ∑ a : α, P v a * Real.exp (-t * X v a) ≤ 1 - t * δ + t ^ 2 * B ^ 2 := by
      calc
        ∑ a : α, P v a * Real.exp (-t * X v a)
            ≤ ∑ a : α, P v a * (1 - t * X v a + t ^ 2 * B ^ 2) :=
              Finset.sum_le_sum fun a _ => hpoint a
        _ = (1 + t ^ 2 * B ^ 2) * (∑ a : α, P v a) - t * (∑ a : α, P v a * X v a) := hlin
        _ = 1 + t ^ 2 * B ^ 2 - t * (∑ a : α, P v a * X v a) := by rw [hP_sum v, mul_one]
        _ ≤ 1 + t ^ 2 * B ^ 2 - t * δ := by
          linarith [mul_le_mul_of_nonneg_left (hX_drift v) ht_nonneg]
        _ = 1 - t * δ + t ^ 2 * B ^ 2 := by ring
    have h2 : (-t * δ + t ^ 2 * B ^ 2) + 1 ≤ Real.exp (-t * δ + t ^ 2 * B ^ 2) :=
      Real.add_one_le_exp _
    linarith
  have hshift : ∑ a : α, P v a * Real.exp (-t * (X v a - δ / 2)) =
      Real.exp (t * (δ / 2)) * ∑ a : α, P v a * Real.exp (-t * X v a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hexp : Real.exp (-t * (X v a - δ / 2)) =
        Real.exp (t * (δ / 2)) * Real.exp (-t * X v a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have hexp_bound : t * (δ / 2) + (-t * δ + t ^ 2 * B ^ 2) ≤ -c := by
    have ht_le : t ≤ δ / (4 * B ^ 2) := min_le_right _ _
    have htBsq : t * B ^ 2 ≤ δ / 4 := by
      have hBsq_pos : 0 < B ^ 2 := sq_pos_of_pos hB
      calc
        t * B ^ 2 ≤ (δ / (4 * B ^ 2)) * B ^ 2 := mul_le_mul_of_nonneg_right ht_le (le_of_lt hBsq_pos)
        _ = δ / 4 := by field_simp [ne_of_gt hB]
    have hquad : t ^ 2 * B ^ 2 ≤ t * (δ / 4) := by
      calc
        t ^ 2 * B ^ 2 = t * (t * B ^ 2) := by ring
        _ ≤ t * (δ / 4) := mul_le_mul_of_nonneg_left htBsq ht_nonneg
    have hc_eq : t * (δ / 4) = c := by
      dsimp [t, c]
      rw [min_mul_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ δ / 4)]
      congr 1 <;> ring
    linarith
  calc
    ∑ a : α, P v a * Real.exp (-t * (X v a - δ / 2))
        = Real.exp (t * (δ / 2)) * ∑ a : α, P v a * Real.exp (-t * X v a) := hshift
    _ ≤ Real.exp (t * (δ / 2)) * Real.exp (-t * δ + t ^ 2 * B ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_mgf (le_of_lt (Real.exp_pos _))
    _ = Real.exp (t * (δ / 2) + (-t * δ + t ^ 2 * B ^ 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-c) := Real.exp_le_exp.mpr hexp_bound

/-- Inductive exponential supermartingale bound over a depth-`n` probability tree. -/
lemma path_mgf_drift_bound {V α : Type*} [Fintype α]
    (P : V → α → ℝ) (next : V → α → V) (X : V → α → ℝ) (B δ : ℝ)
    (hB : 0 < B) (hδ : 0 < δ)
    (hP_nonneg : ∀ v a, 0 ≤ P v a)
    (hP_sum : ∀ v, ∑ a : α, P v a = 1)
    (hX_bound : ∀ v a, |X v a| ≤ B)
    (hX_drift : ∀ v, δ ≤ ∑ a : α, P v a * X v a) :
    let t := min (1 / B) (δ / (4 * B ^ 2))
    let c := min (δ / (4 * B)) (δ ^ 2 / (16 * B ^ 2))
    ∀ (n : ℕ) (v : V),
      ∑ w : Fin n → α,
        pathProb P next v w * Real.exp (-t * (pathSum X next v w - (δ / 2) * n)) ≤
        Real.exp (-c * n) := by
  intro t c n
  induction n with
  | zero =>
    intro v
    simp [pathProb, pathSum]
  | succ n ih =>
    intro v
    have hsplit := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => α))
      (fun p : α × (Fin n → α) =>
        pathProb P next v (Fin.cons p.1 p.2) *
          Real.exp (-t * (pathSum X next v (Fin.cons p.1 p.2) - (δ / 2) * ((n + 1 : ℕ) : ℝ))))
      (fun w : Fin (n + 1) → α =>
        pathProb P next v w *
          Real.exp (-t * (pathSum X next v w - (δ / 2) * ((n + 1 : ℕ) : ℝ))))
      (fun _ => rfl)
    rw [← hsplit, Fintype.sum_prod_type]
    have hrewrite : ∀ a : α,
        (∑ w' : Fin n → α,
          pathProb P next v (Fin.cons a w') *
            Real.exp (-t * (pathSum X next v (Fin.cons a w') - (δ / 2) * ((n + 1 : ℕ) : ℝ)))) =
        (P v a * Real.exp (-t * (X v a - δ / 2))) *
          ∑ w' : Fin n → α,
            pathProb P next (next v a) w' *
              Real.exp (-t * (pathSum X next (next v a) w' - (δ / 2) * (n : ℝ))) := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w' _ => ?_
      simp only [pathProb, pathSum, Fin.cons_zero, Fin.tail_cons]
      have hexp :
          Real.exp (-t * (X v a + pathSum X next (next v a) w' - (δ / 2) * ((n + 1 : ℕ) : ℝ))) =
          Real.exp (-t * (X v a - δ / 2)) *
            Real.exp (-t * (pathSum X next (next v a) w' - (δ / 2) * (n : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    simp_rw [hrewrite]
    have hstep_ih :
        ∑ a : α, (P v a * Real.exp (-t * (X v a - δ / 2))) *
          ∑ w' : Fin n → α,
            pathProb P next (next v a) w' *
              Real.exp (-t * (pathSum X next (next v a) w' - (δ / 2) * (n : ℝ))) ≤
        (∑ a : α, P v a * Real.exp (-t * (X v a - δ / 2))) * Real.exp (-c * (n : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      exact mul_le_mul_of_nonneg_left (ih (next v a))
        (mul_nonneg (hP_nonneg v a) (le_of_lt (Real.exp_pos _)))
    have h1 := single_step_drift_mgf_bound P X B δ hB hδ hP_nonneg hP_sum hX_bound hX_drift v
    calc
      ∑ a : α, (P v a * Real.exp (-t * (X v a - δ / 2))) *
          ∑ w' : Fin n → α,
            pathProb P next (next v a) w' *
              Real.exp (-t * (pathSum X next (next v a) w' - (δ / 2) * (n : ℝ)))
          ≤ (∑ a : α, P v a * Real.exp (-t * (X v a - δ / 2))) * Real.exp (-c * (n : ℝ)) :=
            hstep_ih
      _ ≤ Real.exp (-c) * Real.exp (-c * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-c * ((n + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring

/-- **Exact Discrete-Time Azuma–Hoeffding Exponential Drift Tail Bound**:
in any finite-alphabet probability tree with uniformly bounded increments `|X| ≤ B`
and uniform positive conditional drift `≥ δ > 0`, the probability that the depth-`n`
sum satisfies `S_n ≤ (δ / 2) n` decays at most like `exp(-c n)` with explicit
`c = min (δ / (4 B)) (δ² / (16 B²)) > 0`. -/
theorem exponential_drift_tail_bound {V α : Type*} [Fintype α]
    (P : V → α → ℝ) (next : V → α → V) (X : V → α → ℝ) (B δ : ℝ)
    (hB : 0 < B) (hδ : 0 < δ)
    (hP_nonneg : ∀ v a, 0 ≤ P v a)
    (hP_sum : ∀ v, ∑ a : α, P v a = 1)
    (hX_bound : ∀ v a, |X v a| ≤ B)
    (hX_drift : ∀ v, δ ≤ ∑ a : α, P v a * X v a)
    (n : ℕ) (v : V) :
    let c := min (δ / (4 * B)) (δ ^ 2 / (16 * B ^ 2))
    0 < c ∧
      (∑ w ∈ Finset.univ.filter (fun w : Fin n → α => pathSum X next v w ≤ (δ / 2) * n),
        pathProb P next v w) ≤ Real.exp (-c * n) := by
  intro c
  have hc_pos : 0 < c := lt_min (div_pos hδ (by positivity)) (div_pos (sq_pos_of_pos hδ) (by positivity))
  refine ⟨hc_pos, ?_⟩
  let t : ℝ := min (1 / B) (δ / (4 * B ^ 2))
  have ht_pos : 0 < t := lt_min (one_div_pos.mpr hB) (div_pos hδ (by positivity))
  have hmarkov :
      (∑ w ∈ Finset.univ.filter (fun w : Fin n → α => pathSum X next v w ≤ (δ / 2) * n),
        pathProb P next v w) ≤
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → α => pathSum X next v w ≤ (δ / 2) * n),
        pathProb P next v w * Real.exp (-t * (pathSum X next v w - (δ / 2) * n)) := by
    refine Finset.sum_le_sum fun w hw => ?_
    have hle : pathSum X next v w ≤ (δ / 2) * n := (Finset.mem_filter.mp hw).2
    have harg : 0 ≤ -t * (pathSum X next v w - (δ / 2) * n) := by
      have hsub : pathSum X next v w - (δ / 2) * n ≤ 0 := by linarith
      nlinarith
    have hexp_ge : 1 ≤ Real.exp (-t * (pathSum X next v w - (δ / 2) * n)) :=
      Real.one_le_exp harg
    calc
      pathProb P next v w = pathProb P next v w * 1 := (mul_one _).symm
      _ ≤ pathProb P next v w * Real.exp (-t * (pathSum X next v w - (δ / 2) * n)) :=
        mul_le_mul_of_nonneg_left hexp_ge (pathProb_nonneg hP_nonneg v w)
  have hsub_sum :
      (∑ w ∈ Finset.univ.filter (fun w : Fin n → α => pathSum X next v w ≤ (δ / 2) * n),
        pathProb P next v w * Real.exp (-t * (pathSum X next v w - (δ / 2) * n))) ≤
      ∑ w : Fin n → α,
        pathProb P next v w * Real.exp (-t * (pathSum X next v w - (δ / 2) * n)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro w _ _
    exact mul_nonneg (pathProb_nonneg hP_nonneg v w) (le_of_lt (Real.exp_pos _))
  exact le_trans (le_trans hmarkov hsub_sum)
    (path_mgf_drift_bound P next X B δ hB hδ hP_nonneg hP_sum hX_bound hX_drift n v)

end CharpSelfAffine
