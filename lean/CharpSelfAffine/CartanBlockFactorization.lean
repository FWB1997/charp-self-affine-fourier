module

public import CharpSumProduct.SubHalfUnconditional
public import CharpSumProduct.DrinfeldAndTreePruning
public import Mathlib.Data.Matrix.Mul

/-!
# Exact Ultrametric Rank-1 Cartan Block Factorization, Sub-Probability Valuation Shells,
and Theorem 3 Bridges to Unconditional Sub-Half Multilinear Decay

This leaf module formalizes the exact algebraic Cartan block factorization and bridges it
directly to the unconditional `CharpSumProduct` harmonic-analysis and tree-pruning engines:

1. **Section 1 — Exact Zero-Error Ultrametric Rank-1 Cartan Block Factorization**:
   * `rankOneMat`, `rankOneMat_mul`, `rankOneMat_mulVec`.
   * `orderedMatProd`, `cartan_rank1_product_exact`, `cartan_chain_scalar_factorization`.
   * `alternatingCartanProd`, `alternatingCartanProd_exact`,
     `alternatingCartanProd_scalar_factorization`: exact factorization of alternating
     even-matrix / odd-rank-1 products `X₀ M₀ X₁ M₁ ⋯ M_k X_{k+1}` into `(k + 2)` completely
     decoupled scalar factors (zero error term over any commutative ring `R`).

2. **Section 2 — Valuation-Shell Sub-Probability Decomposition & Disintegration**:
   * `pushforwardMeasure`, `restrictedPushforward`, `valuation_shell_subprob_sum_le_one`,
     `valuation_shell_partition_sum`.
   * `subprob_pushforward_preserves_bound`: restricting any probability measure to a
     valuation shell and pushing forward yields a native sub-probability measure (`∑ ≤ 1`)
     preserving every Frostman bound (`pushProj` / `pushProjUnit`) and every twisted-tree
     mass upper bound with zero renormalization loss.
   * `cartan_block_expSum_eq_multiExpSum` and `alternating_cartan_block_expSum_eq_multiExpSum`:
     exact additive-character disintegration identities equating the averaged exponential sum
     over `k + 2` independent even blocks to `FiniteRingHarmonic.multiExpSum`.

3. **Section 3 — Acyclic Parameter DAG Verification & Theorem 3 Sub-Half Bridge**:
   * `cartanTreeDepthFrac`, `cartanTreeMassExp`, `acyclic_param_dag_pos`: type-level and
     analytic verification that `δ₀` depends strictly on `(f, κ')` (independent of `ε_tree`)
     and `ε_T = (ε_tree / 2) * δ₀ > 0`.
   * `theorem3_cartan_to_multilinear_decay` and `theorem3_alternating_cartan_decay`:
     unconditional polynomial decay `‖⋯‖ ≤ |F|^(-δ_ml * m)` with explicit
     `δ_ml = κ' / 2 ^ (k + 2)` via `CharpSumProduct.theorem1_8_subhalf_multilinear_expSum_decay`.

4. **Section 4 — Theorem 3(b) Alternating Tree-Pruning Bridge**:
   * `tree_pruning_to_q_power_decay`, `tree_pruning_to_q_power_decay_of_two_le`,
     `theorem3_nt_tree_alternating_pruning`, `theorem3b_nt_tree_to_multilinear_decay`:
     direct bridge from `CharpSumProduct.tree_pruning_alternating_bound` to `|F| ^ (-ε_T * m)`
     twisted-tree avoidance and full sub-half multilinear decay.

5. **Section 5 — Theorem 3(a) Unconditional Super-Half Bridge (Zero Tree Assumption)**:
   * `theorem3a_superhalf_multilinear_decay` and `theorem3a_superhalf_cartan_decay`:
     wiring `CharpSumProduct.cor1_7a_quotientTree_mass_bound_half` directly into
     `CharpSumProduct.theorem1_8_subhalf_multilinear_expSum_decay` yields 100% unconditional
     multilinear and Cartan-block exponential sum decay for every `κ' ∈ (1/2, 1)` over every
     finite field `F`, with ZERO tree-avoidance hypothesis.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset
open CharpSumProduct
open CharpSumProduct.FiniteRingHarmonic (multiExpSum biMultiExpSum)

namespace CharpSelfAffine

/-! ## Section 1: Exact Zero-Error Ultrametric Rank-1 Cartan Block Factorization -/

section RankOneCartanFactorization

/-- The rank-1 matrix `(u ⊗ v)_{i,j} = u_i * v_j` over any type with multiplication. -/
def rankOneMat {R : Type*} [Mul R] {d : ℕ} (u v : Fin d → R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of (fun i j => u i * v j)

@[simp]
lemma rankOneMat_apply {R : Type*} [Mul R] {d : ℕ} (u v : Fin d → R) (i j : Fin d) :
    rankOneMat u v i j = u i * v j := rfl

/-- Exact multiplication law for two rank-1 matrices:
`(u₁ ⊗ v₁) * (u₂ ⊗ v₂) = ⟨v₁, u₂⟩ • (u₁ ⊗ v₂)`. -/
theorem rankOneMat_mul {R : Type*} [CommSemiring R] {d : ℕ}
    (u₁ v₁ u₂ v₂ : Fin d → R) :
    rankOneMat u₁ v₁ * rankOneMat u₂ v₂ = (dotProduct v₁ u₂) • rankOneMat u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat_apply, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Exact matrix-vector action of a rank-1 matrix: `(u ⊗ v) *ᵥ x = ⟨v, x⟩ • u`. -/
theorem rankOneMat_mulVec {R : Type*} [CommSemiring R] {d : ℕ}
    (u v x : Fin d → R) :
    rankOneMat u v *ᵥ x = (dotProduct v x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, rankOneMat_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Left multiplication of a rank-1 matrix by an arbitrary matrix `A`:
`A * (u ⊗ v) = (A *ᵥ u) ⊗ v`. -/
theorem mul_rankOneMat {R : Type*} [CommSemiring R] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) (u v : Fin d → R) :
    A * rankOneMat u v = rankOneMat (A *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, rankOneMat_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Right multiplication of a rank-1 matrix by an arbitrary matrix `B`:
`(u ⊗ v) * B = u ⊗ (Bᵀ *ᵥ v)`. -/
theorem rankOneMat_mul_mat {R : Type*} [CommSemiring R] {d : ℕ}
    (u v : Fin d → R) (B : Matrix (Fin d) (Fin d) R) :
    rankOneMat u v * B = rankOneMat u (Bᵀ *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, rankOneMat_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Ordered (non-commutative) product `M 0 * M 1 * ⋯ * M (k - 1)` of `k` square matrices. -/
def orderedMatProd {R : Type*} [Semiring R] {d : ℕ} :
    ∀ {k : ℕ}, (Fin k → Matrix (Fin d) (Fin d) R) → Matrix (Fin d) (Fin d) R
  | 0, _ => 1
  | _ + 1, M => M 0 * orderedMatProd (fun j => M j.succ)

@[simp]
lemma orderedMatProd_zero {R : Type*} [Semiring R] {d : ℕ}
    (M : Fin 0 → Matrix (Fin d) (Fin d) R) :
    orderedMatProd M = 1 := rfl

@[simp]
lemma orderedMatProd_succ {R : Type*} [Semiring R] {d : ℕ} {k : ℕ}
    (M : Fin (k + 1) → Matrix (Fin d) (Fin d) R) :
    orderedMatProd M = M 0 * orderedMatProd (fun j => M j.succ) := rfl

lemma orderedMatProd_eq_list_prod {R : Type*} [Semiring R] {d : ℕ} :
    ∀ {k : ℕ} (M : Fin k → Matrix (Fin d) (Fin d) R),
      orderedMatProd M = (List.ofFn M).prod
  | 0, M => by simp [orderedMatProd]
  | k + 1, M => by
      simp [orderedMatProd, List.ofFn_succ, orderedMatProd_eq_list_prod (fun j : Fin k => M j.succ)]

/-- **Exact Zero-Error Rank-1 Cartan Block Product Formula**:
Over any commutative ring `R`, the ordered product of `k + 1` rank-1 matrices
`M_j = u_j ⊗ v_j` equals the scalar product `∏_{j=0}^{k-1} ⟨v_j, u_{j+1}⟩` times `u_0 ⊗ v_k`. -/
theorem cartan_rank1_product_exact {R : Type*} [CommRing R] {d : ℕ} :
    ∀ (k : ℕ) (u v : Fin (k + 1) → Fin d → R),
      orderedMatProd (fun j => rankOneMat (u j) (v j)) =
        (∏ j : Fin k, dotProduct (v j.castSucc) (u j.succ)) •
          rankOneMat (u 0) (v (Fin.last k))
  | 0, u, v => by
      simp [orderedMatProd, Fin.last]
  | k + 1, u, v => by
      rw [orderedMatProd_succ]
      rw [cartan_rank1_product_exact k (fun j => u j.succ) (fun j => v j.succ)]
      rw [Matrix.mul_smul, rankOneMat_mul, smul_smul, Fin.prod_univ_succ]
      congr 1
      rw [mul_comm]
      rfl

/-- **Exact Zero-Error Cartan Chain Scalar Factorization**:
For any `k + 1` rank-1 matrices `M_j = u_j ⊗ v_j`, terminal vector `x`, and dual frequency `ξ`,
the scalar pairing `⟨ξ, (∏_j M_j) *ᵥ x⟩` factors with ZERO error term as the `(k + 2)`-fold
scalar product `⟨ξ, u_0⟩ * (∏_{j < k} ⟨v_j, u_{j+1}⟩) * ⟨v_k, x⟩`. -/
theorem cartan_chain_scalar_factorization {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (u v : Fin (k + 1) → Fin d → R) (ξ x : Fin d → R) :
    dotProduct ξ (orderedMatProd (fun j => rankOneMat (u j) (v j)) *ᵥ x) =
      dotProduct ξ (u 0) *
        (∏ j : Fin k, dotProduct (v j.castSucc) (u j.succ)) *
        dotProduct (v (Fin.last k)) x := by
  rw [cartan_rank1_product_exact, Matrix.smul_mulVec, rankOneMat_mulVec,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Alternating product of `k + 2` arbitrary even-block matrices `X 0, ..., X (k + 1)`
interleaved with `k + 1` rank-1 odd Cartan blocks `M_j = u_j ⊗ v_j`:
`X_0 * M_0 * X_1 * M_1 * ⋯ * M_k * X_{k+1}`. -/
def alternatingCartanProd {R : Type*} [Semiring R] {d : ℕ} :
    ∀ {k : ℕ},
      (Fin (k + 2) → Matrix (Fin d) (Fin d) R) →
      (Fin (k + 1) → Fin d → R) →
      (Fin (k + 1) → Fin d → R) →
      Matrix (Fin d) (Fin d) R
  | 0, X, u, v => X 0 * rankOneMat (u 0) (v 0) * X 1
  | _ + 1, X, u, v =>
      X 0 * rankOneMat (u 0) (v 0) *
        alternatingCartanProd (fun j => X j.succ) (fun j => u j.succ) (fun j => v j.succ)

/-- Exact rank-1 matrix identity for `alternatingCartanProd`:
each even block `X (i + 1)` (`i : Fin k`) decouples into its own scalar factor
`⟨v_i, X_{i+1} *ᵥ u_{i+1}⟩`. -/
theorem alternatingCartanProd_exact {R : Type*} [CommRing R] {d : ℕ} :
    ∀ (k : ℕ)
      (X : Fin (k + 2) → Matrix (Fin d) (Fin d) R)
      (u v : Fin (k + 1) → Fin d → R),
      alternatingCartanProd X u v =
        (∏ i : Fin k, dotProduct (v i.castSucc) (X i.succ.castSucc *ᵥ u i.succ)) •
          rankOneMat (X 0 *ᵥ u 0) ((X (Fin.last (k + 1)))ᵀ *ᵥ v (Fin.last k))
  | 0, X, u, v => by
      simp only [alternatingCartanProd, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
      rw [mul_rankOneMat, rankOneMat_mul_mat]
      rfl
  | k + 1, X, u, v => by
      dsimp only [alternatingCartanProd]
      rw [alternatingCartanProd_exact k (fun j => X j.succ) (fun j => u j.succ) (fun j => v j.succ)]
      rw [mul_rankOneMat, Matrix.mul_smul, rankOneMat_mul, smul_smul, Fin.prod_univ_succ]
      congr 1
      rw [mul_comm]
      rfl

/-- Exact scalar factorization of `⟨ξ, (X_0 M_0 X_1 ⋯ M_k X_{k+1}) *ᵥ x⟩` into `k + 2`
completely decoupled scalar factors, one for each even block `X_0, X_1, ..., X_{k+1}`. -/
theorem alternatingCartanProd_scalar_factorization {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ)
    (X : Fin (k + 2) → Matrix (Fin d) (Fin d) R)
    (u v : Fin (k + 1) → Fin d → R)
    (ξ x : Fin d → R) :
    dotProduct ξ (alternatingCartanProd X u v *ᵥ x) =
      dotProduct ξ (X 0 *ᵥ u 0) *
        (∏ i : Fin k, dotProduct (v i.castSucc) (X i.succ.castSucc *ᵥ u i.succ)) *
        dotProduct (v (Fin.last k)) (X (Fin.last (k + 1)) *ᵥ x) := by
  rw [alternatingCartanProd_exact, Matrix.smul_mulVec, rankOneMat_mulVec,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hlast :
      dotProduct ((X (Fin.last (k + 1)))ᵀ *ᵥ v (Fin.last k)) x =
        dotProduct (v (Fin.last k)) (X (Fin.last (k + 1)) *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hlast]
  ring

end RankOneCartanFactorization

/-! ## Section 2: Valuation-Shell Sub-Probability Decomposition & Disintegration -/

section SubProbabilityAndDisintegration

/-- Pushforward of a real-valued measure `μ : α → ℝ` along a map `f : α → β`. -/
def pushforwardMeasure {α β : Type*} [Fintype α] [DecidableEq β]
    (μ : α → ℝ) (f : α → β) (b : β) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => f a = b), μ a

/-- Sub-probability pushforward obtained by restricting `μ : α → ℝ` to a subset `S : Finset α`
(e.g., a valuation shell) and pushing forward along `f : α → β` with ZERO renormalization. -/
def restrictedPushforward {α β : Type*} [DecidableEq β]
    (μ : α → ℝ) (S : Finset α) (f : α → β) (b : β) : ℝ :=
  ∑ a ∈ S.filter (fun a => f a = b), μ a

lemma restrictedPushforward_univ {α β : Type*} [Fintype α] [DecidableEq β]
    (μ : α → ℝ) (f : α → β) :
    restrictedPushforward μ Finset.univ f = pushforwardMeasure μ f := rfl

lemma restrictedPushforward_nonneg {α β : Type*} [DecidableEq β]
    {μ : α → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (S : Finset α) (f : α → β) (b : β) :
    0 ≤ restrictedPushforward μ S f b :=
  Finset.sum_nonneg fun a _ => hμ0 a

lemma restrictedPushforward_le_pushforward {α β : Type*} [Fintype α] [DecidableEq β]
    {μ : α → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (S : Finset α) (f : α → β) (b : β) :
    restrictedPushforward μ S f b ≤ pushforwardMeasure μ f b := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hμ0 a)
  exact Finset.filter_subset_filter _ (Finset.subset_univ S)

lemma restrictedPushforward_sum_eq_subset_sum {α β : Type*} [Fintype β] [DecidableEq β]
    (μ : α → ℝ) (S : Finset α) (f : α → β) :
    ∑ b : β, restrictedPushforward μ S f b = ∑ a ∈ S, μ a := by
  unfold restrictedPushforward
  exact Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_univ (f a)) μ

/-- **Valuation-Shell Native Sub-Probability Property**:
Restricting any sub-probability (or probability) measure `μ` (`μ ≥ 0`, `∑ μ ≤ 1`) to any
subset `S : Finset α` and pushing forward via `f : α → β` produces a native sub-probability
measure (`0 ≤ ν_S b` and `∑ b, ν_S b ≤ 1`) with ZERO renormalization loss. -/
theorem valuation_shell_subprob_sum_le_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {μ : α → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a : α, μ a ≤ 1)
    (S : Finset α) (f : α → β) :
    (∀ b : β, 0 ≤ restrictedPushforward μ S f b) ∧
      ∑ b : β, restrictedPushforward μ S f b ≤ 1 := by
  refine ⟨restrictedPushforward_nonneg hμ0 S f, ?_⟩
  rw [restrictedPushforward_sum_eq_subset_sum]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    fun a _ _ => hμ0 a).trans hμ1

/-- Exact additivity of valuation-shell pushforwards over a disjoint partition of `Finset.univ`. -/
theorem valuation_shell_partition_sum {α β ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (μ : α → ℝ) (f : α → β) (I : Finset ι) (S : ι → Finset α)
    (hdisj : Set.PairwiseDisjoint (I : Set ι) S)
    (hcover : I.biUnion S = Finset.univ) (b : β) :
    ∑ i ∈ I, restrictedPushforward μ (S i) f b = pushforwardMeasure μ f b := by
  unfold restrictedPushforward pushforwardMeasure
  rw [← Finset.sum_biUnion]
  · congr 1
    rw [← hcover, Finset.filter_biUnion]
  · intro i hi j hj hij
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj hi hj hij)

lemma subprob_pushforward_preserves_subset_sum {α β : Type*} [Fintype α] [DecidableEq β]
    {μ : α → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (S : Finset α) (f : α → β) (T : Finset β) :
    ∑ b ∈ T, restrictedPushforward μ S f b ≤ ∑ b ∈ T, pushforwardMeasure μ f b :=
  Finset.sum_le_sum fun b _ => restrictedPushforward_le_pushforward hμ0 S f b

lemma subprob_pushforward_preserves_pushProj_bound
    {α F : Type*} [Fintype α] [Fintype F] [DecidableEq F] {m k : ℕ} (hk : k ≤ m)
    {μ : α → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (S : Finset α) (f : α → TruncPoly F m)
    (y : TruncPoly F k) :
    pushProj hk (restrictedPushforward μ S f) y ≤
      pushProj hk (pushforwardMeasure μ f) y :=
  subprob_pushforward_preserves_subset_sum hμ0 S f _

lemma subprob_pushforward_preserves_pushProjUnit_bound
    {α F : Type*} [Fintype α] [CommRing F] [Fintype F] [DecidableEq F] {m k : ℕ} (hk : k ≤ m)
    {μ : α → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (S : Finset α) (g : α → (TruncPoly F m)ˣ)
    (y : (TruncPoly F k)ˣ) :
    pushProjUnit hk (restrictedPushforward μ S g) y ≤
      pushProjUnit hk (pushforwardMeasure μ g) y :=
  subprob_pushforward_preserves_subset_sum hμ0 S g _

lemma subprob_pushforward_preserves_tree_bound
    {α F : Type*} [Fintype α] [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}
    {μ : α → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (S : Finset α) (g : α → (TruncPoly F m)ˣ)
    (B : Finset (TruncPoly F m)ˣ) :
    ∑ b ∈ B, restrictedPushforward μ S g b ≤ ∑ b ∈ B, pushforwardMeasure μ g b :=
  subprob_pushforward_preserves_subset_sum hμ0 S g B

/-- **Zero-Renormalization Preservation of Frostman and Twisted-Tree Bounds**:
Restricting a probability measure `μ` to any shell `S` and pushing forward to `(TruncPoly F m)ˣ`
preserves BOTH every level-`r` Frostman upper bound (`pushProjUnit`) AND every twisted-tree
mass upper bound simultaneously, matching the native `∑ ≤ 1` sub-probability signature of
`theorem1_8_subhalf_multilinear_expSum_decay` with zero renormalization factor. -/
theorem subprob_pushforward_preserves_bound
    {α F : Type*} [Fintype α] [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}
    {μ : α → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a : α, μ a ≤ 1)
    (S : Finset α) (g : α → (TruncPoly F m)ˣ)
    (C_frost : (r : ℕ) → r ≤ m → ℝ)
    (h_frost : ∀ (r : ℕ) (hr : r ≤ m) (y : (TruncPoly F r)ˣ),
      pushProjUnit hr (pushforwardMeasure μ g) y ≤ C_frost r hr)
    (C_tree : Finset (TruncPoly F m)ˣ → ℝ)
    (h_tree : ∀ B : Finset (TruncPoly F m)ˣ,
      ∑ b ∈ B, pushforwardMeasure μ g b ≤ C_tree B) :
    let ν_S := restrictedPushforward μ S g
    (∀ b, 0 ≤ ν_S b) ∧
    (∑ b, ν_S b ≤ 1) ∧
    (∀ (r : ℕ) (hr : r ≤ m) (y : (TruncPoly F r)ˣ), pushProjUnit hr ν_S y ≤ C_frost r hr) ∧
    (∀ B : Finset (TruncPoly F m)ˣ, ∑ b ∈ B, ν_S b ≤ C_tree B) := by
  have hsub := valuation_shell_subprob_sum_le_one hμ0 hμ1 S g
  refine ⟨hsub.1, hsub.2, fun r hr y => ?_, fun B => ?_⟩
  · exact (subprob_pushforward_preserves_pushProjUnit_bound hr hμ0 S g y).trans (h_frost r hr y)
  · exact (subprob_pushforward_preserves_tree_bound hμ0 S g B).trans (h_tree B)

/-- Fiberwise integration identity for `restrictedPushforward` with a complex-valued integrand. -/
private lemma sum_restrictedPushforward_mul {α β : Type*} [Fintype β] [DecidableEq β]
    (w : α → ℝ) (S : Finset α) (f : α → β) (φ : β → ℂ) :
    ∑ b : β, (restrictedPushforward w S f b : ℂ) * φ b =
      ∑ a ∈ S, (w a : ℂ) * φ (f a) := by
  unfold restrictedPushforward
  have hstep : ∀ b : β,
      ((∑ a ∈ S.filter (fun a => f a = b), w a : ℝ) : ℂ) * φ b =
        ∑ a ∈ S.filter (fun a => f a = b), (w a : ℂ) * φ (f a) := by
    intro b
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]
  simp_rw [hstep]
  exact Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_univ (f a))
    (fun a => (w a : ℂ) * φ (f a))

/-- Product-of-pushforwards fiberwise identity on `Fin k`-indexed independent blocks. -/
private lemma sum_pi_restrictedPushforward_mul
    {k : ℕ} {Ω : Fin k → Type*} {β : Type*} [Fintype β] [DecidableEq β]
    (w : ∀ i : Fin k, Ω i → ℝ) (S : ∀ i : Fin k, Finset (Ω i))
    (g : ∀ i : Fin k, Ω i → β) (φ : (Fin k → β) → ℂ) :
    ∑ u : Fin k → β,
      (∏ i : Fin k, (restrictedPushforward (w i) (S i) (g i) (u i) : ℂ)) * φ u =
    ∑ ω ∈ Fintype.piFinset S,
      (∏ i : Fin k, (w i (ω i) : ℂ)) * φ (fun i => g i (ω i)) := by
  have hprod : ∀ u : Fin k → β,
      (∏ i : Fin k, (restrictedPushforward (w i) (S i) (g i) (u i) : ℂ)) =
        ∑ ω ∈ (Fintype.piFinset S).filter (fun ω => (fun i => g i (ω i)) = u),
          ∏ i : Fin k, (w i (ω i) : ℂ) := by
    intro u
    unfold restrictedPushforward
    simp_rw [Complex.ofReal_sum]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω
    simp only [Fintype.mem_piFinset, Finset.mem_filter, funext_iff]
    constructor
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
    · rintro ⟨h1, h2⟩ i
      exact ⟨h1 i, h2 i⟩
  have hstep : ∀ u : Fin k → β,
      (∏ i : Fin k, (restrictedPushforward (w i) (S i) (g i) (u i) : ℂ)) * φ u =
        ∑ ω ∈ (Fintype.piFinset S).filter (fun ω => (fun i => g i (ω i)) = u),
          (∏ i : Fin k, (w i (ω i) : ℂ)) * φ (fun i => g i (ω i)) := by
    intro u
    rw [hprod u, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [(Finset.mem_filter.mp hω).2]
  simp_rw [hstep]
  exact Finset.sum_fiberwise_of_maps_to (s := Fintype.piFinset S) (t := Finset.univ)
    (g := fun ω i => g i (ω i)) (fun ω _ => Finset.mem_univ _)
    (fun ω => (∏ i : Fin k, (w i (ω i) : ℂ)) * φ (fun i => g i (ω i)))

/-- **Exact Cartan Block Additive-Character Disintegration Identity (General Finite Ring)**:
Averaging an additive character `ψ` over `k + 2` independent finite blocks `(ω₀, ω_mid, ω₁)`
restricted to subsets `(S₀, S_mid, S₁)` equals `multiExpSum ψ ξ_eff μ₀ σ μ₁` for the pushed-forward
sub-probability laws `μ₀`, `σ`, `μ₁`. -/
theorem cartan_block_expSum_eq_multiExpSum_ring
    {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    (ψ : AddChar R ℂ) (ξ_eff : R)
    {k : ℕ} {Ω₀ Ω₁ : Type*} {Ω_mid : Fin k → Type*}
    (w₀ : Ω₀ → ℝ) (w_mid : ∀ i : Fin k, Ω_mid i → ℝ) (w₁ : Ω₁ → ℝ)
    (S₀ : Finset Ω₀) (S_mid : ∀ i : Fin k, Finset (Ω_mid i)) (S₁ : Finset Ω₁)
    (f₀ : Ω₀ → R) (g : ∀ i : Fin k, Ω_mid i → Rˣ) (f₁ : Ω₁ → R) :
    ∑ ω₀ ∈ S₀, ∑ ω₁ ∈ S₁, ∑ ω_mid ∈ Fintype.piFinset S_mid,
      ((w₀ ω₀ : ℂ) * (w₁ ω₁ : ℂ) * ∏ i : Fin k, (w_mid i (ω_mid i) : ℂ)) *
        ψ (ξ_eff * f₀ ω₀ * f₁ ω₁ * ∏ i : Fin k, (g i (ω_mid i)).val) =
    multiExpSum ψ ξ_eff
      (restrictedPushforward w₀ S₀ f₀)
      (fun i => restrictedPushforward (w_mid i) (S_mid i) (g i))
      (restrictedPushforward w₁ S₁ f₁) := by
  unfold multiExpSum
  symm
  have h1 :
      (∑ x : R, ∑ y : R, ∑ u : Fin k → Rˣ,
          ((restrictedPushforward w₀ S₀ f₀ x : ℂ) *
            (restrictedPushforward w₁ S₁ f₁ y : ℂ) *
            ∏ i : Fin k, (restrictedPushforward (w_mid i) (S_mid i) (g i) (u i) : ℂ)) *
            ψ (ξ_eff * x * y * ∏ i : Fin k, (u i).val)) =
      ∑ x : R, (restrictedPushforward w₀ S₀ f₀ x : ℂ) *
        (∑ y : R, (restrictedPushforward w₁ S₁ f₁ y : ℂ) *
          (∑ u : Fin k → Rˣ,
            (∏ i : Fin k, (restrictedPushforward (w_mid i) (S_mid i) (g i) (u i) : ℂ)) *
              ψ (ξ_eff * x * y * ∏ i : Fin k, (u i).val))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  rw [h1]
  simp_rw [sum_pi_restrictedPushforward_mul, sum_restrictedPushforward_mul]
  refine Finset.sum_congr rfl fun ω₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω_mid _ => ?_
  ring

/-- **Exact Cartan Block Additive-Character Disintegration Identity on `TruncPoly F m`**:
Specialized to the canonical residue character `CharpSumProduct.residueChar F m hm` and a unit
effective frequency `ξ_eff : (TruncPoly F m)ˣ`. -/
theorem cartan_block_expSum_eq_multiExpSum
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m : ℕ} (hm : 0 < m)
    (ξ_eff : (TruncPoly F m)ˣ)
    {k : ℕ} {Ω₀ Ω₁ : Type*} {Ω_mid : Fin k → Type*}
    (w₀ : Ω₀ → ℝ) (w_mid : ∀ i : Fin k, Ω_mid i → ℝ) (w₁ : Ω₁ → ℝ)
    (S₀ : Finset Ω₀) (S_mid : ∀ i : Fin k, Finset (Ω_mid i)) (S₁ : Finset Ω₁)
    (f₀ : Ω₀ → TruncPoly F m) (g : ∀ i : Fin k, Ω_mid i → (TruncPoly F m)ˣ)
    (f₁ : Ω₁ → TruncPoly F m) :
    ∑ ω₀ ∈ S₀, ∑ ω₁ ∈ S₁, ∑ ω_mid ∈ Fintype.piFinset S_mid,
      ((w₀ ω₀ : ℂ) * (w₁ ω₁ : ℂ) * ∏ i : Fin k, (w_mid i (ω_mid i) : ℂ)) *
        residueChar F m hm (ξ_eff.val * f₀ ω₀ * f₁ ω₁ * ∏ i : Fin k, (g i (ω_mid i)).val) =
    multiExpSum (residueChar F m hm) ξ_eff.val
      (restrictedPushforward w₀ S₀ f₀)
      (fun i => restrictedPushforward (w_mid i) (S_mid i) (g i))
      (restrictedPushforward w₁ S₁ f₁) :=
  cartan_block_expSum_eq_multiExpSum_ring (residueChar F m hm) ξ_eff.val
    w₀ w_mid w₁ S₀ S_mid S₁ f₀ g f₁

/-- Assemble `k + 2` even block matrices `X_0, X_1, ..., X_{k+1}` from the three independent
block realizations `(X₀ ω₀, (X_mid i (ω_mid i))_{i < k}, X₁ ω₁)`. -/
def assembleEvenBlocks {R : Type*} {d k : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) R)
    (A_mid : Fin k → Matrix (Fin d) (Fin d) R)
    (A₁ : Matrix (Fin d) (Fin d) R) :
    Fin (k + 2) → Matrix (Fin d) (Fin d) R :=
  Fin.cons A₀ (Fin.snoc A_mid A₁)

@[simp]
lemma assembleEvenBlocks_zero {R : Type*} {d k : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) R)
    (A_mid : Fin k → Matrix (Fin d) (Fin d) R)
    (A₁ : Matrix (Fin d) (Fin d) R) :
    assembleEvenBlocks A₀ A_mid A₁ 0 = A₀ := rfl

@[simp]
lemma assembleEvenBlocks_mid {R : Type*} {d k : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) R)
    (A_mid : Fin k → Matrix (Fin d) (Fin d) R)
    (A₁ : Matrix (Fin d) (Fin d) R) (i : Fin k) :
    assembleEvenBlocks A₀ A_mid A₁ i.succ.castSucc = A_mid i := by
  have h : (i.succ.castSucc : Fin (k + 2)) = (i.castSucc : Fin (k + 1)).succ := by
    ext
    rfl
  rw [h]
  simp [assembleEvenBlocks]

@[simp]
lemma assembleEvenBlocks_last {R : Type*} {d k : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) R)
    (A_mid : Fin k → Matrix (Fin d) (Fin d) R)
    (A₁ : Matrix (Fin d) (Fin d) R) :
    assembleEvenBlocks A₀ A_mid A₁ (Fin.last (k + 1)) = A₁ := by
  have h : (Fin.last (k + 1) : Fin (k + 2)) = (Fin.last k).succ := by
    ext
    rfl
  rw [h]
  simp [assembleEvenBlocks]

/-- **Exact Alternating Cartan Block Matrix-Product Disintegration Identity**:
Combines `alternatingCartanProd_scalar_factorization` with `cartan_block_expSum_eq_multiExpSum`:
when the `k + 1` fixed odd blocks are rank-1 Cartan blocks `M_j = u_j ⊗ v_j` and on the good
valuation shells `S_mid i` each intermediate scalar pairing `⟨v_i, X_mid i (ω_mid i) *ᵥ u_{i+1}⟩`
is a unit `g i (ω_mid i) : (TruncPoly F m)ˣ`, the averaged exponential sum of the alternating
matrix product `X_0 M_0 X_1 ⋯ M_k X_{k+1}` equals `multiExpSum` identically (zero error). -/
theorem alternating_cartan_block_expSum_eq_multiExpSum
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m d k : ℕ} (hm : 0 < m)
    (ξ_eff : (TruncPoly F m)ˣ)
    (u v : Fin (k + 1) → Fin d → TruncPoly F m)
    (ξ x : Fin d → TruncPoly F m)
    {Ω₀ Ω₁ : Type*} {Ω_mid : Fin k → Type*}
    (w₀ : Ω₀ → ℝ) (w_mid : ∀ i : Fin k, Ω_mid i → ℝ) (w₁ : Ω₁ → ℝ)
    (S₀ : Finset Ω₀) (S_mid : ∀ i : Fin k, Finset (Ω_mid i)) (S₁ : Finset Ω₁)
    (X₀ : Ω₀ → Matrix (Fin d) (Fin d) (TruncPoly F m))
    (X_mid : ∀ i : Fin k, Ω_mid i → Matrix (Fin d) (Fin d) (TruncPoly F m))
    (X₁ : Ω₁ → Matrix (Fin d) (Fin d) (TruncPoly F m))
    (g : ∀ i : Fin k, Ω_mid i → (TruncPoly F m)ˣ)
    (hg : ∀ (i : Fin k) (ω : Ω_mid i), ω ∈ S_mid i →
      dotProduct (v i.castSucc) (X_mid i ω *ᵥ u i.succ) = (g i ω).val) :
    ∑ ω₀ ∈ S₀, ∑ ω₁ ∈ S₁, ∑ ω_mid ∈ Fintype.piFinset S_mid,
      ((w₀ ω₀ : ℂ) * (w₁ ω₁ : ℂ) * ∏ i : Fin k, (w_mid i (ω_mid i) : ℂ)) *
        residueChar F m hm
          (ξ_eff.val * dotProduct ξ
            (alternatingCartanProd
              (assembleEvenBlocks (X₀ ω₀) (fun i => X_mid i (ω_mid i)) (X₁ ω₁)) u v *ᵥ x)) =
    multiExpSum (residueChar F m hm) ξ_eff.val
      (restrictedPushforward w₀ S₀ (fun ω₀ => dotProduct ξ (X₀ ω₀ *ᵥ u 0)))
      (fun i => restrictedPushforward (w_mid i) (S_mid i) (g i))
      (restrictedPushforward w₁ S₁ (fun ω₁ => dotProduct (v (Fin.last k)) (X₁ ω₁ *ᵥ x))) := by
  rw [← cartan_block_expSum_eq_multiExpSum F hm ξ_eff w₀ w_mid w₁ S₀ S_mid S₁
    (fun ω₀ => dotProduct ξ (X₀ ω₀ *ᵥ u 0)) g
    (fun ω₁ => dotProduct (v (Fin.last k)) (X₁ ω₁ *ᵥ x))]
  refine Finset.sum_congr rfl fun ω₀ _ => Finset.sum_congr rfl fun ω₁ _ =>
    Finset.sum_congr rfl fun ω_mid hω_mid => ?_
  rw [alternatingCartanProd_scalar_factorization]
  simp only [assembleEvenBlocks_zero, assembleEvenBlocks_mid, assembleEvenBlocks_last]
  have hprod :
      (∏ i : Fin k, dotProduct (v i.castSucc) (X_mid i (ω_mid i) *ᵥ u i.succ)) =
        ∏ i : Fin k, (g i (ω_mid i)).val := by
    refine Finset.prod_congr rfl fun i _ => hg i (ω_mid i) ((Fintype.mem_piFinset.mp hω_mid) i)
  rw [hprod]
  congr 2
  ring

end SubProbabilityAndDisintegration

/-! ## Section 3: Acyclic Parameter DAG Verification & Theorem 3 Sub-Half Bridge -/

section Theorem3SubHalfBridge

/-- Depth fraction `δ₀(f, κ')` for twisted-tree avoidance in the strictly acyclic parameter DAG.
Notice that its type signature depends ONLY on `(f, κ')` — completely independent of `ε_tree`. -/
noncomputable def cartanTreeDepthFrac (f : ℕ) (κ' : ℝ) : ℝ :=
  let η : ℝ := κ' / 3
  let r₀ : ℕ := Nat.ceil (6 / κ')
  let r₁ : ℕ := Nat.ceil (3 / κ')
  η / (16 * (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ)))

/-- Twisted-tree mass exponent `ε_T(f, κ', ε_tree) = (ε_tree / 2) * δ₀(f, κ')` in the strictly
acyclic parameter DAG. -/
noncomputable def cartanTreeMassExp (f : ℕ) (κ' ε_tree : ℝ) : ℝ :=
  (ε_tree / 2) * cartanTreeDepthFrac f κ'

/-- **Acyclic Parameter DAG Positivity & Upper-Bound Verification**:
For any prime `p`, finite field `F` of degree `f = [F : 𝔽_p]`, `κ' ∈ (0, 1)`, and `ε_tree > 0`:
1. `0 < δ₀(f, κ')`,
2. `δ₀(f, κ') ≤ 1 / 400`,
3. `0 < ε_T(f, κ', ε_tree)`. -/
theorem acyclic_param_dag_pos
    (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F]
    {κ' ε_tree : ℝ} (hκ'_pos : 0 < κ') (hκ'_lt1 : κ' < 1) (hε_tree_pos : 0 < ε_tree) :
    let f : ℕ := Module.finrank (ZMod p) F
    0 < cartanTreeDepthFrac f κ' ∧
      cartanTreeDepthFrac f κ' ≤ 1 / 400 ∧
      0 < cartanTreeMassExp f κ' ε_tree := by
  intro f
  have hf_ge1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast (Module.finrank_pos : 0 < f)
  have hr₀_ge6 : (6 : ℝ) ≤ (Nat.ceil (6 / κ') : ℝ) := by
    have h1 : (6 : ℝ) ≤ 6 / κ' := (le_div_iff₀ hκ'_pos).mpr (by nlinarith)
    exact h1.trans (Nat.le_ceil _)
  have hr₁_ge3 : (3 : ℝ) ≤ (Nat.ceil (3 / κ') : ℝ) := by
    have h1 : (3 : ℝ) ≤ 3 / κ' := (le_div_iff₀ hκ'_pos).mpr (by nlinarith)
    exact h1.trans (Nat.le_ceil _)
  have hdenom_ge :
      (29 : ℝ) ≤ 4 * (f : ℝ) * (Nat.ceil (6 / κ') : ℝ) +
        (Nat.ceil (3 / κ') : ℝ) + 2 * (f : ℝ) := by
    have h4fr : (24 : ℝ) ≤ 4 * (f : ℝ) * (Nat.ceil (6 / κ') : ℝ) := by
      calc
        (24 : ℝ) = 4 * 1 * 6 := by norm_num
        _ ≤ 4 * (f : ℝ) * (Nat.ceil (6 / κ') : ℝ) := by gcongr
    linarith
  have hδ₀_pos : 0 < cartanTreeDepthFrac f κ' := by
    unfold cartanTreeDepthFrac
    dsimp only
    have hdenom_pos :
        0 < 4 * (f : ℝ) * (Nat.ceil (6 / κ') : ℝ) +
          (Nat.ceil (3 / κ') : ℝ) + 2 * (f : ℝ) := by linarith
    positivity
  have hδ₀_le : cartanTreeDepthFrac f κ' ≤ 1 / 400 := by
    unfold cartanTreeDepthFrac
    dsimp only
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hεT_pos : 0 < cartanTreeMassExp f κ' ε_tree := by
    unfold cartanTreeMassExp
    positivity
  exact ⟨hδ₀_pos, hδ₀_le, hεT_pos⟩

/-- **Theorem 3 Sub-Half Bridge (`theorem3_cartan_to_multilinear_decay`)**:
Directly invokes `CharpSumProduct.theorem1_8_subhalf_multilinear_expSum_decay` along the strictly
acyclic parameter DAG `(f, κ') ↦ δ₀(f, κ')` and `(δ₀, ε_tree) ↦ ε_T = (ε_tree / 2) * δ₀`:
any Cartan-factorized `(k + 2)`-block exponential sum with Frostman exponent `κ' ∈ (0, 1)` and
twisted-tree mass bound `|F|^(-ε_T * m)` at depth `⌈δ₀ * m⌉` satisfies the unconditional
polynomial decay bound `‖⋯‖ ≤ |F|^(-δ_ml * m)` with explicit `δ_ml = κ' / 2 ^ (k + 2)`. -/
theorem theorem3_cartan_to_multilinear_decay :
    ∃ (c₁ c₂ c₃ c₀ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₀ ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
        [CharP F p] [Algebra (ZMod p) F]
        (κ' ε_tree : ℝ),
        0 < κ' → κ' < 1 → 0 < ε_tree →
        let f : ℕ := Module.finrank (ZMod p) F
        let η : ℝ := κ' / 3
        let δ₀ : ℝ := cartanTreeDepthFrac f κ'
        let ε_T : ℝ := cartanTreeMassExp f κ' ε_tree
        let ε_flat : ℝ :=
          min (c₁ * κ' * κ' * η ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3))
            (min (c₂ * κ' ^ 3 * η / (f : ℝ)) (c₃ * ε_T))
        let ε₀ : ℝ :=
          min (c₀ * min (κ' * η / (p : ℝ) ^ 3) (min (κ' ^ 2 * δ₀) ε_T)) (κ' / 6)
        let k : ℕ := Nat.ceil ((1 - κ' / 3) / ε_flat)
        let δ_ml : ℝ := κ' / (2 : ℝ) ^ (k + 2)
        ∃ m₀ : ℕ, ∀ (m : ℕ) (hm : 0 < m), m₀ ≤ m → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
          ∀ {Ω₀ Ω₁ : Type*} {Ω_mid : Fin k → Type*}
            (w₀ : Ω₀ → ℝ) (w_mid : ∀ i : Fin k, Ω_mid i → ℝ) (w₁ : Ω₁ → ℝ)
            (S₀ : Finset Ω₀) (S_mid : ∀ i : Fin k, Finset (Ω_mid i)) (S₁ : Finset Ω₁)
            (f₀ : Ω₀ → TruncPoly F m) (g : ∀ i : Fin k, Ω_mid i → (TruncPoly F m)ˣ)
            (f₁ : Ω₁ → TruncPoly F m),
            let μ₀ := restrictedPushforward w₀ S₀ f₀
            let σ := fun i => restrictedPushforward (w_mid i) (S_mid i) (g i)
            let μ₁ := restrictedPushforward w₁ S₁ f₁
            (∀ x, 0 ≤ μ₀ x) → (∑ x, μ₀ x ≤ 1) →
            (∀ y, 0 ≤ μ₁ y) → (∑ y, μ₁ y ≤ 1) →
            (∀ j b, 0 ≤ σ j b) → (∀ j, ∑ b, σ j b ≤ 1) →
            (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : TruncPoly F r,
                pushProj hr μ₀ y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : TruncPoly F r,
                pushProj hr μ₁ y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (j : Fin k) (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : (TruncPoly F r)ˣ,
                pushProjUnit hr (σ j) y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (j : Fin k) (d : ℕ) (E : Subfield F) (γ : Fˣ), isAdmissibleTreeParam d E →
              ∀ (B : Finset (TruncPoly F m)ˣ),
                isQuotientTwistedTree d E γ (Nat.ceil (δ₀ * (m : ℝ))) B →
                ∑ b ∈ B, σ j b ≤ (Fintype.card F : ℝ) ^ (-ε_T * (m : ℝ))) →
            ∀ ξ_eff : (TruncPoly F m)ˣ,
              ‖∑ ω₀ ∈ S₀, ∑ ω₁ ∈ S₁, ∑ ω_mid ∈ Fintype.piFinset S_mid,
                  ((w₀ ω₀ : ℂ) * (w₁ ω₁ : ℂ) * ∏ i : Fin k, (w_mid i (ω_mid i) : ℂ)) *
                    residueChar F m hm
                      (ξ_eff.val * f₀ ω₀ * f₁ ω₁ * ∏ i : Fin k, (g i (ω_mid i)).val)‖ ≤
                (Fintype.card F : ℝ) ^ (-δ_ml * (m : ℝ)) := by
  obtain ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, hthm18⟩ :=
    CharpSumProduct.theorem1_8_subhalf_multilinear_expSum_decay
  refine ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, ?_⟩
  intro p hp F _ _ _ _ _ κ' ε_tree hκ'_pos hκ'_lt1 hε_tree_pos f η δ₀ ε_T ε_flat ε₀ k δ_ml
  have hdag := acyclic_param_dag_pos p F hκ'_pos hκ'_lt1 hε_tree_pos
  have hεT_pos : 0 < ε_T := hdag.2.2
  obtain ⟨m₀, hm₀⟩ := hthm18 p F κ' ε_T hκ'_pos hκ'_lt1 hεT_pos
  refine ⟨m₀, ?_⟩
  intro m hm hm_ge ε hε_pos hε_le Ω₀ Ω₁ Ω_mid w₀ w_mid w₁ S₀ S_mid S₁ f₀ g f₁
    μ₀ σ μ₁ hμ₀_nn hμ₀_sum hμ₁_nn hμ₁_sum hσ_nn hσ_sum hμ₀_f hμ₁_f hσ_f hσ_tree ξ_eff
  rw [cartan_block_expSum_eq_multiExpSum F hm ξ_eff w₀ w_mid w₁ S₀ S_mid S₁ f₀ g f₁]
  exact (hm₀ m hm hm_ge ε hε_pos hε_le μ₀ μ₁ σ hμ₀_nn hμ₀_sum hμ₁_nn hμ₁_sum
    hσ_nn hσ_sum hμ₀_f hμ₁_f hσ_f hσ_tree ξ_eff).1

/-- **End-to-End Alternating Cartan Matrix-Product Decay (Sub-Half Regime)**:
Combines `alternating_cartan_block_expSum_eq_multiExpSum` and
`theorem3_cartan_to_multilinear_decay` to bound the averaged exponential sum of
`alternatingCartanProd` over `k + 2` independent even matrix blocks interleaved with `k + 1`
rank-1 odd Cartan blocks (from `2k + 3` alternating interior blocks, or `2k + 5` with outer
boundary blocks absorbed into `ξ` and `x`). -/
theorem theorem3_alternating_cartan_decay :
    ∃ (c₁ c₂ c₃ c₀ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₀ ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
        [CharP F p] [Algebra (ZMod p) F]
        (κ' ε_tree : ℝ),
        0 < κ' → κ' < 1 → 0 < ε_tree →
        let f : ℕ := Module.finrank (ZMod p) F
        let η : ℝ := κ' / 3
        let δ₀ : ℝ := cartanTreeDepthFrac f κ'
        let ε_T : ℝ := cartanTreeMassExp f κ' ε_tree
        let ε_flat : ℝ :=
          min (c₁ * κ' * κ' * η ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3))
            (min (c₂ * κ' ^ 3 * η / (f : ℝ)) (c₃ * ε_T))
        let ε₀ : ℝ :=
          min (c₀ * min (κ' * η / (p : ℝ) ^ 3) (min (κ' ^ 2 * δ₀) ε_T)) (κ' / 6)
        let k : ℕ := Nat.ceil ((1 - κ' / 3) / ε_flat)
        let δ_ml : ℝ := κ' / (2 : ℝ) ^ (k + 2)
        ∃ m₀ : ℕ, ∀ (m d : ℕ) (hm : 0 < m), m₀ ≤ m → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
          ∀ (u v : Fin (k + 1) → Fin d → TruncPoly F m)
            (ξ x : Fin d → TruncPoly F m)
            {Ω₀ Ω₁ : Type*} {Ω_mid : Fin k → Type*}
            (w₀ : Ω₀ → ℝ) (w_mid : ∀ i : Fin k, Ω_mid i → ℝ) (w₁ : Ω₁ → ℝ)
            (S₀ : Finset Ω₀) (S_mid : ∀ i : Fin k, Finset (Ω_mid i)) (S₁ : Finset Ω₁)
            (X₀ : Ω₀ → Matrix (Fin d) (Fin d) (TruncPoly F m))
            (X_mid : ∀ i : Fin k, Ω_mid i → Matrix (Fin d) (Fin d) (TruncPoly F m))
            (X₁ : Ω₁ → Matrix (Fin d) (Fin d) (TruncPoly F m))
            (g : ∀ i : Fin k, Ω_mid i → (TruncPoly F m)ˣ),
            (∀ (i : Fin k) (ω : Ω_mid i), ω ∈ S_mid i →
              dotProduct (v i.castSucc) (X_mid i ω *ᵥ u i.succ) = (g i ω).val) →
            let μ₀ := restrictedPushforward w₀ S₀ (fun ω₀ => dotProduct ξ (X₀ ω₀ *ᵥ u 0))
            let σ := fun i => restrictedPushforward (w_mid i) (S_mid i) (g i)
            let μ₁ := restrictedPushforward w₁ S₁
              (fun ω₁ => dotProduct (v (Fin.last k)) (X₁ ω₁ *ᵥ x))
            (∀ a, 0 ≤ μ₀ a) → (∑ a, μ₀ a ≤ 1) →
            (∀ y, 0 ≤ μ₁ y) → (∑ y, μ₁ y ≤ 1) →
            (∀ j b, 0 ≤ σ j b) → (∀ j, ∑ b, σ j b ≤ 1) →
            (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : TruncPoly F r,
                pushProj hr μ₀ y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : TruncPoly F r,
                pushProj hr μ₁ y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (j : Fin k) (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : (TruncPoly F r)ˣ,
                pushProjUnit hr (σ j) y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (j : Fin k) (d₀ : ℕ) (E : Subfield F) (γ : Fˣ), isAdmissibleTreeParam d₀ E →
              ∀ (B : Finset (TruncPoly F m)ˣ),
                isQuotientTwistedTree d₀ E γ (Nat.ceil (δ₀ * (m : ℝ))) B →
                ∑ b ∈ B, σ j b ≤ (Fintype.card F : ℝ) ^ (-ε_T * (m : ℝ))) →
            ∀ ξ_eff : (TruncPoly F m)ˣ,
              ‖∑ ω₀ ∈ S₀, ∑ ω₁ ∈ S₁, ∑ ω_mid ∈ Fintype.piFinset S_mid,
                  ((w₀ ω₀ : ℂ) * (w₁ ω₁ : ℂ) * ∏ i : Fin k, (w_mid i (ω_mid i) : ℂ)) *
                    residueChar F m hm
                      (ξ_eff.val * dotProduct ξ
                        (alternatingCartanProd
                          (assembleEvenBlocks (X₀ ω₀) (fun i => X_mid i (ω_mid i)) (X₁ ω₁))
                          u v *ᵥ x))‖ ≤
                (Fintype.card F : ℝ) ^ (-δ_ml * (m : ℝ)) := by
  obtain ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, hthm3⟩ := theorem3_cartan_to_multilinear_decay
  refine ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, ?_⟩
  intro p hp F _ _ _ _ _ κ' ε_tree hκ'_pos hκ'_lt1 hε_tree_pos f η δ₀ ε_T ε_flat ε₀ k δ_ml
  obtain ⟨m₀, hm₀⟩ := hthm3 p F κ' ε_tree hκ'_pos hκ'_lt1 hε_tree_pos
  refine ⟨m₀, ?_⟩
  intro m d hm hm_ge ε hε_pos hε_le u v ξ x Ω₀ Ω₁ Ω_mid w₀ w_mid w₁ S₀ S_mid S₁
    X₀ X_mid X₁ g hg μ₀ σ μ₁ hμ₀_nn hμ₀_sum hμ₁_nn hμ₁_sum hσ_nn hσ_sum
    hμ₀_f hμ₁_f hσ_f hσ_tree ξ_eff
  rw [alternating_cartan_block_expSum_eq_multiExpSum F hm ξ_eff u v ξ x
    w₀ w_mid w₁ S₀ S_mid S₁ X₀ X_mid X₁ g hg]
  rw [← cartan_block_expSum_eq_multiExpSum F hm ξ_eff w₀ w_mid w₁ S₀ S_mid S₁
    (fun ω₀ => dotProduct ξ (X₀ ω₀ *ᵥ u 0)) g
    (fun ω₁ => dotProduct (v (Fin.last k)) (X₁ ω₁ *ᵥ x))]
  exact hm₀ m hm hm_ge ε hε_pos hε_le w₀ w_mid w₁ S₀ S_mid S₁
    (fun ω₀ => dotProduct ξ (X₀ ω₀ *ᵥ u 0)) g
    (fun ω₁ => dotProduct (v (Fin.last k)) (X₁ ω₁ *ᵥ x))
    hμ₀_nn hμ₀_sum hμ₁_nn hμ₁_sum hσ_nn hσ_sum hμ₀_f hμ₁_f hσ_f hσ_tree ξ_eff

end Theorem3SubHalfBridge

/-! ## Section 4: Theorem 3(b) Alternating Tree-Pruning Bridge -/

section Theorem3bTreePruningBridge

/-- Explicit `|F|`-base exponential decay rate associated with branch-pruning probability `ρ`:
`ε_tree(F, ρ) = -Real.log (1 - ρ) / (2 * Real.log |F|)`. -/
noncomputable def treePruningExp (F : Type*) [Fintype F] (ρ : ℝ) : ℝ :=
  -Real.log (1 - ρ) / (2 * Real.log (Fintype.card F : ℝ))

lemma treePruningExp_pos (F : Type*) [Field F] [Fintype F] {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < treePruningExp F ρ := by
  unfold treePruningExp
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  have h1ρ_lt1 : 1 - ρ < 1 := by linarith
  have hlog_neg : Real.log (1 - ρ) < 0 := Real.log_neg h1ρ_pos h1ρ_lt1
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hlogq_pos : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq_gt1
  exact div_pos (neg_pos.mpr hlog_neg) (mul_pos (by norm_num) hlogq_pos)

/-- **Exact Conversion of `(1 - ρ) ^ (T / 2)` into `|F|`-Power Decay (`tree_pruning_to_q_power_decay`)**:
For any finite field `F`, `ρ ∈ (0, 1)`, and depth `T : ℕ`, with
`ε_tree = -Real.log (1 - ρ) / (2 * Real.log |F|) > 0`:
1. Exact floor identity: `(1 - ρ) ^ (T / 2) = |F| ^ (-2 * ε_tree * ((T / 2 : ℕ) : ℝ))`,
2. Exact even-depth identity: when `2 ∣ T`, `(1 - ρ) ^ (T / 2) = |F| ^ (-ε_tree * (T : ℝ))`,
3. Universal bound (all `T : ℕ`): `(1 - ρ) ^ (T / 2) ≤ (1 - ρ)⁻¹ * |F| ^ (-ε_tree * (T : ℝ))`,
4. Half-rate constant-1 bound (all `T ≥ 2`): `(1 - ρ) ^ (T / 2) ≤ |F| ^ (-(ε_tree / 2) * (T : ℝ))`. -/
theorem tree_pruning_to_q_power_decay
    (F : Type*) [Field F] [Fintype F] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (T : ℕ) :
    let ε_tree : ℝ := treePruningExp F ρ
    0 < ε_tree ∧
    (1 - ρ) ^ (T / 2) = (Fintype.card F : ℝ) ^ (-2 * ε_tree * ((T / 2 : ℕ) : ℝ)) ∧
    (2 ∣ T → (1 - ρ) ^ (T / 2) = (Fintype.card F : ℝ) ^ (-ε_tree * (T : ℝ))) ∧
    (1 - ρ) ^ (T / 2) ≤ (1 - ρ)⁻¹ * (Fintype.card F : ℝ) ^ (-ε_tree * (T : ℝ)) ∧
    (2 ≤ T → (1 - ρ) ^ (T / 2) ≤ (Fintype.card F : ℝ) ^ (-(ε_tree / 2) * (T : ℝ))) := by
  intro ε_tree
  have hε_pos : 0 < ε_tree := treePruningExp_pos F hρ0 hρ1
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq_gt1
  have hbase : 1 - ρ = (Fintype.card F : ℝ) ^ (-2 * ε_tree) := by
    rw [Real.rpow_def_of_pos hq_pos]
    have hexp : Real.log (Fintype.card F : ℝ) * (-2 * ε_tree) = Real.log (1 - ρ) := by
      dsimp only [ε_tree, treePruningExp]
      field_simp [hlogq_pos.ne']
    rw [hexp, Real.exp_log h1ρ_pos]
  have hexact : (1 - ρ) ^ (T / 2) = (Fintype.card F : ℝ) ^ (-2 * ε_tree * ((T / 2 : ℕ) : ℝ)) := by
    conv_lhs => rw [hbase]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
  refine ⟨hε_pos, hexact, ?_, ?_, ?_⟩
  · intro heven
    rw [hexact]
    congr 1
    have hmul_nat : 2 * (T / 2) = T := Nat.mul_div_cancel' heven
    have hmul_real : (2 : ℝ) * ((T / 2 : ℕ) : ℝ) = (T : ℝ) := by exact_mod_cast hmul_nat
    rw [← hmul_real]
    ring
  · have hmod : (T : ℝ) ≤ 2 * ((T / 2 : ℕ) : ℝ) + 1 := by
      have hnat : T ≤ 2 * (T / 2) + 1 := by omega
      exact_mod_cast hnat
    have hinv : (1 - ρ)⁻¹ = (Fintype.card F : ℝ) ^ (2 * ε_tree) := by
      rw [hbase, ← Real.rpow_neg hq_pos.le, neg_mul, neg_neg]
    rw [hexact, hinv, ← Real.rpow_add hq_pos]
    refine Real.rpow_le_rpow_of_exponent_le hq_gt1.le ?_
    nlinarith
  · intro hT2
    rw [hexact]
    refine Real.rpow_le_rpow_of_exponent_le hq_gt1.le ?_
    have hnat : T ≤ 4 * (T / 2) := by omega
    have hreal : (T : ℝ) ≤ 4 * ((T / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    nlinarith

/-- **Theorem 3(b) Alternating Tree-Pruning Bridge (`theorem3_nt_tree_alternating_pruning`)**:
Directly invokes `CharpSumProduct.tree_pruning_alternating_bound` for a self-affine word tree
hitting an admissible twisted valuation tree `(d₀, E₀, γ₀)` under the 2-step alternating
hit/forbid dichotomy:
1. `F root ≤ (1 - ρ) ^ (T / 2)`,
2. `F root ≤ (1 - ρ)⁻¹ * |F| ^ (-ε_tree * T)` universally for every `T : ℕ`,
3. `F root ≤ |F| ^ (-(ε_tree / 2) * T)` whenever `2 ≤ T`, and
4. at depth `T = ⌈δ₀ * m⌉` (when `2 ≤ T`), `F root ≤ |F| ^ (-((ε_tree / 2) * δ₀) * m)`, matching
   the exact twisted-tree mass hypothesis `ε_T = (ε_tree / 2) * δ₀` of
   `theorem3_cartan_to_multilinear_decay`! -/
theorem theorem3_nt_tree_alternating_pruning
    (F_field : Type*) [Field F_field] [Fintype F_field]
    {V α : Type*} [Fintype α]
    (T : ℕ) (root : V) (depth : V → ℕ) (child : V → α → V)
    (P : V → α → ℝ) (F : V → ℝ) (isHit : V → Bool) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hroot : depth root = 0)
    (hdepth : ∀ u w, depth (child u w) = depth u + 1)
    (hP0 : ∀ u w, 0 ≤ P u w)
    (hP1 : ∀ u, ∑ w : α, P u w = 1)
    (hF_leaf : ∀ u, depth u = T → F u ≤ 1)
    (hF_step : ∀ u, depth u < T → F u ≤ ∑ w : α, P u w * F (child u w))
    (hforbid : ∀ u, depth u < T → isHit u = false → ∃ w : α, ρ ≤ P u w ∧ F (child u w) = 0)
    (hhit : ∀ u, depth u < T → isHit u = true → ∀ w : α, isHit (child u w) = false) :
    let ε_tree : ℝ := treePruningExp F_field ρ
    0 < ε_tree ∧
    F root ≤ (1 - ρ) ^ (T / 2) ∧
    F root ≤ (1 - ρ)⁻¹ * (Fintype.card F_field : ℝ) ^ (-ε_tree * (T : ℝ)) ∧
    (2 ≤ T → F root ≤ (Fintype.card F_field : ℝ) ^ (-(ε_tree / 2) * (T : ℝ))) := by
  intro ε_tree
  have hbound : F root ≤ (1 - ρ) ^ (T / 2) :=
    CharpSumProduct.tree_pruning_alternating_bound T root depth child P F isHit ρ
      hρ0.le hρ1.le hroot hdepth hP0 hP1 hF_leaf hF_step hforbid hhit
  obtain ⟨hε_pos, _, _, huniv, htwo⟩ := tree_pruning_to_q_power_decay F_field hρ0 hρ1 T
  exact ⟨hε_pos, hbound, hbound.trans huniv, fun hT2 => hbound.trans (htwo hT2)⟩

/-- Corollary at tree depth `T = Nat.ceil (δ₀ * m)`: whenever `2 ≤ Nat.ceil (δ₀ * m)`,
the alternating pruning bound `(1 - ρ) ^ (T / 2)` directly implies the `|F|^(-ε_T * m)`
twisted-tree mass bound with `ε_T = (ε_tree / 2) * δ₀`. -/
theorem tree_pruning_depth_ceil_to_mass_bound
    (F : Type*) [Field F] [Fintype F] {ρ δ₀ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m : ℕ}
    (hT2 : 2 ≤ Nat.ceil (δ₀ * (m : ℝ))) :
    (1 - ρ) ^ (Nat.ceil (δ₀ * (m : ℝ)) / 2) ≤
      (Fintype.card F : ℝ) ^ (-((treePruningExp F ρ / 2) * δ₀) * (m : ℝ)) := by
  set T : ℕ := Nat.ceil (δ₀ * (m : ℝ))
  obtain ⟨hε_pos, _, _, _, htwo⟩ := tree_pruning_to_q_power_decay F hρ0 hρ1 T
  have hq_ge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F).le
  have hT_ge : δ₀ * (m : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  refine (htwo hT2).trans (Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_)
  have hhalf_pos : 0 < treePruningExp F ρ / 2 := half_pos hε_pos
  have hmul : (treePruningExp F ρ / 2) * (δ₀ * (m : ℝ)) ≤ (treePruningExp F ρ / 2) * (T : ℝ) :=
    mul_le_mul_of_nonneg_left hT_ge hhalf_pos.le
  linarith

end Theorem3bTreePruningBridge

/-! ## Section 5: Theorem 3(a) Unconditional Super-Half Bridge (Zero Tree Assumption) -/

section Theorem3aSuperHalfBridge

/-- **Theorem 3(a) Unconditional Super-Half Multilinear Decay (`theorem3a_superhalf_multilinear_decay`)**:
Over ANY finite field `F` of ANY prime characteristic `p`, for ANY Frostman exponent
`κ' ∈ (1 / 2, 1)` and **ZERO tree-avoidance assumption**:
wiring `CharpSumProduct.cor1_7a_quotientTree_mass_bound_half` directly into
`CharpSumProduct.theorem1_8_subhalf_multilinear_expSum_decay` establishes unconditional
polynomial decay `‖multiExpSum (residueChar F m hm) ξ.val μ₀ σ μ₁‖ ≤ |F|^(-δ_ml * m)` with
explicit `δ_ml = κ' / 2 ^ (k + 2)`. -/
theorem theorem3a_superhalf_multilinear_decay :
    ∃ (c₁ c₂ c₃ c₀ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₀ ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
        [CharP F p] [Algebra (ZMod p) F]
        (κ' : ℝ),
        (1 / 2 : ℝ) < κ' → κ' < 1 →
        let f : ℕ := Module.finrank (ZMod p) F
        let η : ℝ := κ' / 3
        let δ₀ : ℝ := cartanTreeDepthFrac f κ'
        let ε_T : ℝ := (1 / 2) * (κ' - 1 / 2) * δ₀
        let ε_flat : ℝ :=
          min (c₁ * κ' * κ' * η ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3))
            (min (c₂ * κ' ^ 3 * η / (f : ℝ)) (c₃ * ε_T))
        let ε₀ : ℝ :=
          min (min (c₀ * min (κ' * η / (p : ℝ) ^ 3) (min (κ' ^ 2 * δ₀) ε_T)) (κ' / 6))
            ((1 / 4) * (κ' - 1 / 2) * δ₀)
        let k : ℕ := Nat.ceil ((1 - κ' / 3) / ε_flat)
        let δ_ml : ℝ := κ' / (2 : ℝ) ^ (k + 2)
        ∃ m₀ : ℕ, ∀ (m : ℕ) (hm : 0 < m), m₀ ≤ m → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
          ∀ (μ₀ μ₁ : TruncPoly F m → ℝ) (σ : Fin k → (TruncPoly F m)ˣ → ℝ),
            (∀ x, 0 ≤ μ₀ x) → (∑ x, μ₀ x ≤ 1) →
            (∀ y, 0 ≤ μ₁ y) → (∑ y, μ₁ y ≤ 1) →
            (∀ j b, 0 ≤ σ j b) → (∀ j, ∑ b, σ j b ≤ 1) →
            (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : TruncPoly F r,
                pushProj hr μ₀ y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : TruncPoly F r,
                pushProj hr μ₁ y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (j : Fin k) (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : (TruncPoly F r)ˣ,
                pushProjUnit hr (σ j) y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            ∀ ξ : (TruncPoly F m)ˣ,
              ‖multiExpSum (residueChar F m hm) ξ.val μ₀ σ μ₁‖ ≤
                (Fintype.card F : ℝ) ^ (-δ_ml * (m : ℝ)) ∧
              ‖biMultiExpSum (residueChar F m hm) ξ.val μ₀ σ μ₁ Fin.elim0‖ ≤
                (Fintype.card F : ℝ) ^ (-δ_ml * (m : ℝ)) := by
  obtain ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, hthm18⟩ :=
    CharpSumProduct.theorem1_8_subhalf_multilinear_expSum_decay
  refine ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, ?_⟩
  intro p hp F _ _ _ _ _ κ' hκ'_half hκ'_lt1 f η δ₀ ε_T ε_flat ε₀ k δ_ml
  have hκ'_pos : 0 < κ' := by linarith
  have hgap_pos : 0 < κ' - 1 / 2 := by linarith
  have hdag := acyclic_param_dag_pos p F hκ'_pos hκ'_lt1 hgap_pos
  have hδ₀_pos : 0 < δ₀ := hdag.1
  have hδ₀_le : δ₀ ≤ 1 / 400 := hdag.2.1
  have hεT_pos : 0 < ε_T := by dsimp only [ε_T]; positivity
  obtain ⟨m₁, hm₁⟩ := hthm18 p F κ' ε_T hκ'_pos hκ'_lt1 hεT_pos
  let m₀ : ℕ := max (max m₁ 4) (Nat.ceil (4 / ((κ' - 1 / 2) * δ₀)) + 1)
  refine ⟨m₀, fun m hm hm_ge ε hε_pos hε_le μ₀ μ₁ σ hμ₀_nn hμ₀_sum hμ₁_nn hμ₁_sum
    hσ_nn hσ_sum hμ₀_frost hμ₁_frost hσ_frost ξ => ?_⟩
  have hm_m1 : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm_ge
  have hm_4 : 4 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm_ge
  have hm_gap : 4 / ((κ' - 1 / 2) * δ₀) ≤ (m : ℝ) := by
    have h1 : Nat.ceil (4 / ((κ' - 1 / 2) * δ₀)) ≤ m :=
      le_trans (by omega) (le_trans (le_max_right _ _) hm_ge)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hq_ge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F).le
  refine hm₁ m hm hm_m1 ε hε_pos (hε_le.trans (min_le_left _ _)) μ₀ μ₁ σ
    hμ₀_nn hμ₀_sum hμ₁_nn hμ₁_sum hσ_nn hσ_sum hμ₀_frost hμ₁_frost hσ_frost ?_ ξ
  intro j d E γ hadm B hQ
  set L₀ : ℕ := Nat.ceil (δ₀ * (m : ℝ))
  have hL₀_pos : 1 ≤ L₀ := Nat.ceil_pos.mpr (by positivity)
  have hL₀_le : L₀ ≤ m := by
    have hlt : (L₀ : ℝ) < δ₀ * (m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hδm : δ₀ * (m : ℝ) ≤ (1 / 400) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hδ₀_le hm_pos.le
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_4
    have hlt_m : (L₀ : ℝ) < (m : ℝ) := by linarith
    exact Nat.le_of_lt (Nat.cast_lt.mp hlt_m)
  have hcor := CharpSumProduct.cor1_7a_quotientTree_mass_bound_half p (σ j) (hσ_nn j) hL₀_le
    κ' ε (hσ_frost j L₀ hL₀_le hL₀_pos) hadm γ B hQ
  refine hcor.trans (Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_)
  have hL₀_ge : δ₀ * (m : ℝ) ≤ (L₀ : ℝ) := Nat.le_ceil _
  have h1_le : (1 : ℝ) ≤ (1 / 4) * (κ' - 1 / 2) * δ₀ * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm_gap (by positivity : (0 : ℝ) ≤ (κ' - 1 / 2) * δ₀)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  have hε_bound : ε ≤ (1 / 4) * (κ' - 1 / 2) * δ₀ := hε_le.trans (min_le_right _ _)
  dsimp only [ε_T]
  nlinarith

/-- **Theorem 3(a) Unconditional Super-Half Cartan-Block Decay (Zero Tree Assumption)**:
Combines `alternating_cartan_block_expSum_eq_multiExpSum` with
`theorem3a_superhalf_multilinear_decay` to give 100% unconditional exponential-sum decay for
alternating Cartan matrix products whenever `κ' ∈ (1 / 2, 1)`, with ZERO tree-avoidance
hypothesis. -/
theorem theorem3a_superhalf_cartan_decay :
    ∃ (c₁ c₂ c₃ c₀ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₀ ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
        [CharP F p] [Algebra (ZMod p) F]
        (κ' : ℝ),
        (1 / 2 : ℝ) < κ' → κ' < 1 →
        let f : ℕ := Module.finrank (ZMod p) F
        let η : ℝ := κ' / 3
        let δ₀ : ℝ := cartanTreeDepthFrac f κ'
        let ε_T : ℝ := (1 / 2) * (κ' - 1 / 2) * δ₀
        let ε_flat : ℝ :=
          min (c₁ * κ' * κ' * η ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3))
            (min (c₂ * κ' ^ 3 * η / (f : ℝ)) (c₃ * ε_T))
        let ε₀ : ℝ :=
          min (min (c₀ * min (κ' * η / (p : ℝ) ^ 3) (min (κ' ^ 2 * δ₀) ε_T)) (κ' / 6))
            ((1 / 4) * (κ' - 1 / 2) * δ₀)
        let k : ℕ := Nat.ceil ((1 - κ' / 3) / ε_flat)
        let δ_ml : ℝ := κ' / (2 : ℝ) ^ (k + 2)
        ∃ m₀ : ℕ, ∀ (m d : ℕ) (hm : 0 < m), m₀ ≤ m → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
          ∀ (u v : Fin (k + 1) → Fin d → TruncPoly F m)
            (ξ x : Fin d → TruncPoly F m)
            {Ω₀ Ω₁ : Type*} {Ω_mid : Fin k → Type*}
            (w₀ : Ω₀ → ℝ) (w_mid : ∀ i : Fin k, Ω_mid i → ℝ) (w₁ : Ω₁ → ℝ)
            (S₀ : Finset Ω₀) (S_mid : ∀ i : Fin k, Finset (Ω_mid i)) (S₁ : Finset Ω₁)
            (X₀ : Ω₀ → Matrix (Fin d) (Fin d) (TruncPoly F m))
            (X_mid : ∀ i : Fin k, Ω_mid i → Matrix (Fin d) (Fin d) (TruncPoly F m))
            (X₁ : Ω₁ → Matrix (Fin d) (Fin d) (TruncPoly F m))
            (g : ∀ i : Fin k, Ω_mid i → (TruncPoly F m)ˣ),
            (∀ (i : Fin k) (ω : Ω_mid i), ω ∈ S_mid i →
              dotProduct (v i.castSucc) (X_mid i ω *ᵥ u i.succ) = (g i ω).val) →
            let μ₀ := restrictedPushforward w₀ S₀ (fun ω₀ => dotProduct ξ (X₀ ω₀ *ᵥ u 0))
            let σ := fun i => restrictedPushforward (w_mid i) (S_mid i) (g i)
            let μ₁ := restrictedPushforward w₁ S₁
              (fun ω₁ => dotProduct (v (Fin.last k)) (X₁ ω₁ *ᵥ x))
            (∀ a, 0 ≤ μ₀ a) → (∑ a, μ₀ a ≤ 1) →
            (∀ y, 0 ≤ μ₁ y) → (∑ y, μ₁ y ≤ 1) →
            (∀ j b, 0 ≤ σ j b) → (∀ j, ∑ b, σ j b ≤ 1) →
            (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : TruncPoly F r,
                pushProj hr μ₀ y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : TruncPoly F r,
                pushProj hr μ₁ y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (j : Fin k) (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : (TruncPoly F r)ˣ,
                pushProjUnit hr (σ j) y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            ∀ ξ_eff : (TruncPoly F m)ˣ,
              ‖∑ ω₀ ∈ S₀, ∑ ω₁ ∈ S₁, ∑ ω_mid ∈ Fintype.piFinset S_mid,
                  ((w₀ ω₀ : ℂ) * (w₁ ω₁ : ℂ) * ∏ i : Fin k, (w_mid i (ω_mid i) : ℂ)) *
                    residueChar F m hm
                      (ξ_eff.val * dotProduct ξ
                        (alternatingCartanProd
                          (assembleEvenBlocks (X₀ ω₀) (fun i => X_mid i (ω_mid i)) (X₁ ω₁))
                          u v *ᵥ x))‖ ≤
                (Fintype.card F : ℝ) ^ (-δ_ml * (m : ℝ)) := by
  obtain ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, hthm3a⟩ := theorem3a_superhalf_multilinear_decay
  refine ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, ?_⟩
  intro p hp F _ _ _ _ _ κ' hκ'_half hκ'_lt1 f η δ₀ ε_T ε_flat ε₀ k δ_ml
  obtain ⟨m₀, hm₀⟩ := hthm3a p F κ' hκ'_half hκ'_lt1
  refine ⟨m₀, ?_⟩
  intro m d hm hm_ge ε hε_pos hε_le u v ξ x Ω₀ Ω₁ Ω_mid w₀ w_mid w₁ S₀ S_mid S₁
    X₀ X_mid X₁ g hg μ₀ σ μ₁ hμ₀_nn hμ₀_sum hμ₁_nn hμ₁_sum hσ_nn hσ_sum
    hμ₀_f hμ₁_f hσ_f ξ_eff
  rw [alternating_cartan_block_expSum_eq_multiExpSum F hm ξ_eff u v ξ x
    w₀ w_mid w₁ S₀ S_mid S₁ X₀ X_mid X₁ g hg]
  exact (hm₀ m hm hm_ge ε hε_pos hε_le μ₀ μ₁ σ hμ₀_nn hμ₀_sum hμ₁_nn hμ₁_sum
    hσ_nn hσ_sum hμ₀_f hμ₁_f hσ_f ξ_eff).1

end Theorem3aSuperHalfBridge

/-! ## Section 6: Theorem 3(b) Prime-Field Regularly Branching Sub-Half Bridge -/

section Theorem3bRegularBranchingBridge

/-- Over a prime field (`Module.finrank (ZMod p) F = 1`), any `isQuotientTwistedTree d E γ L B`
with `isAdmissibleTreeParam d E` automatically has `2 ≤ d` and `isQuotientTwistedTree d ⊤ 1 L B`. -/
private lemma prime_field_quotientTree_to_top_one
    (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] (hf1 : Module.finrank (ZMod p) F = 1) {m L : ℕ}
    {d : ℕ} {E : Subfield F} {γ : Fˣ} (hadm : isAdmissibleTreeParam d E)
    {B : Finset (TruncPoly F m)ˣ} (hQ : isQuotientTwistedTree d E γ L B) :
    2 ≤ d ∧ isQuotientTwistedTree d ⊤ 1 L B := by
  have hE_top : E = ⊤ := by
    have hmul := CharpSumProduct.finrank_subfield_mul_finrank_eq p E
    rw [hf1] at hmul
    have hEF : Module.finrank E F = 1 := Nat.eq_one_of_mul_eq_one_left hmul
    by_contra hne
    have h2 : 2 ≤ 1 * Module.finrank E F :=
      (CharpSumProduct.isAdmissibleTreeParam_iff_finrank_rel 1 E).mp (Or.inr ⟨rfl, hne⟩) |>.2
    omega
  have hd2 : 2 ≤ d := by
    rcases hadm with hd | ⟨_, hne⟩
    · exact hd
    · exact absurd hE_top hne
  refine ⟨hd2, fun x hx y hy v hv hzero hne => ?_⟩
  have hstep := hQ x hx y hy v hv hzero hne
  exact ⟨hstep.1, Subfield.mem_top _⟩

/-- Hereditary property of `isQuotientTwistedTree` under passing to a subset `B' ⊆ B`. -/
private lemma isQuotientTwistedTree_subset
    {F : Type*} [Field F] [DecidableEq F] {m L d : ℕ} {E : Subfield F} {γ : Fˣ}
    {B₁ B₂ : Finset (TruncPoly F m)ˣ} (hsub : B₁ ⊆ B₂)
    (hQ : isQuotientTwistedTree d E γ L B₂) :
    isQuotientTwistedTree d E γ L B₁ := by
  intro x hx y hy v hv hzero hne
  have hQsub : CharpSumProduct.unitQuotientFinset B₁ ⊆ CharpSumProduct.unitQuotientFinset B₂ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨hsub ha, hsub hb⟩, rfl⟩
  exact hQ x (hQsub hx) y (hQsub hy) v hv hzero hne

/-- **Theorem 3(b) Prime-Field Regularly Branching Sub-Half Multilinear Decay (Zero Tree Assumption)**:
Over a prime residue field `F` (`Module.finrank (ZMod p) F = 1`), for arbitrary `κ' ∈ (0, 1)`
and any regular branching exponent `0 ≤ β < 2 * κ'`, wiring
`CharpSumProduct.cor1_7b_regularBranching_quotientTree_mass_bound` directly into
`CharpSumProduct.theorem1_8_subhalf_multilinear_expSum_decay` establishes tree-assumption-free
polynomial multilinear decay under the level-wise regular-branching hypothesis. -/
theorem theorem3b_regular_branching_multilinear_decay :
    ∃ (c₁ c₂ c₃ c₀ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₀ ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
        [CharP F p] [Algebra (ZMod p) F],
        Module.finrank (ZMod p) F = 1 →
        ∀ (κ' β : ℝ),
          0 < κ' → κ' < 1 → 0 ≤ β → β < 2 * κ' →
          let f : ℕ := Module.finrank (ZMod p) F
          let η : ℝ := κ' / 3
          let δ₀ : ℝ := cartanTreeDepthFrac f κ'
          let ε_T : ℝ := (1 / 2) * (κ' - β / 2) * δ₀
          let ε_flat : ℝ :=
            min (c₁ * κ' * κ' * η ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3))
              (min (c₂ * κ' ^ 3 * η / (f : ℝ)) (c₃ * ε_T))
          let ε₀ : ℝ :=
            min (min (c₀ * min (κ' * η / (p : ℝ) ^ 3) (min (κ' ^ 2 * δ₀) ε_T)) (κ' / 6))
              ((1 / 4) * (κ' - β / 2) * δ₀)
          let k : ℕ := Nat.ceil ((1 - κ' / 3) / ε_flat)
          let δ_ml : ℝ := κ' / (2 : ℝ) ^ (k + 2)
          ∃ m₀ : ℕ, ∀ (m : ℕ) (hm : 0 < m), m₀ ≤ m → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
            ∀ (μ₀ μ₁ : TruncPoly F m → ℝ) (σ : Fin k → (TruncPoly F m)ˣ → ℝ)
              (supp : Fin k → Finset (TruncPoly F m)ˣ),
              (∀ x, 0 ≤ μ₀ x) → (∑ x, μ₀ x ≤ 1) →
              (∀ y, 0 ≤ μ₁ y) → (∑ y, μ₁ y ≤ 1) →
              (∀ j b, 0 ≤ σ j b) → (∀ j, ∑ b, σ j b ≤ 1) →
              (∀ j b, b ∉ supp j → σ j b = 0) →
              (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
                ∀ y : TruncPoly F r,
                  pushProj hr μ₀ y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
              (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
                ∀ y : TruncPoly F r,
                  pushProj hr μ₁ y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
              (∀ (j : Fin k) (r : ℕ) (hr : r ≤ m), 1 ≤ r →
                ∀ y : (TruncPoly F r)ˣ,
                  pushProjUnit hr (σ j) y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
              (∀ (j : Fin k) (r : ℕ), r < Nat.ceil (δ₀ * (m : ℝ)) →
                ∀ (hr1 : r + 1 ≤ m) (y : TruncPoly F r),
                  ((((supp j).image (fun b => CharpSumProduct.truncMap hr1 b.val)).filter
                    (fun z => CharpSumProduct.truncMap (Nat.le_succ r) z = y)).card : ℝ) ≤
                      (p : ℝ) ^ β) →
              ∀ ξ : (TruncPoly F m)ˣ,
                ‖multiExpSum (residueChar F m hm) ξ.val μ₀ σ μ₁‖ ≤
                  (Fintype.card F : ℝ) ^ (-δ_ml * (m : ℝ)) := by
  obtain ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, hthm18⟩ :=
    CharpSumProduct.theorem1_8_subhalf_multilinear_expSum_decay
  refine ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, ?_⟩
  intro p hp F _ _ _ _ _ hf1 κ' β hκ'_pos hκ'_lt1 hβ0 hβ_lt f η δ₀ ε_T ε_flat ε₀ k δ_ml
  have hgap_pos : 0 < κ' - β / 2 := by linarith
  have hdag := acyclic_param_dag_pos p F hκ'_pos hκ'_lt1 hgap_pos
  have hδ₀_pos : 0 < δ₀ := hdag.1
  have hδ₀_le : δ₀ ≤ 1 / 400 := hdag.2.1
  have hεT_pos : 0 < ε_T := by dsimp only [ε_T]; positivity
  obtain ⟨m₁, hm₁⟩ := hthm18 p F κ' ε_T hκ'_pos hκ'_lt1 hεT_pos
  have hcardF : Fintype.card F = p := by
    have hpow := CharpSumProduct.card_field_eq_pow_finrank p (F := F)
    rw [hf1, pow_one] at hpow
    exact hpow
  let m₀ : ℕ := max (max m₁ 4) (Nat.ceil ((4 * β + 4) / ((κ' - β / 2) * δ₀)) + 1)
  refine ⟨m₀, fun m hm hm_ge ε hε_pos hε_le μ₀ μ₁ σ supp hμ₀_nn hμ₀_sum hμ₁_nn hμ₁_sum
    hσ_nn hσ_sum hσ_supp hμ₀_frost hμ₁_frost hσ_frost hbranch ξ => ?_⟩
  have hm_m1 : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm_ge
  have hm_4 : 4 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm_ge
  have hm_gap : (4 * β + 4) / ((κ' - β / 2) * δ₀) ≤ (m : ℝ) := by
    have h1 : Nat.ceil ((4 * β + 4) / ((κ' - β / 2) * δ₀)) ≤ m :=
      le_trans (by omega) (le_trans (le_max_right _ _) hm_ge)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine (hm₁ m hm hm_m1 ε hε_pos (hε_le.trans (min_le_left _ _)) μ₀ μ₁ σ
    hμ₀_nn hμ₀_sum hμ₁_nn hμ₁_sum hσ_nn hσ_sum hμ₀_frost hμ₁_frost hσ_frost ?_ ξ).1
  intro j d E γ hadm B hQ
  set L₀ : ℕ := Nat.ceil (δ₀ * (m : ℝ))
  have hL₀_pos : 1 ≤ L₀ := Nat.ceil_pos.mpr (by positivity)
  have hL₀_le : L₀ ≤ m := by
    have hlt : (L₀ : ℝ) < δ₀ * (m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hδm : δ₀ * (m : ℝ) ≤ (1 / 400) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hδ₀_le hm_pos.le
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_4
    have hlt_m : (L₀ : ℝ) < (m : ℝ) := by linarith
    exact Nat.le_of_lt (Nat.cast_lt.mp hlt_m)
  have hsum_inter : ∑ b ∈ B, σ j b = ∑ b ∈ B ∩ supp j, σ j b := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun b hb hnot => ?_
    have hb_not_supp : b ∉ supp j := fun hs => hnot (Finset.mem_inter.mpr ⟨hb, hs⟩)
    exact hσ_supp j b hb_not_supp
  rw [hsum_inter]
  obtain ⟨hd2, hQ1⟩ := prime_field_quotientTree_to_top_one p hf1 hadm hQ
  have hQ_sub : isQuotientTwistedTree d ⊤ 1 L₀ (B ∩ supp j) :=
    isQuotientTwistedTree_subset Finset.inter_subset_left hQ1
  have hσ_L : ∀ y : (TruncPoly F L₀)ˣ,
      pushProjUnit hL₀_le (σ j) y ≤ (p : ℝ) ^ (-κ' * (L₀ : ℝ) + ε * (m : ℝ)) := by
    intro y
    simpa [hcardF] using hσ_frost j L₀ hL₀_le hL₀_pos y
  have hcor := (CharpSumProduct.cor1_7b_regularBranching_quotientTree_mass_bound p hf1
    (σ j) (hσ_nn j) hL₀_le κ' ε β hβ0 hσ_L (supp j)
    (fun r hr y => hbranch j r hr (by omega) y) hd2 (B ∩ supp j) Finset.inter_subset_right hQ_sub).2
  rw [hcardF]
  refine hcor.trans (Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_)
  have hL₀_ge : δ₀ * (m : ℝ) ≤ (L₀ : ℝ) := Nat.le_ceil _
  have hβ_le : β ≤ (1 / 4) * (κ' - β / 2) * δ₀ * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm_gap (by positivity : (0 : ℝ) ≤ (κ' - β / 2) * δ₀)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  have hε_bound : ε ≤ (1 / 4) * (κ' - β / 2) * δ₀ := hε_le.trans (min_le_right _ _)
  dsimp only [ε_T]
  nlinarith

/-- **Theorem 3(b) Prime-Field Regularly Branching Cartan-Block Decay (Zero Tree Assumption)**:
End-to-end alternating Cartan matrix-product exponential-sum decay over any prime residue field
`F` (`[F : 𝔽_p] = 1`) for arbitrary `κ' ∈ (0, 1)` and regular branching `β < 2 * κ'`, with ZERO
tree-avoidance hypothesis. -/
theorem theorem3b_regular_branching_cartan_decay :
    ∃ (c₁ c₂ c₃ c₀ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₀ ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
        [CharP F p] [Algebra (ZMod p) F],
        Module.finrank (ZMod p) F = 1 →
        ∀ (κ' β : ℝ),
          0 < κ' → κ' < 1 → 0 ≤ β → β < 2 * κ' →
          let f : ℕ := Module.finrank (ZMod p) F
          let η : ℝ := κ' / 3
          let δ₀ : ℝ := cartanTreeDepthFrac f κ'
          let ε_T : ℝ := (1 / 2) * (κ' - β / 2) * δ₀
          let ε_flat : ℝ :=
            min (c₁ * κ' * κ' * η ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3))
              (min (c₂ * κ' ^ 3 * η / (f : ℝ)) (c₃ * ε_T))
          let ε₀ : ℝ :=
            min (min (c₀ * min (κ' * η / (p : ℝ) ^ 3) (min (κ' ^ 2 * δ₀) ε_T)) (κ' / 6))
              ((1 / 4) * (κ' - β / 2) * δ₀)
          let k : ℕ := Nat.ceil ((1 - κ' / 3) / ε_flat)
          let δ_ml : ℝ := κ' / (2 : ℝ) ^ (k + 2)
          ∃ m₀ : ℕ, ∀ (m d : ℕ) (hm : 0 < m), m₀ ≤ m → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
            ∀ (u v : Fin (k + 1) → Fin d → TruncPoly F m)
              (ξ x : Fin d → TruncPoly F m)
              {Ω₀ Ω₁ : Type*} {Ω_mid : Fin k → Type*}
              (w₀ : Ω₀ → ℝ) (w_mid : ∀ i : Fin k, Ω_mid i → ℝ) (w₁ : Ω₁ → ℝ)
              (S₀ : Finset Ω₀) (S_mid : ∀ i : Fin k, Finset (Ω_mid i)) (S₁ : Finset Ω₁)
              (X₀ : Ω₀ → Matrix (Fin d) (Fin d) (TruncPoly F m))
              (X_mid : ∀ i : Fin k, Ω_mid i → Matrix (Fin d) (Fin d) (TruncPoly F m))
              (X₁ : Ω₁ → Matrix (Fin d) (Fin d) (TruncPoly F m))
              (g : ∀ i : Fin k, Ω_mid i → (TruncPoly F m)ˣ)
              (supp : Fin k → Finset (TruncPoly F m)ˣ),
              (∀ (i : Fin k) (ω : Ω_mid i), ω ∈ S_mid i →
                dotProduct (v i.castSucc) (X_mid i ω *ᵥ u i.succ) = (g i ω).val) →
              let μ₀ := restrictedPushforward w₀ S₀ (fun ω₀ => dotProduct ξ (X₀ ω₀ *ᵥ u 0))
              let σ := fun i => restrictedPushforward (w_mid i) (S_mid i) (g i)
              let μ₁ := restrictedPushforward w₁ S₁
                (fun ω₁ => dotProduct (v (Fin.last k)) (X₁ ω₁ *ᵥ x))
              (∀ a, 0 ≤ μ₀ a) → (∑ a, μ₀ a ≤ 1) →
              (∀ y, 0 ≤ μ₁ y) → (∑ y, μ₁ y ≤ 1) →
              (∀ j b, 0 ≤ σ j b) → (∀ j, ∑ b, σ j b ≤ 1) →
              (∀ j b, b ∉ supp j → σ j b = 0) →
              (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
                ∀ y : TruncPoly F r,
                  pushProj hr μ₀ y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
              (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
                ∀ y : TruncPoly F r,
                  pushProj hr μ₁ y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
              (∀ (j : Fin k) (r : ℕ) (hr : r ≤ m), 1 ≤ r →
                ∀ y : (TruncPoly F r)ˣ,
                  pushProjUnit hr (σ j) y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
              (∀ (j : Fin k) (r : ℕ), r < Nat.ceil (δ₀ * (m : ℝ)) →
                ∀ (hr1 : r + 1 ≤ m) (y : TruncPoly F r),
                  ((((supp j).image (fun b => CharpSumProduct.truncMap hr1 b.val)).filter
                    (fun z => CharpSumProduct.truncMap (Nat.le_succ r) z = y)).card : ℝ) ≤
                      (p : ℝ) ^ β) →
              ∀ ξ_eff : (TruncPoly F m)ˣ,
                ‖∑ ω₀ ∈ S₀, ∑ ω₁ ∈ S₁, ∑ ω_mid ∈ Fintype.piFinset S_mid,
                    ((w₀ ω₀ : ℂ) * (w₁ ω₁ : ℂ) * ∏ i : Fin k, (w_mid i (ω_mid i) : ℂ)) *
                      residueChar F m hm
                        (ξ_eff.val * dotProduct ξ
                          (alternatingCartanProd
                            (assembleEvenBlocks (X₀ ω₀) (fun i => X_mid i (ω_mid i)) (X₁ ω₁))
                            u v *ᵥ x))‖ ≤
                  (Fintype.card F : ℝ) ^ (-δ_ml * (m : ℝ)) := by
  obtain ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, hthm3b⟩ := theorem3b_regular_branching_multilinear_decay
  refine ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, ?_⟩
  intro p hp F _ _ _ _ _ hf1 κ' β hκ'_pos hκ'_lt1 hβ0 hβ_lt f η δ₀ ε_T ε_flat ε₀ k δ_ml
  obtain ⟨m₀, hm₀⟩ := hthm3b p F hf1 κ' β hκ'_pos hκ'_lt1 hβ0 hβ_lt
  refine ⟨m₀, ?_⟩
  intro m d hm hm_ge ε hε_pos hε_le u v ξ x Ω₀ Ω₁ Ω_mid w₀ w_mid w₁ S₀ S_mid S₁
    X₀ X_mid X₁ g supp hg μ₀ σ μ₁ hμ₀_nn hμ₀_sum hμ₁_nn hμ₁_sum hσ_nn hσ_sum hσ_supp
    hμ₀_f hμ₁_f hσ_f hbranch ξ_eff
  rw [alternating_cartan_block_expSum_eq_multiExpSum F hm ξ_eff u v ξ x
    w₀ w_mid w₁ S₀ S_mid S₁ X₀ X_mid X₁ g hg]
  exact hm₀ m hm hm_ge ε hε_pos hε_le μ₀ μ₁ σ supp hμ₀_nn hμ₀_sum hμ₁_nn hμ₁_sum
    hσ_nn hσ_sum hσ_supp hμ₀_f hμ₁_f hσ_f hbranch ξ_eff

end Theorem3bRegularBranchingBridge

/-! ## Section 7: Remark 4.2 Resolution — Cauchy–Schwarz Quotient-Tree Reduction &
Forward-Backward Coupled Chernoff Escape -/

section Remark42CauchySchwarzCoupledEscape

/-- **Weighted Product-Space Cauchy–Schwarz Inequality**:
For any finite product space `S₁ × S₂` with nonnegative weights `p₁, p₂` satisfying
`∑ τ ∈ S₂, p₂ τ ≤ 1` and any nonnegative kernel `f : Ω₁ → Ω₂ → ℝ`,
`(∑ ω, ∑ τ, p₁ ω * p₂ τ * f ω τ)^2 ≤ ∑ ω, ∑ ω', p₁ ω * p₁ ω' * ∑ τ, p₂ τ * f ω τ * f ω' τ`. -/
theorem cauchy_schwarz_product_sq_le
    {Ω₁ Ω₂ : Type*} (S₁ : Finset Ω₁) (S₂ : Finset Ω₂)
    (p₁ : Ω₁ → ℝ) (p₂ : Ω₂ → ℝ) (f : Ω₁ → Ω₂ → ℝ)
    (hp₂_nn : ∀ τ ∈ S₂, 0 ≤ p₂ τ) (hp₂_sum : ∑ τ ∈ S₂, p₂ τ ≤ 1) :
    (∑ ω ∈ S₁, ∑ τ ∈ S₂, p₁ ω * p₂ τ * f ω τ) ^ 2 ≤
      ∑ ω ∈ S₁, ∑ ω' ∈ S₁, p₁ ω * p₁ ω' * ∑ τ ∈ S₂, p₂ τ * f ω τ * f ω' τ := by
  have hswap :
      ∑ ω ∈ S₁, ∑ τ ∈ S₂, p₁ ω * p₂ τ * f ω τ =
        ∑ τ ∈ S₂, Real.sqrt (p₂ τ) * (Real.sqrt (p₂ τ) * ∑ ω ∈ S₁, p₁ ω * f ω τ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hp₂_nn τ hτ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hswap]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S₂
    (fun τ => Real.sqrt (p₂ τ))
    (fun τ => Real.sqrt (p₂ τ) * ∑ ω ∈ S₁, p₁ ω * f ω τ)
  have hleft_sum : ∑ τ ∈ S₂, (Real.sqrt (p₂ τ)) ^ 2 ≤ 1 := by
    calc ∑ τ ∈ S₂, (Real.sqrt (p₂ τ)) ^ 2
        = ∑ τ ∈ S₂, p₂ τ := Finset.sum_congr rfl fun τ hτ => Real.sq_sqrt (hp₂_nn τ hτ)
      _ ≤ 1 := hp₂_sum
  have hright_nn :
      0 ≤ ∑ τ ∈ S₂, (Real.sqrt (p₂ τ) * ∑ ω ∈ S₁, p₁ ω * f ω τ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hstep :
      (∑ τ ∈ S₂, Real.sqrt (p₂ τ) * (Real.sqrt (p₂ τ) * ∑ ω ∈ S₁, p₁ ω * f ω τ)) ^ 2 ≤
        ∑ τ ∈ S₂, (Real.sqrt (p₂ τ) * ∑ ω ∈ S₁, p₁ ω * f ω τ) ^ 2 := by
    calc _ ≤ (∑ τ ∈ S₂, (Real.sqrt (p₂ τ)) ^ 2) *
              (∑ τ ∈ S₂, (Real.sqrt (p₂ τ) * ∑ ω ∈ S₁, p₁ ω * f ω τ) ^ 2) := hcs
      _ ≤ 1 * (∑ τ ∈ S₂, (Real.sqrt (p₂ τ) * ∑ ω ∈ S₁, p₁ ω * f ω τ) ^ 2) :=
          mul_le_mul_of_nonneg_right hleft_sum hright_nn
      _ = _ := one_mul _
  refine hstep.trans (le_of_eq ?_)
  have hexp :
      ∑ τ ∈ S₂, (Real.sqrt (p₂ τ) * ∑ ω ∈ S₁, p₁ ω * f ω τ) ^ 2 =
        ∑ τ ∈ S₂, ∑ ω ∈ S₁, ∑ ω' ∈ S₁, p₁ ω * p₁ ω' * (p₂ τ * f ω τ * f ω' τ) := by
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [mul_pow, Real.sq_sqrt (hp₂_nn τ hτ), sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => by ring
  rw [hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [Finset.mul_sum]

/-- **Cauchy–Schwarz Quotient-Tree Reduction (`cauchy_schwarz_quotient_tree_reduction`)**:
Splitting a random Cartan block into independent left and right halves `(ω, τ) ∈ S₁ × S₂`,
the squared mass of any unit quotient twisted valuation tree `B` is bounded by the averaged
probability that the ratio `b ω τ * (b ω' τ)⁻¹` lands in the additive quotient tree
`unitQuotientFinset B`, eliminating suffix-scalar drift before applying tree pruning. -/
theorem cauchy_schwarz_quotient_tree_reduction
    {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    {Ω₁ Ω₂ : Type*} (S₁ : Finset Ω₁) (S₂ : Finset Ω₂)
    (p₁ : Ω₁ → ℝ) (p₂ : Ω₂ → ℝ)
    (good : Ω₁ → Ω₂ → Prop) [∀ ω τ, Decidable (good ω τ)]
    (b : Ω₁ → Ω₂ → (TruncPoly F m)ˣ)
    (B : Finset (TruncPoly F m)ˣ)
    (hp₁_nn : ∀ ω ∈ S₁, 0 ≤ p₁ ω)
    (hp₂_nn : ∀ τ ∈ S₂, 0 ≤ p₂ τ) (hp₂_sum : ∑ τ ∈ S₂, p₂ τ ≤ 1) :
    (∑ ω ∈ S₁, ∑ τ ∈ S₂,
      if good ω τ ∧ b ω τ ∈ B then p₁ ω * p₂ τ else 0) ^ 2 ≤
      ∑ ω ∈ S₁, ∑ ω' ∈ S₁, p₁ ω * p₁ ω' *
        ∑ τ ∈ S₂,
          if good ω τ ∧ good ω' τ ∧
            (b ω τ * (b ω' τ)⁻¹).val ∈ CharpSumProduct.unitQuotientFinset B
          then p₂ τ else 0 := by
  let ind : Ω₁ → Ω₂ → ℝ := fun ω τ => if good ω τ ∧ b ω τ ∈ B then 1 else 0
  have hlhs :
      (∑ ω ∈ S₁, ∑ τ ∈ S₂, if good ω τ ∧ b ω τ ∈ B then p₁ ω * p₂ τ else 0) =
        ∑ ω ∈ S₁, ∑ τ ∈ S₂, p₁ ω * p₂ τ * ind ω τ := by
    refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun τ _ => ?_
    dsimp only [ind]
    split_ifs <;> ring
  rw [hlhs]
  refine (cauchy_schwarz_product_sq_le S₁ S₂ p₁ p₂ ind hp₂_nn hp₂_sum).trans ?_
  refine Finset.sum_le_sum fun ω hω => Finset.sum_le_sum fun ω' hω' => ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp₁_nn ω hω) (hp₁_nn ω' hω'))
  refine Finset.sum_le_sum fun τ hτ => ?_
  dsimp only [ind]
  split_ifs with h1 h2 h3 <;> try linarith [hp₂_nn τ hτ]
  exact False.elim (h3 ⟨h1.1, h2.1,
    Finset.mem_image.mpr ⟨(b ω τ, b ω' τ), Finset.mem_product.mpr ⟨h1.2, h2.2⟩, rfl⟩⟩)

/-- **Exact Algebraic Rank-1 Suffix-Scalar Cancellation for Unit Factors (`cartan_rank1_ratio_suffix_cancellation`)**:
Over any commutative ring `R` (in particular `TruncPoly F m`), if `B₁ = c₁ • rankOneMat x₁ y₁`
and `B₂ = c₂ • rankOneMat x₂ y₂` are rank-1 Cartan approximations with unit scalar pairings
`c₁, c₂, a₁, a₂, d₁, d₂ : Rˣ`, then for any suffix vector `z` and any unit scalar twist `s : Rˣ`
(modelling right-suffix scalar drift `z ↦ s • z`), the ratio of raw matrix coefficients cancels `s`
identically and equals `(c₁ * a₁) * (c₂ * a₂)⁻¹ * (d₁ * d₂⁻¹)` (the `u`-adic valuation shift and
remainder truncation are proved in prose in Lemma 4.1). -/
theorem cartan_rank1_ratio_suffix_cancellation
    {R : Type*} [CommRing R] {d : ℕ}
    (x₁ y₁ x₂ y₂ y_star z : Fin d → R)
    (c₁ c₂ a₁ a₂ d₁ d₂ s : Rˣ)
    (ha₁ : dotProduct y_star x₁ = a₁.val)
    (ha₂ : dotProduct y_star x₂ = a₂.val)
    (hd₁ : dotProduct y₁ z = d₁.val)
    (hd₂ : dotProduct y₂ z = d₂.val) :
    ∃ (num den : Rˣ),
      num.val = dotProduct y_star ((c₁.val • rankOneMat x₁ y₁) *ᵥ (s.val • z)) ∧
      den.val = dotProduct y_star ((c₂.val • rankOneMat x₂ y₂) *ᵥ (s.val • z)) ∧
      num * den⁻¹ = (c₁ * a₁) * (c₂ * a₂)⁻¹ * (d₁ * d₂⁻¹) := by
  refine ⟨c₁ * a₁ * s * d₁, c₂ * a₂ * s * d₂, ?_, ?_, ?_⟩
  · rw [Matrix.smul_mulVec, Matrix.mulVec_smul, rankOneMat_mulVec,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, ha₁, hd₁]
    simp [smul_eq_mul, mul_left_comm, mul_comm]
  · rw [Matrix.smul_mulVec, Matrix.mulVec_smul, rankOneMat_mulVec,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, ha₂, hd₂]
    simp [smul_eq_mul, mul_left_comm, mul_comm]
  · have hreord :
        c₁ * a₁ * s * d₁ * (c₂ * a₂ * s * d₂)⁻¹ =
          (c₁ * a₁) * (c₂ * a₂)⁻¹ * (d₁ * d₂⁻¹) * (s * s⁻¹) := by
      simp only [mul_inv_rev]
      ac_rfl
    rw [hreord, mul_inv_cancel, mul_one]

/-- **Adapted Martingale MGF Induction (`adapted_mgf_le_pow`)**:
If a sequence of partial sums `S : Fin (T + 1) → Ω → ℝ` starts at `S 0 = 0` and obeys the
one-step multiplicative MGF contraction
`∑ ω ∈ Ωs, P ω * exp (c * S (k + 1) ω) ≤ base * ∑ ω ∈ Ωs, P ω * exp (c * S k ω)`
at every step `k < T`, then the terminal MGF satisfies
`∑ ω ∈ Ωs, P ω * exp (c * S T ω) ≤ base ^ T * ∑ ω ∈ Ωs, P ω`.
Applies identically to both forward (`G_1, …, G_T`) and backward (`H_T, …, H_1`) filtrations. -/
theorem adapted_mgf_le_pow
    {Ω : Type*} (Ωs : Finset Ω) (P : Ω → ℝ) (c base : ℝ)
    (hbase : 0 ≤ base)
    {T : ℕ} (S : ℕ → Ω → ℝ)
    (hS0 : ∀ ω ∈ Ωs, S 0 ω = 0)
    (hstep : ∀ k < T,
      ∑ ω ∈ Ωs, P ω * Real.exp (c * S (k + 1) ω) ≤
        base * ∑ ω ∈ Ωs, P ω * Real.exp (c * S k ω)) :
    ∑ ω ∈ Ωs, P ω * Real.exp (c * S T ω) ≤ base ^ T * ∑ ω ∈ Ωs, P ω := by
  have hrec : ∀ n ≤ T,
      ∑ ω ∈ Ωs, P ω * Real.exp (c * S n ω) ≤ base ^ n * ∑ ω ∈ Ωs, P ω := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [pow_zero, one_mul]
      refine le_of_eq (Finset.sum_congr rfl fun ω hω => ?_)
      rw [hS0 ω hω, mul_zero, Real.exp_zero, mul_one]
    | succ k ih =>
      intro hk
      have hk_lt : k < T := Nat.lt_of_succ_le hk
      calc ∑ ω ∈ Ωs, P ω * Real.exp (c * S (k + 1) ω)
          ≤ base * ∑ ω ∈ Ωs, P ω * Real.exp (c * S k ω) := hstep k hk_lt
        _ ≤ base * (base ^ k * ∑ ω ∈ Ωs, P ω) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hk_lt)) hbase
        _ = base ^ (k + 1) * ∑ ω ∈ Ωs, P ω := by rw [pow_succ']; ring
  exact hrec T le_rfl

/-- **Forward-Backward Coupled Chernoff Escape Bound (`forward_backward_coupled_escape_bound`)**:
On any finite probability space `(Ωs, P)` (`0 ≤ P`, `∑ P ≤ 1`), suppose a target event `E` implies
pointwise `S_G ω ≤ S_H ω` for a forward-adapted hit count `S_G` (conditional rate `≥ ρ_G`) and a
backward-adapted bad-buffer count `S_H` (conditional rate `≤ ρ_H ≤ ρ_G / 16`), captured by the
elementary MGF bounds at `λ = 1` and `μ = 1/2`:
  * `∑ ω ∈ Ωs, P ω * exp (-S_G ω) ≤ (1 - ρ_G + ρ_G * exp (-1)) ^ T`,
  * `∑ ω ∈ Ωs, P ω * exp ((1/2) * S_H ω) ≤ (1 - ρ_H + ρ_H * exp (1/2)) ^ T`.
Then `∑ ω ∈ Ωs, (if E ω then P ω else 0) ≤ 2 * exp (-(1/16) * ρ_G * T)`. -/
theorem forward_backward_coupled_escape_bound
    {Ω : Type*} (Ωs : Finset Ω) (P : Ω → ℝ)
    (E : Ω → Prop) [DecidablePred E]
    (S_G S_H : Ω → ℝ) (ρ_G ρ_H : ℝ) (T : ℕ)
    (hP_nn : ∀ ω ∈ Ωs, 0 ≤ P ω)
    (hρG_pos : 0 < ρ_G) (hρG_le : ρ_G ≤ 1)
    (hρH_nn : 0 ≤ ρ_H) (hρH_le : ρ_H ≤ ρ_G / 16)
    (hcouple : ∀ ω ∈ Ωs, E ω → S_G ω ≤ S_H ω)
    (hmgf_G : ∑ ω ∈ Ωs, P ω * Real.exp (-S_G ω) ≤ (1 - ρ_G + ρ_G * Real.exp (-1)) ^ T)
    (hmgf_H : ∑ ω ∈ Ωs, P ω * Real.exp ((1 / 2 : ℝ) * S_H ω) ≤
      (1 - ρ_H + ρ_H * Real.exp (1 / 2 : ℝ)) ^ T) :
    (∑ ω ∈ Ωs, if E ω then P ω else 0) ≤
      2 * Real.exp (-(1 / 16 : ℝ) * ρ_G * (T : ℝ)) := by
  let θ : ℝ := (1 / 4 : ℝ) * ρ_G * (T : ℝ)
  -- Elementary bounds from `x + 1 ≤ exp x`: `exp (-1) ≤ 1 / 2` and `exp (1 / 2) ≤ 2`.
  have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    have h2 : ((1 / 2 : ℝ)⁻¹) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      norm_num at this ⊢
      linarith
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)).mpr h2
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hhalf : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right hhalf (Real.exp_pos (1 / 2 : ℝ)).le
    rw [inv_mul_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne'] at hmul
    linarith
  -- Split `E` into `{S_G < θ}` and `{S_H ≥ θ}` via `S_G ≤ S_H` on `E`.
  have hsplit :
      (∑ ω ∈ Ωs, if E ω then P ω else 0) ≤
        (∑ ω ∈ Ωs, if S_G ω < θ then P ω else 0) +
        (∑ ω ∈ Ωs, if θ ≤ S_H ω then P ω else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω hω => ?_
    have hP0 := hP_nn ω hω
    by_cases hE : E ω
    · have hle := hcouple ω hω hE
      by_cases hlt : S_G ω < θ
      · simp only [hE, hlt, ↓reduceIte]
        split_ifs <;> linarith
      · have hge : θ ≤ S_H ω := le_trans (not_lt.mp hlt) hle
        simp only [hE, hlt, hge, ↓reduceIte]
        linarith
    · simp only [hE, ↓reduceIte]
      split_ifs <;> linarith
  -- Bound 1: Forward Chernoff at `λ = 1`.
  have hbound_G :
      (∑ ω ∈ Ωs, if S_G ω < θ then P ω else 0) ≤
        Real.exp (-(1 / 16 : ℝ) * ρ_G * (T : ℝ)) := by
    have hmarkov :
        (∑ ω ∈ Ωs, if S_G ω < θ then P ω else 0) ≤
          Real.exp θ * ∑ ω ∈ Ωs, P ω * Real.exp (-S_G ω) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      have hP0 := hP_nn ω hω
      split_ifs with hlt
      · have h1 : (1 : ℝ) ≤ Real.exp (θ - S_G ω) := Real.one_le_exp (by linarith)
        calc P ω = P ω * 1 := (mul_one _).symm
          _ ≤ P ω * Real.exp (θ - S_G ω) := mul_le_mul_of_nonneg_left h1 hP0
          _ = Real.exp θ * (P ω * Real.exp (-S_G ω)) := by
              rw [sub_eq_add_neg, Real.exp_add]; ring
      · positivity
    have hbase_G : 1 - ρ_G + ρ_G * Real.exp (-1) ≤ Real.exp (-(1 / 2 : ℝ) * ρ_G) := by
      calc 1 - ρ_G + ρ_G * Real.exp (-1)
          ≤ 1 - ρ_G + ρ_G * (1 / 2) := by nlinarith
        _ = -(1 / 2 : ℝ) * ρ_G + 1 := by ring
        _ ≤ Real.exp (-(1 / 2 : ℝ) * ρ_G) := Real.add_one_le_exp _
    have hbase_G_nn : 0 ≤ 1 - ρ_G + ρ_G * Real.exp (-1) := by
      have := Real.exp_pos (-1 : ℝ)
      nlinarith
    calc (∑ ω ∈ Ωs, if S_G ω < θ then P ω else 0)
        ≤ Real.exp θ * ∑ ω ∈ Ωs, P ω * Real.exp (-S_G ω) := hmarkov
      _ ≤ Real.exp θ * (1 - ρ_G + ρ_G * Real.exp (-1)) ^ T :=
          mul_le_mul_of_nonneg_left hmgf_G (Real.exp_pos _).le
      _ ≤ Real.exp θ * (Real.exp (-(1 / 2 : ℝ) * ρ_G)) ^ T :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_G_nn hbase_G T) (Real.exp_pos _).le
      _ = Real.exp (-(1 / 4 : ℝ) * ρ_G * (T : ℝ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; dsimp only [θ]; ring
      _ ≤ Real.exp (-(1 / 16 : ℝ) * ρ_G * (T : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith)
  -- Bound 2: Backward Chernoff at `μ = 1 / 2`.
  have hbound_H :
      (∑ ω ∈ Ωs, if θ ≤ S_H ω then P ω else 0) ≤
        Real.exp (-(1 / 16 : ℝ) * ρ_G * (T : ℝ)) := by
    have hmarkov :
        (∑ ω ∈ Ωs, if θ ≤ S_H ω then P ω else 0) ≤
          Real.exp (-(1 / 2 : ℝ) * θ) * ∑ ω ∈ Ωs, P ω * Real.exp ((1 / 2 : ℝ) * S_H ω) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      have hP0 := hP_nn ω hω
      split_ifs with hge
      · have h1 : (1 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * (S_H ω - θ)) :=
          Real.one_le_exp (by linarith)
        calc P ω = P ω * 1 := (mul_one _).symm
          _ ≤ P ω * Real.exp ((1 / 2 : ℝ) * (S_H ω - θ)) := mul_le_mul_of_nonneg_left h1 hP0
          _ = Real.exp (-(1 / 2 : ℝ) * θ) * (P ω * Real.exp ((1 / 2 : ℝ) * S_H ω)) := by
              have : (1 / 2 : ℝ) * (S_H ω - θ) = -(1 / 2 : ℝ) * θ + (1 / 2 : ℝ) * S_H ω := by ring
              rw [this, Real.exp_add]; ring
      · positivity
    have hbase_H : 1 - ρ_H + ρ_H * Real.exp (1 / 2 : ℝ) ≤ Real.exp ((1 / 16 : ℝ) * ρ_G) := by
      calc 1 - ρ_H + ρ_H * Real.exp (1 / 2 : ℝ)
          ≤ 1 - ρ_H + ρ_H * 2 := by nlinarith
        _ = ρ_H + 1 := by ring
        _ ≤ (1 / 16 : ℝ) * ρ_G + 1 := by linarith
        _ ≤ Real.exp ((1 / 16 : ℝ) * ρ_G) := Real.add_one_le_exp _
    have hbase_H_nn : 0 ≤ 1 - ρ_H + ρ_H * Real.exp (1 / 2 : ℝ) := by
      have : (1 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := Real.one_le_exp (by norm_num)
      nlinarith
    calc (∑ ω ∈ Ωs, if θ ≤ S_H ω then P ω else 0)
        ≤ Real.exp (-(1 / 2 : ℝ) * θ) * ∑ ω ∈ Ωs, P ω * Real.exp ((1 / 2 : ℝ) * S_H ω) := hmarkov
      _ ≤ Real.exp (-(1 / 2 : ℝ) * θ) * (1 - ρ_H + ρ_H * Real.exp (1 / 2 : ℝ)) ^ T :=
          mul_le_mul_of_nonneg_left hmgf_H (Real.exp_pos _).le
      _ ≤ Real.exp (-(1 / 2 : ℝ) * θ) * (Real.exp ((1 / 16 : ℝ) * ρ_G)) ^ T :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_H_nn hbase_H T) (Real.exp_pos _).le
      _ = Real.exp (-(1 / 16 : ℝ) * ρ_G * (T : ℝ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; dsimp only [θ]; ring
  linarith

/-- **Theorem 3(b) Abstract Cauchy–Schwarz Coupled Cartan-Block Decay Bridge**:
Abstract multilinear bridge converting the squared twisted-tree mass bound
`(∑ b ∈ B, σ j b)^2 ≤ C_err * |F|^(-c_err * m) + 2 * exp (-(1/16) * ρ_G * ⌊c₁ * L⌋)`
(established in prose from `NT_tree` via Lemma 4.1 and Proposition 4.2 using
`cauchy_schwarz_quotient_tree_reduction` and `forward_backward_coupled_escape_bound`)
directly into `‖⋯‖ ≤ |F|^(-δ_ml * m)` via `theorem3_alternating_cartan_decay`. -/
theorem theorem3_cauchy_schwarz_coupled_cartan_decay :
    ∃ (c₁ c₂ c₃ c₀ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₀ ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
        [CharP F p] [Algebra (ZMod p) F] (κ' ρ_G c_depth c_err C_err : ℝ),
        0 < κ' → κ' < 1 → 0 < ρ_G → 0 < c_depth → 0 < c_err → 0 ≤ C_err →
        let f : ℕ := Module.finrank (ZMod p) F
        let η : ℝ := κ' / 3
        let δ₀ : ℝ := cartanTreeDepthFrac f κ'
        let ε_tree : ℝ := min (c_err / 2) (ρ_G * c_depth / (64 * Real.log (Fintype.card F : ℝ)))
        let ε_T : ℝ := cartanTreeMassExp f κ' ε_tree
        let ε_flat : ℝ :=
          min (c₁ * κ' * κ' * η ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3))
            (min (c₂ * κ' ^ 3 * η / (f : ℝ)) (c₃ * ε_T))
        let ε₀ : ℝ :=
          min (c₀ * min (κ' * η / (p : ℝ) ^ 3) (min (κ' ^ 2 * δ₀) ε_T)) (κ' / 6)
        let k : ℕ := Nat.ceil ((1 - κ' / 3) / ε_flat)
        let δ_ml : ℝ := κ' / (2 : ℝ) ^ (k + 2)
        ∃ m₀ : ℕ, ∀ (m d : ℕ) (hm : 0 < m), m₀ ≤ m → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
          ∀ (u v : Fin (k + 1) → Fin d → TruncPoly F m)
            (ξ x : Fin d → TruncPoly F m)
            {Ω₀ Ω₁ : Type*} {Ω_mid : Fin k → Type*}
            (w₀ : Ω₀ → ℝ) (w_mid : ∀ i : Fin k, Ω_mid i → ℝ) (w₁ : Ω₁ → ℝ)
            (S₀ : Finset Ω₀) (S_mid : ∀ i : Fin k, Finset (Ω_mid i)) (S₁ : Finset Ω₁)
            (X₀ : Ω₀ → Matrix (Fin d) (Fin d) (TruncPoly F m))
            (X_mid : ∀ i : Fin k, Ω_mid i → Matrix (Fin d) (Fin d) (TruncPoly F m))
            (X₁ : Ω₁ → Matrix (Fin d) (Fin d) (TruncPoly F m))
            (g : ∀ i : Fin k, Ω_mid i → (TruncPoly F m)ˣ),
            (∀ (i : Fin k) (ω : Ω_mid i), ω ∈ S_mid i →
              dotProduct (v i.castSucc) (X_mid i ω *ᵥ u i.succ) = (g i ω).val) →
            let μ₀ := restrictedPushforward w₀ S₀ (fun ω₀ => dotProduct ξ (X₀ ω₀ *ᵥ u 0))
            let σ := fun i => restrictedPushforward (w_mid i) (S_mid i) (g i)
            let μ₁ := restrictedPushforward w₁ S₁
              (fun ω₁ => dotProduct (v (Fin.last k)) (X₁ ω₁ *ᵥ x))
            (∀ a, 0 ≤ μ₀ a) → (∑ a, μ₀ a ≤ 1) →
            (∀ y, 0 ≤ μ₁ y) → (∑ y, μ₁ y ≤ 1) →
            (∀ j b, 0 ≤ σ j b) → (∀ j, ∑ b, σ j b ≤ 1) →
            (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : TruncPoly F r,
                pushProj hr μ₀ y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : TruncPoly F r,
                pushProj hr μ₁ y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (j : Fin k) (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : (TruncPoly F r)ˣ,
                pushProjUnit hr (σ j) y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (j : Fin k) (d₀ : ℕ) (E : Subfield F) (γ : Fˣ),
              isAdmissibleTreeParam d₀ E →
              ∀ B : Finset (TruncPoly F m)ˣ,
                isQuotientTwistedTree d₀ E γ (Nat.ceil (δ₀ * (m : ℝ))) B →
                (∑ b ∈ B, σ j b) ^ 2 ≤
                  C_err * (Fintype.card F : ℝ) ^ (-c_err * (m : ℝ)) +
                  2 * Real.exp (-(1 / 16 : ℝ) * ρ_G *
                    (Nat.floor (c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ)) : ℝ))) →
            ∀ ξ_eff : (TruncPoly F m)ˣ,
              ‖∑ ω₀ ∈ S₀, ∑ ω₁ ∈ S₁, ∑ ω_mid ∈ Fintype.piFinset S_mid,
                  ((w₀ ω₀ : ℂ) * (w₁ ω₁ : ℂ) * ∏ i : Fin k, (w_mid i (ω_mid i) : ℂ)) *
                    residueChar F m hm
                      (ξ_eff.val * dotProduct ξ
                        (alternatingCartanProd
                          (assembleEvenBlocks (X₀ ω₀) (fun i => X_mid i (ω_mid i)) (X₁ ω₁))
                          u v *ᵥ x))‖ ≤
                (Fintype.card F : ℝ) ^ (-δ_ml * (m : ℝ)) := by
  obtain ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, hthm3⟩ := theorem3_alternating_cartan_decay
  refine ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, ?_⟩
  intro p hp F _ _ _ _ _ κ' ρ_G c_depth c_err C_err hκ'_pos hκ'_lt1 hρG hcd hcerr hCerr
    f η δ₀ ε_tree ε_T ε_flat ε₀ k δ_ml
  have hcard_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    exact_mod_cast h1
  have hlogF_pos : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hcard_gt1
  have hεtree_pos : 0 < ε_tree := by
    dsimp only [ε_tree]
    exact lt_min (by positivity) (by positivity)
  have hdag := acyclic_param_dag_pos p F hκ'_pos hκ'_lt1 hεtree_pos
  have hδ₀_pos : 0 < δ₀ := hdag.1
  have hεT_pos : 0 < ε_T := hdag.2.2
  obtain ⟨m₁, hm₁⟩ := hthm3 p F κ' ε_tree hκ'_pos hκ'_lt1 hεtree_pos
  -- Pick `m₀` large enough that both terms in the squared bound are `≤ (1/2) * |F|^(-2 * ε_T * m)`.
  let C_total : ℝ := max (2 * C_err + 1) (4 * Real.exp ((1 / 16 : ℝ) * ρ_G))
  have hCtot_pos : 0 < C_total := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let m₂ : ℕ := Nat.ceil ((Real.log C_total) / (ε_T * Real.log (Fintype.card F : ℝ))) + 1
  let m₀ : ℕ := max m₁ m₂
  refine ⟨m₀, ?_⟩
  intro m d hm hm_ge ε hε_pos hε_le u v ξ x Ω₀ Ω₁ Ω_mid w₀ w_mid w₁ S₀ S_mid S₁
    X₀ X_mid X₁ g hg μ₀ σ μ₁ hμ₀_nn hμ₀_sum hμ₁_nn hμ₁_sum hσ_nn hσ_sum
    hμ₀_f hμ₁_f hσ_f hsq ξ_eff
  have hm_m1 : m₁ ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm_m2 : m₂ ≤ m := le_trans (le_max_right _ _) hm_ge
  refine hm₁ m d hm hm_m1 ε hε_pos hε_le u v ξ x w₀ w_mid w₁ S₀ S_mid S₁
    X₀ X_mid X₁ g hg hμ₀_nn hμ₀_sum hμ₁_nn hμ₁_sum hσ_nn hσ_sum hμ₀_f hμ₁_f hσ_f ?_ ξ_eff
  intro j d₀ E γ hadm B hQ
  have hS_nn : 0 ≤ ∑ b ∈ B, σ j b := Finset.sum_nonneg fun b _ => hσ_nn j b
  have htarget_nn : 0 ≤ (Fintype.card F : ℝ) ^ (-ε_T * (m : ℝ)) :=
    Real.rpow_nonneg (by linarith) _
  -- Show `(∑ b ∈ B, σ j b)^2 ≤ (|F|^(-ε_T * m))^2 = |F|^(-2 * ε_T * m)`.
  have hsq_bound :
      (∑ b ∈ B, σ j b) ^ 2 ≤ ((Fintype.card F : ℝ) ^ (-ε_T * (m : ℝ))) ^ 2 := by
    have hpow2 :
        ((Fintype.card F : ℝ) ^ (-ε_T * (m : ℝ))) ^ 2 =
          (Fintype.card F : ℝ) ^ (-2 * ε_T * (m : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1; push_cast; ring
    rw [hpow2]
    have hlog_ge : Real.log C_total ≤ ε_T * (m : ℝ) * Real.log (Fintype.card F : ℝ) := by
      have hceil : (Real.log C_total) / (ε_T * Real.log (Fintype.card F : ℝ)) ≤ (m : ℝ) := by
        have h1 : Nat.ceil ((Real.log C_total) / (ε_T * Real.log (Fintype.card F : ℝ))) ≤ m :=
          le_trans (by omega) hm_m2
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
      have hden_pos : 0 < ε_T * Real.log (Fintype.card F : ℝ) := mul_pos hεT_pos hlogF_pos
      have := (div_le_iff₀ hden_pos).mp hceil
      linarith
    have hCtot_le : C_total ≤ (Fintype.card F : ℝ) ^ (ε_T * (m : ℝ)) := by
      rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (Fintype.card F : ℝ))]
      rw [← Real.exp_log hCtot_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have hδ₀_le1 : δ₀ ≤ 1 := le_trans hdag.2.1 (by norm_num)
    have hεT_le_cerr : 3 * ε_T ≤ c_err := by
      have h1 : ε_tree ≤ c_err / 2 := min_le_left _ _
      dsimp only [ε_T, cartanTreeMassExp]
      nlinarith
    have hterm1 :
        C_err * (Fintype.card F : ℝ) ^ (-c_err * (m : ℝ)) ≤
          (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (-2 * ε_T * (m : ℝ)) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h2Cerr : 2 * C_err ≤ (Fintype.card F : ℝ) ^ (ε_T * (m : ℝ)) := by
        have : 2 * C_err ≤ C_total := le_trans (by linarith) (le_max_left _ _)
        exact this.trans hCtot_le
      have hpow_le :
          (Fintype.card F : ℝ) ^ (-c_err * (m : ℝ)) ≤
            (Fintype.card F : ℝ) ^ (-3 * ε_T * (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hcard_gt1.le (by nlinarith)
      calc C_err * (Fintype.card F : ℝ) ^ (-c_err * (m : ℝ))
          ≤ C_err * (Fintype.card F : ℝ) ^ (-3 * ε_T * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le hCerr
        _ = (1 / 2 : ℝ) * ((2 * C_err) * (Fintype.card F : ℝ) ^ (-3 * ε_T * (m : ℝ))) := by ring
        _ ≤ (1 / 2 : ℝ) * ((Fintype.card F : ℝ) ^ (ε_T * (m : ℝ)) *
              (Fintype.card F : ℝ) ^ (-3 * ε_T * (m : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right h2Cerr (Real.rpow_nonneg (by linarith) _)
        _ = (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (-2 * ε_T * (m : ℝ)) := by
            rw [← Real.rpow_add (by linarith : (0 : ℝ) < (Fintype.card F : ℝ))]
            congr 2; ring
    have hterm2 :
        2 * Real.exp (-(1 / 16 : ℝ) * ρ_G *
            (Nat.floor (c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ)) : ℝ)) ≤
          (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (-2 * ε_T * (m : ℝ)) := by
      have hL_ge : δ₀ * (m : ℝ) ≤ (Nat.ceil (δ₀ * (m : ℝ)) : ℝ) := Nat.le_ceil _
      have hfl_ge :
          c_depth * (δ₀ * (m : ℝ)) - 1 ≤
            (Nat.floor (c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ)) : ℝ) := by
        have hpos_arg : 0 ≤ c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ) := by positivity
        have hlt := Nat.lt_floor_add_one (c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ))
        have hmul : c_depth * (δ₀ * (m : ℝ)) ≤ c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ) :=
          mul_le_mul_of_nonneg_left hL_ge hcd.le
        linarith
      have hrate_ge : 3 * ε_T * Real.log (Fintype.card F : ℝ) ≤ (1 / 16 : ℝ) * ρ_G * c_depth * δ₀ := by
        have h1 : ε_tree ≤ ρ_G * c_depth / (64 * Real.log (Fintype.card F : ℝ)) := min_le_right _ _
        have h2 : ε_tree * Real.log (Fintype.card F : ℝ) ≤ ρ_G * c_depth / 64 := by
          have := mul_le_mul_of_nonneg_right h1 hlogF_pos.le
          have hne : (64 : ℝ) * Real.log (Fintype.card F : ℝ) ≠ 0 := by positivity
          calc ε_tree * Real.log (Fintype.card F : ℝ)
              ≤ (ρ_G * c_depth / (64 * Real.log (Fintype.card F : ℝ))) *
                  Real.log (Fintype.card F : ℝ) := this
            _ = ρ_G * c_depth / 64 := by field_simp
        have hrc_nn : 0 ≤ ρ_G * c_depth := by positivity
        have h3 : (3 / 2 : ℝ) * (ε_tree * Real.log (Fintype.card F : ℝ)) ≤
            (1 / 16 : ℝ) * ρ_G * c_depth := by
          linarith
        have h4 := mul_le_mul_of_nonneg_right h3 hδ₀_pos.le
        dsimp only [ε_T, cartanTreeMassExp]
        linarith
      have h4exp : 4 * Real.exp ((1 / 16 : ℝ) * ρ_G) ≤ (Fintype.card F : ℝ) ^ (ε_T * (m : ℝ)) :=
        (le_max_right _ _).trans hCtot_le
      have hexp_le :
          Real.exp (-(1 / 16 : ℝ) * ρ_G *
              (Nat.floor (c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ)) : ℝ)) ≤
            Real.exp ((1 / 16 : ℝ) * ρ_G) * (Fintype.card F : ℝ) ^ (-3 * ε_T * (m : ℝ)) := by
        rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (Fintype.card F : ℝ)), ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have h1 : -(1 / 16 : ℝ) * ρ_G *
            (Nat.floor (c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ)) : ℝ) ≤
            (1 / 16 : ℝ) * ρ_G - (1 / 16 : ℝ) * ρ_G * c_depth * δ₀ * (m : ℝ) := by
          nlinarith
        nlinarith
      calc 2 * Real.exp (-(1 / 16 : ℝ) * ρ_G *
              (Nat.floor (c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ)) : ℝ))
          ≤ 2 * (Real.exp ((1 / 16 : ℝ) * ρ_G) *
              (Fintype.card F : ℝ) ^ (-3 * ε_T * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        _ = (1 / 2 : ℝ) * ((4 * Real.exp ((1 / 16 : ℝ) * ρ_G)) *
              (Fintype.card F : ℝ) ^ (-3 * ε_T * (m : ℝ))) := by ring
        _ ≤ (1 / 2 : ℝ) * ((Fintype.card F : ℝ) ^ (ε_T * (m : ℝ)) *
              (Fintype.card F : ℝ) ^ (-3 * ε_T * (m : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right h4exp (Real.rpow_nonneg (by linarith) _)
        _ = (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (-2 * ε_T * (m : ℝ)) := by
            rw [← Real.rpow_add (by linarith : (0 : ℝ) < (Fintype.card F : ℝ))]
            congr 2; ring
    have hcomb := hsq j d₀ E γ hadm B hQ
    linarith
  nlinarith

end Remark42CauchySchwarzCoupledEscape

/-!
## Section 8: Plücker-Dominant Exterior-Square Residue Isometry & Burn-In Coupled Escape Bridge

This section formalizes the algebraic and probabilistic primitives underlying the Plücker-dominant
reducible exterior-square analysis (`\bigwedge^2 F^d`, Lemma 4.1 + Proposition 4.3 (PD1)/(PD2)):
1. `plucker_quadric_decomposable`: the exact Plücker quadratic identity on decomposable bivectors
   `a ∧ b` in `\bigwedge^2 R^4` over any commutative ring `R`.
2. `sp4_plucker_residue_isometry`: over any field `K` (arbitrary characteristic `p ≥ 2`, including
   characteristic `2`), a nonzero decomposable bivector in `\bigwedge^2 K^4` can never be a scalar
   multiple of the standard rank-4 symplectic 2-form `e_0 ∧ e_1 + e_2 ∧ e_3` (which lifts in prose
   in Lemma 4.1(a) to exact ultrametric quotient isometry `‖Ω - c ω_symp‖ = ‖Ω‖` on `F^{2m}` in any
   full-space Darboux `𝒪_F`-basis).
3. `steinberg_char2_rank4_plucker_residue_isometry`: over any field `K` (in particular
   characteristic `2`, where the rank-4 Steinberg exterior square has a non-semisimple 1-dimensional
   intersection line `V_w^* ∩ \widetilde{U}_w^\perp = K(e_0 ∧ e_3 + e_1 ∧ e_2)`), no nonzero
   decomposable bivector lies on that intersection line.
4. `wedge2_det_bilin_factorization`: exact `2 × 2` determinant bilinear factorization over any
   commutative ring `R` and finite index set `ι`.
5. `burn_in_forward_backward_coupled_escape_bound`: extension of
   `forward_backward_coupled_escape_bound` to the post-burn-in bad-event decomposition `E \ B_ext`.
6. `theorem3_plucker_dominant_cartan_decay`: abstract machine-checked multilinear bridge receiving
   the burn-in squared coupled-escape bound (proved in prose by Lemma 4.2 + Proposition 4.3
   (PD1)/(PD2)) with the linear union-bound factor `(m : ℝ)`, `δ₀`-scaled exponent `c_err' * δ₀`
   (keeping `ε_tree` strictly independent of `δ₀`), and post-burn-in rate `-(1/32) * ρ_G`,
   converting it directly into `‖⋯‖ ≤ |F|^(-δ_ml * m)`.
-/

section PluckerDominantReducibleWedge2

/-- **Plücker Quadric Identity on Decomposable Bivectors**:
For any commutative ring `R` and vectors `a, b : Fin 4 → R`, the exterior square coordinates
`ω i j = a i * b j - a j * b i` satisfy the exact Plücker quadric
`ω 0 1 * ω 2 3 - ω 0 2 * ω 1 3 + ω 0 3 * ω 1 2 = 0`. -/
theorem plucker_quadric_decomposable {R : Type*} [CommRing R] (a b : Fin 4 → R) :
    let ω : Fin 4 → Fin 4 → R := fun i j => a i * b j - a j * b i
    ω 0 1 * ω 2 3 - ω 0 2 * ω 1 3 + ω 0 3 * ω 1 2 = 0 := by
  dsimp only
  ring

/-- **Symplectic `\mathrm{Sp}_4` Plücker Residue-Field Obstruction (All Characteristics `p ≥ 2`)**:
Over any field `K` of arbitrary characteristic (including characteristic `2`), a nonzero
decomposable bivector `a ∧ b ∈ \bigwedge^2 K^4` cannot equal `c · (e_0 ∧ e_1 + e_2 ∧ e_3)` for any
scalar `c : K`. Combined in prose with a full-space Darboux `𝒪_F`-basis (Lemma 4.1(a)), this yields
exact ultrametric quotient isometry `‖Ω - c ω_symp‖ = ‖Ω‖` for every decomposable bivector on
`F^{2m}`, `m ≥ 2`. -/
theorem sp4_plucker_residue_isometry {K : Type*} [Field K]
    (a b : Fin 4 → K)
    (hne : ∃ i j : Fin 4, a i * b j - a j * b i ≠ 0)
    (c : K) :
    ¬ (a 0 * b 1 - a 1 * b 0 = c ∧
       a 2 * b 3 - a 3 * b 2 = c ∧
       a 0 * b 2 - a 2 * b 0 = 0 ∧
       a 0 * b 3 - a 3 * b 0 = 0 ∧
       a 1 * b 2 - a 2 * b 1 = 0 ∧
       a 1 * b 3 - a 3 * b 1 = 0) := by
  rintro ⟨h01, h23, h02, h03, h12, h13⟩
  have hpl := plucker_quadric_decomposable a b
  dsimp only at hpl
  rw [h01, h23, h02, h03, h12, h13] at hpl
  have hc2 : c * c = 0 := by linear_combination hpl
  have hc0 : c = 0 := mul_self_eq_zero.mp hc2
  rw [hc0] at h01 h23
  have hswap : ∀ x y : K, x - y = 0 → y - x = 0 := fun _ _ h => by linear_combination -h
  obtain ⟨i, j, hij⟩ := hne
  apply hij
  fin_cases i <;> fin_cases j <;>
    (first
      | exact sub_self _
      | exact h01 | exact h23 | exact h02 | exact h03 | exact h12 | exact h13
      | exact hswap _ _ h01 | exact hswap _ _ h23 | exact hswap _ _ h02
      | exact hswap _ _ h03 | exact hswap _ _ h12 | exact hswap _ _ h13)

/-- **Steinberg Characteristic-2 Rank-4 Plücker Residue Isometry**:
Over any field `K` (and specifically certifying the characteristic-`2` non-semisimple intersection
line `V_w^* ∩ \widetilde{U}_w^\perp = K · (e_0 ∧ e_3 + e_1 ∧ e_2)`), a nonzero decomposable
bivector `a ∧ b ∈ \bigwedge^2 K^4` cannot satisfy `ω 0 3 = ω 1 2 = c` with all other upper
coordinates vanishing. -/
theorem steinberg_char2_rank4_plucker_residue_isometry {K : Type*} [Field K]
    (a b : Fin 4 → K)
    (hne : ∃ i j : Fin 4, a i * b j - a j * b i ≠ 0)
    (c : K) :
    ¬ (a 0 * b 1 - a 1 * b 0 = 0 ∧
       a 2 * b 3 - a 3 * b 2 = 0 ∧
       a 0 * b 2 - a 2 * b 0 = 0 ∧
       a 1 * b 3 - a 3 * b 1 = 0 ∧
       a 0 * b 3 - a 3 * b 0 = c ∧
       a 1 * b 2 - a 2 * b 1 = c) := by
  rintro ⟨h01, h23, h02, h13, h03, h12⟩
  have hpl := plucker_quadric_decomposable a b
  dsimp only at hpl
  rw [h01, h23, h02, h03, h12, h13] at hpl
  have hc2 : c * c = 0 := by linear_combination hpl
  have hc0 : c = 0 := mul_self_eq_zero.mp hc2
  rw [hc0] at h03 h12
  have hswap : ∀ x y : K, x - y = 0 → y - x = 0 := fun _ _ h => by linear_combination -h
  obtain ⟨i, j, hij⟩ := hne
  apply hij
  fin_cases i <;> fin_cases j <;>
    (first
      | exact sub_self _
      | exact h01 | exact h23 | exact h02 | exact h03 | exact h12 | exact h13
      | exact hswap _ _ h01 | exact hswap _ _ h23 | exact hswap _ _ h02
      | exact hswap _ _ h03 | exact hswap _ _ h12 | exact hswap _ _ h13)

/-- **Exact `2 × 2` Determinant Bilinear Factorization**:
For any commutative ring `R`, finite index type `ι`, and vectors `y₁, y₂, e₁, e₂ : ι → R`,
the `2 × 2` determinant of the inner-product matrix `⟨y_a, e_b⟩` factors linearly in `y₂`. -/
theorem wedge2_det_bilin_factorization {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (y₁ y₂ e₁ e₂ : ι → R) :
    (∑ i, y₁ i * e₁ i) * (∑ j, y₂ j * e₂ j) - (∑ i, y₁ i * e₂ i) * (∑ j, y₂ j * e₁ j) =
      ∑ j, y₂ j * ((∑ i, y₁ i * e₁ i) * e₂ j - (∑ i, y₁ i * e₂ i) * e₁ j) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Burn-In Forward-Backward Coupled Chernoff Escape Bound**:
Extends `forward_backward_coupled_escape_bound` to a burn-in / exterior-separation bad-event
decomposition `E` and `B_ext` inside a finite weighted space `(Ωs, w)`: if `S_G ω ≤ S_H ω` holds
on the post-burn-in active event `E \ B_ext`, then
`∑ ω ∈ E, w ω ≤ (∑ ω ∈ B_ext, w ω) + 2 * exp (-(1/16) * ρ_G * T_act)`. -/
theorem burn_in_forward_backward_coupled_escape_bound
    {Ω : Type*} [DecidableEq Ω] (Ωs E B_ext : Finset Ω) (w : Ω → ℝ)
    (S_G S_H : Ω → ℝ) (ρ_G ρ_H : ℝ) (T_act : ℕ)
    (hE_sub : E ⊆ Ωs) (hB_sub : B_ext ⊆ Ωs)
    (hw_nn : ∀ ω ∈ Ωs, 0 ≤ w ω)
    (hρG_pos : 0 < ρ_G) (hρG_le : ρ_G ≤ 1)
    (hρH_nn : 0 ≤ ρ_H) (hρH_le : ρ_H ≤ ρ_G / 16)
    (hcouple : ∀ ω ∈ E \ B_ext, S_G ω ≤ S_H ω)
    (hmgf_G : ∑ ω ∈ Ωs, w ω * Real.exp (-S_G ω) ≤ (1 - ρ_G + ρ_G * Real.exp (-1)) ^ T_act)
    (hmgf_H : ∑ ω ∈ Ωs, w ω * Real.exp ((1 / 2 : ℝ) * S_H ω) ≤
      (1 - ρ_H + ρ_H * Real.exp (1 / 2 : ℝ)) ^ T_act) :
    ∑ ω ∈ E, w ω ≤
      (∑ ω ∈ B_ext, w ω) + 2 * Real.exp (-(1 / 16 : ℝ) * ρ_G * (T_act : ℝ)) := by
  have hsplit : ∑ ω ∈ E, w ω = (∑ ω ∈ E ∩ B_ext, w ω) + ∑ ω ∈ E \ B_ext, w ω := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left : E ∩ B_ext ⊆ E)]
    have hdiff : E \ (E ∩ B_ext) = E \ B_ext := by
      ext ω
      simp
    rw [hdiff, add_comm]
  have hinter_le : ∑ ω ∈ E ∩ B_ext, w ω ≤ ∑ ω ∈ B_ext, w ω :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun ω hω _ => hw_nn ω (hB_sub hω)
  have hsdiff_sub : E \ B_ext ⊆ Ωs := Finset.sdiff_subset.trans hE_sub
  have hsdiff_eq : ∑ ω ∈ E \ B_ext, w ω = ∑ ω ∈ Ωs, if ω ∈ E \ B_ext then w ω else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsdiff_sub]
  have hsdiff_le :
      (∑ ω ∈ Ωs, if ω ∈ E \ B_ext then w ω else 0) ≤
        2 * Real.exp (-(1 / 16 : ℝ) * ρ_G * (T_act : ℝ)) :=
    forward_backward_coupled_escape_bound Ωs w (fun ω => ω ∈ E \ B_ext) S_G S_H ρ_G ρ_H T_act
      hw_nn hρG_pos hρG_le hρH_nn hρH_le (fun ω _ hω => hcouple ω hω) hmgf_G hmgf_H
  linarith

private lemma plucker_dominant_sq_to_tree_bound
    (q_F ρ_G c_depth c_err' C_err δ₀ ε_tree ε_T α C_total : ℝ) (m : ℕ)
    (hq_gt1 : (1 : ℝ) < q_F) (hρG : 0 < ρ_G) (hcd : 0 < c_depth) (hcerr' : 0 < c_err')
    (hCerr : 0 ≤ C_err) (hδ₀_pos : 0 < δ₀)
    (hεtree_le1 : ε_tree ≤ c_err' / 4)
    (hεtree_le2 : ε_tree ≤ ρ_G * c_depth / (128 * Real.log q_F))
    (hεT_eq : ε_T = (ε_tree / 2) * δ₀)
    (hα_eq : α = ε_T * Real.log q_F / 2) (hα_pos : 0 < α)
    (hCtot_ge1 : 2 * C_err / α + 1 ≤ C_total)
    (hCtot_ge2 : 4 * Real.exp ((1 / 32 : ℝ) * ρ_G) ≤ C_total)
    (hCtot_pos : 0 < C_total)
    (hm_ge : Nat.ceil ((Real.log C_total) / α) + 1 ≤ m)
    {s : ℝ}
    (hsq : s ^ 2 ≤ C_err * (m : ℝ) * q_F ^ (-(c_err' * δ₀) * (m : ℝ)) +
      2 * Real.exp (-(1 / 32 : ℝ) * ρ_G *
        (Nat.floor (c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ)) : ℝ))) :
    s ≤ q_F ^ (-ε_T * (m : ℝ)) := by
  have hq_pos : (0 : ℝ) < q_F := by linarith
  have hlog_pos : 0 < Real.log q_F := Real.log_pos hq_gt1
  have htarget_nn : 0 ≤ q_F ^ (-ε_T * (m : ℝ)) := Real.rpow_nonneg hq_pos.le _
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsq_bound : s ^ 2 ≤ (q_F ^ (-ε_T * (m : ℝ))) ^ 2 := by
    have hpow2 : (q_F ^ (-ε_T * (m : ℝ))) ^ 2 = q_F ^ (-2 * ε_T * (m : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
      congr 1; push_cast; ring
    rw [hpow2]
    have hlog_ge : Real.log C_total ≤ α * (m : ℝ) := by
      have hceil : (Real.log C_total) / α ≤ (m : ℝ) := by
        have h1 : Nat.ceil ((Real.log C_total) / α) ≤ m := le_trans (by omega) hm_ge
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
      have hmul := (div_le_iff₀ hα_pos).mp hceil
      linarith
    have hCtot_le_half : C_total ≤ Real.exp (α * (m : ℝ)) := by
      rw [← Real.exp_log hCtot_pos]
      exact Real.exp_le_exp.mpr hlog_ge
    have hexp_sq :
        Real.exp (α * (m : ℝ)) * Real.exp (α * (m : ℝ)) = q_F ^ (ε_T * (m : ℝ)) := by
      rw [← Real.exp_add, Real.rpow_def_of_pos hq_pos, hα_eq]
      congr 1; ring
    have hCtot_le : C_total ≤ q_F ^ (ε_T * (m : ℝ)) := by
      have h1 : (1 : ℝ) ≤ Real.exp (α * (m : ℝ)) := Real.one_le_exp (by positivity)
      calc C_total ≤ Real.exp (α * (m : ℝ)) := hCtot_le_half
        _ = Real.exp (α * (m : ℝ)) * 1 := (mul_one _).symm
        _ ≤ Real.exp (α * (m : ℝ)) * Real.exp (α * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = q_F ^ (ε_T * (m : ℝ)) := hexp_sq
    have hεT_le_cerr : 3 * ε_T ≤ c_err' * δ₀ := by
      rw [hεT_eq]
      nlinarith
    have hterm1 :
        C_err * (m : ℝ) * q_F ^ (-(c_err' * δ₀) * (m : ℝ)) ≤
          (1 / 2 : ℝ) * q_F ^ (-2 * ε_T * (m : ℝ)) := by
      have h2Cerr_m : 2 * C_err * (m : ℝ) ≤ q_F ^ (ε_T * (m : ℝ)) := by
        have h1 : α * (m : ℝ) ≤ Real.exp (α * (m : ℝ)) := by
          linarith [Real.add_one_le_exp (α * (m : ℝ))]
        have h2 : 2 * C_err / α ≤ C_total := by linarith
        calc 2 * C_err * (m : ℝ)
            = (2 * C_err / α) * (α * (m : ℝ)) := by
              rw [← mul_assoc, div_mul_cancel₀ _ hα_pos.ne']
          _ ≤ (2 * C_err / α) * Real.exp (α * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ C_total * Real.exp (α * (m : ℝ)) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ ≤ Real.exp (α * (m : ℝ)) * Real.exp (α * (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hCtot_le_half (Real.exp_pos _).le
          _ = q_F ^ (ε_T * (m : ℝ)) := hexp_sq
      have hpow_le : q_F ^ (-(c_err' * δ₀) * (m : ℝ)) ≤ q_F ^ (-3 * ε_T * (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by nlinarith)
      calc C_err * (m : ℝ) * q_F ^ (-(c_err' * δ₀) * (m : ℝ))
          ≤ C_err * (m : ℝ) * q_F ^ (-3 * ε_T * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (1 / 2 : ℝ) * ((2 * C_err * (m : ℝ)) * q_F ^ (-3 * ε_T * (m : ℝ))) := by ring
        _ ≤ (1 / 2 : ℝ) * (q_F ^ (ε_T * (m : ℝ)) * q_F ^ (-3 * ε_T * (m : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right h2Cerr_m (Real.rpow_nonneg hq_pos.le _)
        _ = (1 / 2 : ℝ) * q_F ^ (-2 * ε_T * (m : ℝ)) := by
            rw [← Real.rpow_add hq_pos]
            congr 2; ring
    have hterm2 :
        2 * Real.exp (-(1 / 32 : ℝ) * ρ_G *
            (Nat.floor (c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ)) : ℝ)) ≤
          (1 / 2 : ℝ) * q_F ^ (-2 * ε_T * (m : ℝ)) := by
      have hL_ge : δ₀ * (m : ℝ) ≤ (Nat.ceil (δ₀ * (m : ℝ)) : ℝ) := Nat.le_ceil _
      have hfl_ge :
          c_depth * (δ₀ * (m : ℝ)) - 1 ≤
            (Nat.floor (c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ)) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ))
        have hmul : c_depth * (δ₀ * (m : ℝ)) ≤ c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ) :=
          mul_le_mul_of_nonneg_left hL_ge hcd.le
        linarith
      have hrate_ge : 3 * ε_T * Real.log q_F ≤ (1 / 32 : ℝ) * ρ_G * c_depth * δ₀ := by
        have h2 : ε_tree * Real.log q_F ≤ ρ_G * c_depth / 128 := by
          have := mul_le_mul_of_nonneg_right hεtree_le2 hlog_pos.le
          have hne : (128 : ℝ) * Real.log q_F ≠ 0 := by positivity
          calc ε_tree * Real.log q_F
              ≤ (ρ_G * c_depth / (128 * Real.log q_F)) * Real.log q_F := this
            _ = ρ_G * c_depth / 128 := by field_simp
        have hrc_nn : 0 ≤ ρ_G * c_depth := by positivity
        have h3 : (3 / 2 : ℝ) * (ε_tree * Real.log q_F) ≤ (1 / 32 : ℝ) * ρ_G * c_depth := by
          linarith
        have h4 := mul_le_mul_of_nonneg_right h3 hδ₀_pos.le
        rw [hεT_eq]
        linarith
      have h4exp : 4 * Real.exp ((1 / 32 : ℝ) * ρ_G) ≤ q_F ^ (ε_T * (m : ℝ)) :=
        hCtot_ge2.trans hCtot_le
      have hexp_le :
          Real.exp (-(1 / 32 : ℝ) * ρ_G *
              (Nat.floor (c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ)) : ℝ)) ≤
            Real.exp ((1 / 32 : ℝ) * ρ_G) * q_F ^ (-3 * ε_T * (m : ℝ)) := by
        rw [Real.rpow_def_of_pos hq_pos, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : -(1 / 32 : ℝ) * ρ_G *
            (Nat.floor (c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ)) : ℝ) ≤
            (1 / 32 : ℝ) * ρ_G - (1 / 32 : ℝ) * ρ_G * c_depth * δ₀ * (m : ℝ) := by
          nlinarith
        nlinarith
      calc 2 * Real.exp (-(1 / 32 : ℝ) * ρ_G *
              (Nat.floor (c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ)) : ℝ))
          ≤ 2 * (Real.exp ((1 / 32 : ℝ) * ρ_G) * q_F ^ (-3 * ε_T * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        _ = (1 / 2 : ℝ) * ((4 * Real.exp ((1 / 32 : ℝ) * ρ_G)) * q_F ^ (-3 * ε_T * (m : ℝ))) := by
            ring
        _ ≤ (1 / 2 : ℝ) * (q_F ^ (ε_T * (m : ℝ)) * q_F ^ (-3 * ε_T * (m : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right h4exp (Real.rpow_nonneg hq_pos.le _)
        _ = (1 / 2 : ℝ) * q_F ^ (-2 * ε_T * (m : ℝ)) := by
            rw [← Real.rpow_add hq_pos]
            congr 2; ring
    linarith
  nlinarith

/-- **Theorem 3(b) Abstract Plücker-Dominant Burn-In Cartan-Block Decay Bridge**:
Abstract machine-checked multilinear bridge extending `theorem3_cauchy_schwarz_coupled_cartan_decay`
to receive the burn-in squared coupled-escape bound proved in prose by Lemma 4.2 + Proposition 4.3
(PD1)/(PD2):
`(∑ b ∈ B, σ j b)^2 ≤ C_err * m * |F|^(-(c_err' * δ₀) * m) + 2 * exp (-(1/32) * ρ_G * ⌊c_depth * L⌋)`
(where `c_err' > 0` depends solely on `(Γ₀, p)`, keeping `ε_tree := min (c_err' / 4) (...)` strictly
independent of `δ₀`, the linear prefactor `(m : ℝ)` arises from the union bound over active steps
`t ∈ [t_burn, T]`, and `-(1/32) * ρ_G` is the post-burn-in active Chernoff exponent), converting it
directly into `‖⋯‖ ≤ |F|^(-δ_ml * m)` via `theorem3_alternating_cartan_decay`. -/
theorem theorem3_plucker_dominant_cartan_decay :
    ∃ (c₁ c₂ c₃ c₀ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₀ ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
        [CharP F p] [Algebra (ZMod p) F] (κ' ρ_G c_depth c_err' C_err : ℝ),
        0 < κ' → κ' < 1 → 0 < ρ_G → 0 < c_depth → 0 < c_err' → 0 ≤ C_err →
        let f : ℕ := Module.finrank (ZMod p) F
        let η : ℝ := κ' / 3
        let δ₀ : ℝ := cartanTreeDepthFrac f κ'
        let ε_tree : ℝ := min (c_err' / 4) (ρ_G * c_depth / (128 * Real.log (Fintype.card F : ℝ)))
        let ε_T : ℝ := cartanTreeMassExp f κ' ε_tree
        let ε_flat : ℝ :=
          min (c₁ * κ' * κ' * η ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3))
            (min (c₂ * κ' ^ 3 * η / (f : ℝ)) (c₃ * ε_T))
        let ε₀ : ℝ :=
          min (c₀ * min (κ' * η / (p : ℝ) ^ 3) (min (κ' ^ 2 * δ₀) ε_T)) (κ' / 6)
        let k : ℕ := Nat.ceil ((1 - κ' / 3) / ε_flat)
        let δ_ml : ℝ := κ' / (2 : ℝ) ^ (k + 2)
        ∃ m₀ : ℕ, ∀ (m d : ℕ) (hm : 0 < m), m₀ ≤ m → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
          ∀ (u v : Fin (k + 1) → Fin d → TruncPoly F m)
            (ξ x : Fin d → TruncPoly F m)
            {Ω₀ Ω₁ : Type*} {Ω_mid : Fin k → Type*}
            (w₀ : Ω₀ → ℝ) (w_mid : ∀ i : Fin k, Ω_mid i → ℝ) (w₁ : Ω₁ → ℝ)
            (S₀ : Finset Ω₀) (S_mid : ∀ i : Fin k, Finset (Ω_mid i)) (S₁ : Finset Ω₁)
            (X₀ : Ω₀ → Matrix (Fin d) (Fin d) (TruncPoly F m))
            (X_mid : ∀ i : Fin k, Ω_mid i → Matrix (Fin d) (Fin d) (TruncPoly F m))
            (X₁ : Ω₁ → Matrix (Fin d) (Fin d) (TruncPoly F m))
            (g : ∀ i : Fin k, Ω_mid i → (TruncPoly F m)ˣ),
            (∀ (i : Fin k) (ω : Ω_mid i), ω ∈ S_mid i →
              dotProduct (v i.castSucc) (X_mid i ω *ᵥ u i.succ) = (g i ω).val) →
            let μ₀ := restrictedPushforward w₀ S₀ (fun ω₀ => dotProduct ξ (X₀ ω₀ *ᵥ u 0))
            let σ := fun i => restrictedPushforward (w_mid i) (S_mid i) (g i)
            let μ₁ := restrictedPushforward w₁ S₁
              (fun ω₁ => dotProduct (v (Fin.last k)) (X₁ ω₁ *ᵥ x))
            (∀ a, 0 ≤ μ₀ a) → (∑ a, μ₀ a ≤ 1) →
            (∀ y, 0 ≤ μ₁ y) → (∑ y, μ₁ y ≤ 1) →
            (∀ j b, 0 ≤ σ j b) → (∀ j, ∑ b, σ j b ≤ 1) →
            (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : TruncPoly F r,
                pushProj hr μ₀ y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : TruncPoly F r,
                pushProj hr μ₁ y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (j : Fin k) (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : (TruncPoly F r)ˣ,
                pushProjUnit hr (σ j) y ≤ (Fintype.card F : ℝ) ^ (-κ' * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (j : Fin k) (d₀ : ℕ) (E : Subfield F) (γ : Fˣ),
              isAdmissibleTreeParam d₀ E →
              ∀ B : Finset (TruncPoly F m)ˣ,
                isQuotientTwistedTree d₀ E γ (Nat.ceil (δ₀ * (m : ℝ))) B →
                (∑ b ∈ B, σ j b) ^ 2 ≤
                  C_err * (m : ℝ) * (Fintype.card F : ℝ) ^ (-(c_err' * δ₀) * (m : ℝ)) +
                  2 * Real.exp (-(1 / 32 : ℝ) * ρ_G *
                    (Nat.floor (c_depth * (Nat.ceil (δ₀ * (m : ℝ)) : ℝ)) : ℝ))) →
            ∀ ξ_eff : (TruncPoly F m)ˣ,
              ‖∑ ω₀ ∈ S₀, ∑ ω₁ ∈ S₁, ∑ ω_mid ∈ Fintype.piFinset S_mid,
                  ((w₀ ω₀ : ℂ) * (w₁ ω₁ : ℂ) * ∏ i : Fin k, (w_mid i (ω_mid i) : ℂ)) *
                    residueChar F m hm
                      (ξ_eff.val * dotProduct ξ
                        (alternatingCartanProd
                          (assembleEvenBlocks (X₀ ω₀) (fun i => X_mid i (ω_mid i)) (X₁ ω₁))
                          u v *ᵥ x))‖ ≤
                (Fintype.card F : ℝ) ^ (-δ_ml * (m : ℝ)) := by
  obtain ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, hthm3⟩ := theorem3_alternating_cartan_decay
  refine ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, ?_⟩
  intro p hp F _ _ _ _ _ κ' ρ_G c_depth c_err' C_err hκ'_pos hκ'_lt1 hρG hcd hcerr hCerr
    f η δ₀ ε_tree ε_T ε_flat ε₀ k δ_ml
  have hcard_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    exact_mod_cast h1
  have hlogF_pos : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hcard_gt1
  have hεtree_pos : 0 < ε_tree := by
    dsimp only [ε_tree]
    exact lt_min (by positivity) (by positivity)
  have hdag := acyclic_param_dag_pos p F hκ'_pos hκ'_lt1 hεtree_pos
  have hδ₀_pos : 0 < δ₀ := hdag.1
  have hεT_pos : 0 < ε_T := hdag.2.2
  obtain ⟨m₁, hm₁⟩ := hthm3 p F κ' ε_tree hκ'_pos hκ'_lt1 hεtree_pos
  let α : ℝ := ε_T * Real.log (Fintype.card F : ℝ) / 2
  have hα_pos : 0 < α := by positivity
  let C_total : ℝ := max (2 * C_err / α + 1) (4 * Real.exp ((1 / 32 : ℝ) * ρ_G))
  have hCtot_pos : 0 < C_total := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let m₂ : ℕ := Nat.ceil ((Real.log C_total) / α) + 1
  let m₀ : ℕ := max m₁ m₂
  refine ⟨m₀, ?_⟩
  intro m d hm hm_ge ε hε_pos hε_le u v ξ x Ω₀ Ω₁ Ω_mid w₀ w_mid w₁ S₀ S_mid S₁
    X₀ X_mid X₁ g hg μ₀ σ μ₁ hμ₀_nn hμ₀_sum hμ₁_nn hμ₁_sum hσ_nn hσ_sum
    hμ₀_f hμ₁_f hσ_f hsq ξ_eff
  have hm_m1 : m₁ ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm_m2 : m₂ ≤ m := le_trans (le_max_right _ _) hm_ge
  refine hm₁ m d hm hm_m1 ε hε_pos hε_le u v ξ x w₀ w_mid w₁ S₀ S_mid S₁
    X₀ X_mid X₁ g hg hμ₀_nn hμ₀_sum hμ₁_nn hμ₁_sum hσ_nn hσ_sum hμ₀_f hμ₁_f hσ_f ?_ ξ_eff
  intro j d₀ E γ hadm B hQ
  exact plucker_dominant_sq_to_tree_bound (Fintype.card F : ℝ) ρ_G c_depth c_err' C_err
    δ₀ ε_tree ε_T α C_total m hcard_gt1 hρG hcd hcerr hCerr hδ₀_pos
    (min_le_left _ _) (min_le_right _ _) rfl rfl hα_pos
    (le_max_left _ _) (le_max_right _ _) hCtot_pos hm_m2
    (hsq j d₀ E γ hadm B hQ)

end PluckerDominantReducibleWedge2

end CharpSelfAffine
