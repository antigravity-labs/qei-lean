/-
Line 17-EXT — milestone E1a: central charge c = K realised by K free bosons in the box, 1+1.
Design: DISENO-EXT.md (§E1, EX6, EX13).  Builds on QEI_M3 (and through it M1, Fourier, M2).
Compile ALONE, after QEI_M3:  ./compila.sh QEI_CFT.lean

What is PROVED here (no `sorry`, no new `axiom`/`opaque`/`native_decide`), with NO physical
hypothesis (only `CCRModes`, `State`, L > 0, g real Schwartz):
* K independent copies of the box field with BLOCK-DIAGONAL amplitudes (`multiP`, `multiNu`):
  `energy_multi_eq_sum` / `boxEnergyK_eq_sum` — the smeared energy of the K-boson field is the SUM
  of the K one-boson energies, each computed in the restriction of the CCR family to its block
  (so the encoding measures Σ_j T^(j), not the field Σ_j φ_j: finding X7 of DISENO-EXT.md);
  `multi_cnumber` — the c-number is K times the one-boson c-number.
* **`qei_box_1p1_K`**: ∫ g² ⟨Σ_j :T₀₀^(j):⟩ ≥ −K[(1/4π)∫|g′|² + (2π/L)∫₀^∞ u|𝓕g|²], for every
  N, every CCR realisation of the K·2N modes and every state.
* The right-moving (null, T_uu = T_R) component: `chiralP` = (X_t − X_x)/√2, DEFINED from the
  base amplitudes `boxP` (which are PROVED to be the derivatives of the modes,
  `boxMode_hasDerivAt_t/x`); it vanishes on left movers and has weight ω/(2L) on right movers
  (`chiralP_left`, `chiralP_right`, `chiralP_weight`); its c-number is boxC/2.
  **`qei_null_box_1p1_K`**: ∫ g² ⟨Σ_j :T_uu^(j):⟩ ≥ −K[(1/8π)∫|g′|² + (π/L)∫₀^∞ u|𝓕g|²].
  (`chiralP` has the same formula as `nullP` of DISENO-EXT.md §E2; it is named differently so
  that this file does not depend on QEI_Null.)
* Witnesses with NEGATIVE energy (non-vacuity with content): one boson squeezed in the mode
  n = +1, the other K−1 in the vacuum: `boxEnergyK_sqz`, `nullEnergyK_sqz` (both = `sqzEnergy`
  of QEI_M3, < 0), `exists_boxK_state_neg`, `exists_nullK_state_neg`.
* `fh_const_fourier`, `fe_chiral_const_fourier`: the constants in Mathlib's Fourier convention
  (EX13): (1/12π)∫|g′|² = (π/3)∫ξ²|𝓕g|², (1/8π)∫|g′|² = (π/2)∫ξ²|𝓕g|².

Scope (audit-ext r1, H4): E1a does NOT touch the Virasoro algebra.  It is the Fewster–Eveson-type
box bound of the base multiplied by K, for K independent bosons; «c = K» is a cited label, not a
theorem.  Nothing about fermions (Majorana, c = 1/2) or other CFTs is in this file.
What is NOT here: that K bosons form a CFT of central charge c = K (Sugawara construction:
cited, Kytölä arXiv:2510.21741; numerically F3/F4 of comprobaciones/ext_cft_fh.py); the optimal
constant c/12π in the box (only the Fewster–Eveson-type constants K/4π, K/8π plus the O(1/L)
box correction are proved here; the FH constant is in QEI_Schwarz, conditional).
-/
import QEI_M3

open MeasureTheory Set ComplexConjugate FourierTransform SchwartzMap Filter Topology
open scoped Real ComplexOrder

noncomputable section

namespace QEI

/-! ## 1. K independent copies: block-diagonal amplitudes -/

section Multi

variable {ι Q : Type*}

/-- **K independent bosons**: components `Q' = Fin K × Q`, modes `ι' = Fin K × ι`, and
`p'_{(j,q),(j',k)} = δ_{jj'} p_{q,k}` (BLOCK-DIAGONAL), so that `Σ_{Q'} :X_{Q'}²: = Σ_j T^(j)`.
NOT `p'_{q,(j,k)} = p_{q,k}` (that measures `:(Σ_j X_j)²:`, with cross terms; X7). -/
def multiP (K : ℕ) (p : Q → ι → ℂ) : Fin K × Q → Fin K × ι → ℂ :=
  fun bq bk => if bq.1 = bk.1 then p bq.2 bk.2 else 0

/-- Frequencies of the K copies: the same in each block. -/
def multiNu (K : ℕ) (ν : ι → ℝ) : Fin K × ι → ℝ := fun bk => ν bk.2

theorem amp_multiP (K : ℕ) (p : Q → ι → ℂ) (b b' : Fin K) (q : Q) (j : ι) (s : Bool) :
    amp (multiP K p (b, q)) s (b', j) = if b = b' then amp (p q) s j else 0 := by
  cases s <;> by_cases h : b = b' <;> simp [amp, multiP, h]

theorem frq_multiNu (K : ℕ) (ν : ι → ℝ) (b : Fin K) (j : ι) (s : Bool) :
    frq (multiNu K ν) s (b, j) = frq ν s j := by
  cases s <;> rfl

/-- Collapsing the block sums: only the block `b` of the component `(b, q)` survives. -/
theorem sum_multi_collapse [Fintype ι] (K : ℕ) (p : Q → ι → ℂ) (b : Fin K) (q : Q)
    (X : Fin K × ι → Fin K × ι → Bool → Bool → ℂ) :
    ∑ bj : Fin K × ι, ∑ bk : Fin K × ι, ∑ s₁ : Bool, ∑ s₂ : Bool,
        amp (multiP K p (b, q)) s₁ bj * (amp (multiP K p (b, q)) s₂ bk * X bj bk s₁ s₂)
      = ∑ j, ∑ k, ∑ s₁ : Bool, ∑ s₂ : Bool,
          amp (p q) s₁ j * (amp (p q) s₂ k * X (b, j) (b, k) s₁ s₂) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s₁ _ =>
        Finset.sum_congr rfl fun s₂ _ => ?_
      simp [amp_multiP]
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun s₁ _ =>
        Finset.sum_eq_zero fun s₂ _ => ?_
      simp [amp_multiP, Ne.symm hb']
    · simp
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun bk _ =>
      Finset.sum_eq_zero fun s₁ _ => Finset.sum_eq_zero fun s₂ _ => ?_
    simp [amp_multiP, Ne.symm hb']
  · simp

/-- **Additivity** (the encoding is right, X7): the smeared energy of K copies with block-diagonal
amplitudes is the sum over blocks of the one-copy energies, each in the restriction of the CCR
family to its block.  For ANY linear state. -/
theorem energy_multi_eq_sum {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Fintype ι]
    [DecidableEq ι] [Fintype Q] (K : ℕ) (M : CCRModes (Fin K × ι) A) (S : State A)
    (g : 𝓢(ℝ, ℂ)) (p : Q → ι → ℂ) (ν : ι → ℝ) :
    energy M S g (multiP K p) (multiNu K ν)
      = ∑ b, energy (M.restrict (Prod.mk b) (Prod.mk_right_injective b)) S g p ν := by
  rw [energy_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [energy_eq_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [mul_assoc]
  rw [sum_multi_collapse]
  simp only [frq_multiNu, twoPt_restrict]

/-- The c-number of K copies is K times the one-copy c-number. -/
theorem multi_cnumber [Fintype ι] [Fintype Q] (K : ℕ) (g : 𝓢(ℝ, ℂ)) (p : Q → ι → ℂ)
    (ν : ι → ℝ) (ξ : ℝ) :
    ∑ bq, ∑ bk, ‖(smearForm g (multiP K p) (multiNu K ν) bq ξ).y bk‖ ^ 2
      = (K : ℝ) * ∑ q, ∑ k, ‖(smearForm g p ν q ξ).y k‖ ^ 2 := by
  have h : ∀ (b : Fin K) (q : Q), ∑ bk, ‖(smearForm g (multiP K p) (multiNu K ν) (b, q) ξ).y bk‖ ^ 2
      = ∑ k, ‖(smearForm g p ν q ξ).y k‖ ^ 2 := by
    intro b q
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simp [smearForm, multiP, multiNu]
    · intro b' _ hb'
      exact Finset.sum_eq_zero fun k _ => by simp [smearForm, multiP, Ne.symm hb']
    · simp
  rw [Fintype.sum_prod_type]
  simp only [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Multi

/-! ## 2. K bosons in the box: the QEI for T₀₀ -/

/-- `∫ g(t)² ⟨Σ_j :T₀₀^(j)(t, 0):⟩ dt` for K independent box bosons (modes `n = ±1, …, ±N` each),
any CCR realisation `M` of the `K·2N` modes and any state `S`. -/
def boxEnergyK {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (L : ℝ) (N K : ℕ)
    (M : CCRModes (Fin K × BoxMode N) A) (S : State A) (g : 𝓢(ℝ, ℂ)) : ℂ :=
  energy M S g (multiP K (boxP L : Bool → BoxMode N → ℂ)) (multiNu K (boxNu L))

/-- `boxEnergyK` is the sum of the K one-boson `boxEnergy`s (each block restricted). -/
theorem boxEnergyK_eq_sum {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (L : ℝ) (N K : ℕ)
    (M : CCRModes (Fin K × BoxMode N) A) (S : State A) (g : 𝓢(ℝ, ℂ)) :
    boxEnergyK L N K M S g
      = ∑ b, boxEnergy L N (M.restrict (Prod.mk b) (Prod.mk_right_injective b)) S g :=
  energy_multi_eq_sum K M S g _ _

/-- **QEI for K bosons in the box, 1+1 — no physical hypothesis**: for every `N`, `K`, every
CCR realisation and every state, `∫ g² ⟨Σ_j :T₀₀^(j):⟩` is real and
`≥ −K[(1/4π)∫|g′|² + (2π/L)∫₀^∞ u|𝓕g(u)|²]`.  Fewster–Eveson type, times K = c. -/
theorem qei_box_1p1_K {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L) (N K : ℕ)
    (M : CCRModes (Fin K × BoxMode N) A) (S : State A) :
    -((K : ℝ) * ((1 / (4 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (2 * π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2))
      ≤ (boxEnergyK L N K M S g).re ∧ (boxEnergyK L N K M S g).im = 0 := by
  obtain ⟨h1, h2⟩ := qei_modes M S g hg (multiP K (boxP L : Bool → BoxMode N → ℂ))
    (multiNu K (boxNu L))
  simp only [multi_cnumber, box_cnumber_eq hL N g hg] at h1
  rw [integral_const_mul] at h1
  refine ⟨le_trans ?_ h1, h2⟩
  have hb := (box_cnumber_le g hg hL N).2
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith [mul_le_mul_of_nonneg_left hb hK]

/-! ## 3. The right-moving (null) component T_uu = T_R -/

/-- Amplitude of `X_u := (X_t − X_x)/√2 = ∂_uφ` at `x = 0` (`u = t − x`, `∂_u = ½(∂_t − ∂_x)`;
with the base normalisation `X_t = ∂_tφ/√2`, `X_x = ∂_xφ/√2`, PROVED pointwise by
`boxMode_hasDerivAt_u` in QEI_Null.lean; audit-ext r1, H7 fixed the former «∂_uφ/√2»):
DEFINED from `boxP`, hence it IS the u-derivative of the modes (`boxMode_hasDerivAt_t/x`).
Same formula as `nullP` in DISENO-EXT.md §E2 (FFK's T₋₋ with x^± = t ± x). -/
def chiralP (L : ℝ) {N : ℕ} (_ : Unit) (i : BoxMode N) : ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ) * (boxP L false i - boxP L true i)

/-- Left movers (`n < 0`) do not contribute to T_uu. -/
theorem chiralP_left (L : ℝ) {N : ℕ} (u : Unit) (i : BoxMode N) (h : i.2 = true) :
    chiralP L u i = 0 := by
  simp [chiralP, boxP, boxK, h]

/-- Right movers: `chiralP = −i ω (2Lω)^{−1/2}`. -/
theorem chiralP_right (L : ℝ) {N : ℕ} (u : Unit) (i : BoxMode N) (h : i.2 = false) :
    chiralP L u i
      = -(Complex.I * (boxOmega L i : ℂ) * ((Real.sqrt (2 * L * boxOmega L i))⁻¹ : ℝ)) := by
  simp only [chiralP, boxP, boxK, h, Bool.false_eq_true, ↓reduceIte, one_mul]
  have ht : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    norm_num
  linear_combination (-2 * Complex.I * (boxOmega L i : ℂ) *
    (((Real.sqrt (2 * L * boxOmega L i))⁻¹ : ℝ) : ℂ)) * ht

/-- Weight of the null component: `|p_u|² = ω/(2L) = π|n|/L²` on right movers, 0 on left movers
(half of `box_weight`). -/
theorem chiralP_weight {L : ℝ} (hL : 0 < L) {N : ℕ} (u : Unit) (i : BoxMode N) :
    ‖chiralP L u i‖ ^ 2 = if i.2 then 0 else π * ((i.1 : ℝ) + 1) / L ^ 2 := by
  obtain ⟨m, s⟩ := i
  cases s
  · have hω := boxOmega_pos hL (N := N) (m, false)
    rw [chiralP_right L u _ rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, norm_neg, norm_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, one_mul, mul_pow, sq_abs]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    unfold boxOmega
    field_simp
  · rw [chiralP_left L u _ rfl]
    simp

/-- The null c-number is half the box c-number: `Σ_k |y_k|² = boxC/2`. -/
theorem chiral_cnumber_eq {L : ℝ} (hL : 0 < L) (N : ℕ) (g : 𝓢(ℝ, ℂ))
    (hg : ∀ t, conj (g t) = g t) (ξ : ℝ) :
    ∑ q, ∑ k, ‖(smearForm g (chiralP L : Unit → BoxMode N → ℂ) (boxNu L) q ξ).y k‖ ^ 2
      = boxC g L N ξ / 2 := by
  rw [smearForm_cnumber g hg, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, chiralP_weight hL, Fintype.sum_bool, boxNu, ↓reduceIte,
    Bool.false_eq_true, zero_mul]
  rw [boxC, ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- `∫ g(t)² ⟨Σ_j :T_uu^(j)(t, 0):⟩ dt` (right movers) for K box bosons. -/
def nullEnergyK {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (L : ℝ) (N K : ℕ)
    (M : CCRModes (Fin K × BoxMode N) A) (S : State A) (g : 𝓢(ℝ, ℂ)) : ℂ :=
  energy M S g (multiP K (chiralP L : Unit → BoxMode N → ℂ)) (multiNu K (boxNu L))

theorem nullEnergyK_eq_sum {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (L : ℝ) (N K : ℕ)
    (M : CCRModes (Fin K × BoxMode N) A) (S : State A) (g : 𝓢(ℝ, ℂ)) :
    nullEnergyK L N K M S g
      = ∑ b, energy (M.restrict (Prod.mk b) (Prod.mk_right_injective b)) S g
          (chiralP L : Unit → BoxMode N → ℂ) (boxNu L) :=
  energy_multi_eq_sum K M S g _ _

/-- **Null QEI for K bosons in the box, 1+1 — no physical hypothesis**: for every `N`, `K`,
every CCR realisation and every state (left movers arbitrary),
`∫ g² ⟨Σ_j :T_uu^(j):⟩ ≥ −K[(1/8π)∫|g′|² + (π/L)∫₀^∞ u|𝓕g(u)|²]`, real. -/
theorem qei_null_box_1p1_K {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L) (N K : ℕ)
    (M : CCRModes (Fin K × BoxMode N) A) (S : State A) :
    -((K : ℝ) * ((1 / (8 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2))
      ≤ (nullEnergyK L N K M S g).re ∧ (nullEnergyK L N K M S g).im = 0 := by
  obtain ⟨h1, h2⟩ := qei_modes M S g hg (multiP K (chiralP L : Unit → BoxMode N → ℂ))
    (multiNu K (boxNu L))
  simp only [multi_cnumber, chiral_cnumber_eq hL N g hg] at h1
  rw [integral_const_mul, integral_div] at h1
  refine ⟨le_trans ?_ h1, h2⟩
  have hb := (box_cnumber_le g hg hL N).2
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have e : (K : ℝ) * ((1 / (8 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
      = (K : ℝ) / 2 * ((1 / (4 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (2 * π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2) := by
    field_simp
    ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hb hK]

/-! ## 4. Witnesses: one boson squeezed, the others in the vacuum (E < 0) -/

section Witness

variable {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q]

theorem energy_eq_zero_of_twoPt {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (M : CCRModes ι A) (S : State A) (g : 𝓢(ℝ, ℂ)) (p : Q → ι → ℂ) (ν : ι → ℝ)
    (h : ∀ j k s₁ s₂, twoPt M S j k s₁ s₂ = 0) : energy M S g p ν = 0 := by
  rw [energy_eq_sum]
  simp [h]

/-- The squeezed state of the Fock model, restricted along an embedding `e`: the energy collapses
onto the squeezed mode `k₀` (generic version of the first step of `box_energy_sqz_eq`). -/
theorem energy_sqz_single {κ : Type*} [DecidableEq κ] (e : ι → κ) (he : Function.Injective e)
    (k₀ : ι) (c : ℂ) (g : 𝓢(ℝ, ℂ)) (p : Q → ι → ℂ) (ν : ι → ℝ) :
    energy ((Fock.fockModes κ).restrict e he) (Fock.sqzState (e k₀) c) g p ν
      = ∑ q, ∑ s₁ : Bool, ∑ s₂ : Bool, amp (p q) s₁ k₀ * amp (p q) s₂ k₀ *
          𝓕 (fun t => g t ^ 2) (-(frq ν s₁ k₀ + frq ν s₂ k₀)) *
          ((((1 + 2 * ‖c‖ ^ 2)⁻¹ : ℝ) : ℂ) * Fock.sqzDiag c s₁ s₂) := by
  have hoff : ∀ j l, ¬ (j = k₀ ∧ l = k₀) → ∀ s₁ s₂,
      twoPt ((Fock.fockModes κ).restrict e he) (Fock.sqzState (e k₀) c) j l s₁ s₂ = 0 := by
    intro j l hjl s₁ s₂
    have hjl' : ¬ (e j = e k₀ ∧ e l = e k₀) := fun h => hjl ⟨he h.1, he h.2⟩
    rw [twoPt_restrict, Fock.twoPt_sqzState, Fock.sqz_pair_offdiag (e k₀) c hjl', mul_zero]
  rw [energy_eq_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single k₀ (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  · rw [Finset.sum_eq_single k₀ (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ _) h)]
    · refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
      rw [twoPt_restrict, Fock.twoPt_sqzState, Fock.sqz_pair_diag]
    · exact Finset.sum_eq_zero fun s₁ _ => Finset.sum_eq_zero fun s₂ _ => by
        rw [hoff k₀ l (fun h => hl h.2), mul_zero]
  · exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun s₁ _ =>
      Finset.sum_eq_zero fun s₂ _ => by rw [hoff j l (fun h => hj h.1), mul_zero]

/-- K copies, one squeezed mode `(b₀, k₀)`: only the block `b₀` contributes. -/
theorem energy_multi_sqz (K : ℕ) (p : Q → ι → ℂ) (ν : ι → ℝ) (g : 𝓢(ℝ, ℂ)) (b₀ : Fin K)
    (k₀ : ι) (c : ℂ) :
    energy (Fock.fockModes (Fin K × ι)) (Fock.sqzState (b₀, k₀) c) g (multiP K p) (multiNu K ν)
      = energy ((Fock.fockModes (Fin K × ι)).restrict (Prod.mk b₀) (Prod.mk_right_injective b₀))
          (Fock.sqzState (b₀, k₀) c) g p ν := by
  rw [energy_multi_eq_sum, Finset.sum_eq_single b₀]
  · intro b _ hb
    apply energy_eq_zero_of_twoPt
    intro j k s₁ s₂
    rw [twoPt_restrict, Fock.twoPt_sqzState,
      Fock.sqz_pair_offdiag (b₀, k₀) c (fun h => hb (congrArg Prod.fst h.1)), mul_zero]
  · simp

end Witness

/-- **K bosons, one squeezed**: the squeezed state of the mode `n = +1` of the boson `b₀`, the
other bosons in the vacuum, has `boxEnergyK = sqzEnergy g L c` (QEI_M3), for every `c`. -/
theorem boxEnergyK_sqz (g : 𝓢(ℝ, ℂ)) (L : ℝ) {N K : ℕ} (hN : 0 < N) (b₀ : Fin K) (c : ℂ) :
    boxEnergyK L N K (Fock.fockModes (Fin K × BoxMode N))
      (Fock.sqzState (b₀, ((⟨0, hN⟩ : Fin N), false)) c) g = sqzEnergy g L c := by
  unfold boxEnergyK
  rw [energy_multi_sqz]
  exact box_energy_sqz_eq g hN (Prod.mk b₀) (Prod.mk_right_injective b₀) c

/-- The null energy of the squeezed state of the right-moving mode `n = +1` equals the T₀₀ energy
`sqzEnergy` (the mode is a pure right mover: its T_vv part vanishes). -/
theorem null_energy_sqz_single (g : 𝓢(ℝ, ℂ)) (L : ℝ) {N : ℕ} (hN : 0 < N)
    {κ : Type*} [DecidableEq κ] (e : BoxMode N → κ) (he : Function.Injective e) (c : ℂ) :
    energy ((Fock.fockModes κ).restrict e he) (Fock.sqzState (e ((⟨0, hN⟩ : Fin N), false)) c) g
      (chiralP L : Unit → BoxMode N → ℂ) (boxNu L) = sqzEnergy g L c := by
  set k₀ : BoxMode N := ((⟨0, hN⟩ : Fin N), false) with hk₀
  rw [energy_sqz_single]
  have hν : boxNu L k₀ = 1 / L := by simp [hk₀, boxNu]
  have hω : boxOmega L k₀ = 2 * π / L := by simp [hk₀, boxOmega]
  set Q' : ℝ := boxOmega L k₀ * (Real.sqrt (2 * L * boxOmega L k₀))⁻¹ with hQ'
  have hchi : chiralP L () k₀ = -(Complex.I * (Q' : ℂ)) := by
    rw [chiralP_right L () k₀ rfl, hQ']
    push_cast
    ring
  have hP : sqzAmp L = (Real.sqrt 2)⁻¹ * Q' := by
    rw [sqzAmp, hQ', hω]; ring
  have hQP : (Q' : ℂ) ^ 2 = 2 * (sqzAmp L : ℂ) ^ 2 := by
    have : Q' ^ 2 = 2 * sqzAmp L ^ 2 := by
      clear_value Q'
      rw [hP, mul_pow, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      ring
    exact_mod_cast this
  have a1 : -(-(1 / L) + -(1 / L)) = 2 / L := by ring
  have a2 : -(-(1 / L) + 1 / L) = (0 : ℝ) := by ring
  have a3 : -(1 / L + -(1 / L)) = (0 : ℝ) := by ring
  have a4 : -(1 / L + 1 / L) = -(2 / L) := by ring
  rw [sqzEnergy]
  simp only [Fintype.sum_unique, Fintype.sum_bool, amp, frq, Fock.sqzDiag, hν, a1, a2, a3, a4,
    hchi, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  set r : ℂ := (((1 + 2 * ‖c‖ ^ 2)⁻¹ : ℝ) : ℂ)
  set F := 𝓕 (fun t => g t ^ 2) (2 / L)
  set F' := 𝓕 (fun t => g t ^ 2) (-(2 / L))
  set G := 𝓕 (fun t => g t ^ 2) 0
  linear_combination (r * (Q' : ℂ) ^ 2 * (2 * c * F + 2 * conj c * F' - 8 * (conj c * c) * G))
    * Complex.I_sq + (r * (-2 * c * F - 2 * conj c * F' + 8 * (conj c * c) * G)) * hQP

/-- `∫ g² ⟨Σ_j :T_uu^(j):⟩` of K bosons, one squeezed in its mode `n = +1`: `= sqzEnergy`. -/
theorem nullEnergyK_sqz (g : 𝓢(ℝ, ℂ)) (L : ℝ) {N K : ℕ} (hN : 0 < N) (b₀ : Fin K)
    (c : ℂ) :
    nullEnergyK L N K (Fock.fockModes (Fin K × BoxMode N))
      (Fock.sqzState (b₀, ((⟨0, hN⟩ : Fin N), false)) c) g = sqzEnergy g L c := by
  unfold nullEnergyK
  rw [energy_multi_sqz]
  exact null_energy_sqz_single g L hN (Prod.mk b₀) (Prod.mk_right_injective b₀) c

/-- **A state of K box bosons with negative T₀₀ energy** that satisfies `qei_box_1p1_K`. -/
theorem exists_boxK_state_neg {N K : ℕ} (hN : 0 < N) (b₀ : Fin K) :
    ∃ (g : 𝓢(ℝ, ℂ)) (L : ℝ) (S : State (Fock.FockAlg (Fin K × BoxMode N))),
      (∀ t, conj (g t) = g t) ∧ 0 < L ∧
      -((K : ℝ) * ((1 / (4 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
          + (2 * π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2))
        ≤ (boxEnergyK L N K (Fock.fockModes (Fin K × BoxMode N)) S g).re ∧
      (boxEnergyK L N K (Fock.fockModes (Fin K × BoxMode N)) S g).re < 0 := by
  obtain ⟨g, hg, hne⟩ := exists_real_window
  obtain ⟨L, hF, hL⟩ := ((eventually_fourier_sq_ne g hg hne).and
    (eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨g, L, Fock.sqzState (b₀, ((⟨0, hN⟩ : Fin N), false)) (sqzCoef g L), hg, hL,
    (qei_box_1p1_K g hg hL N K _ _).1, ?_⟩
  rw [boxEnergyK_sqz g L hN b₀]
  exact sqzEnergy_re_neg g hg hL hF

/-- **A state of K box bosons with negative null energy T_uu** that satisfies
`qei_null_box_1p1_K`. -/
theorem exists_nullK_state_neg {N K : ℕ} (hN : 0 < N) (b₀ : Fin K) :
    ∃ (g : 𝓢(ℝ, ℂ)) (L : ℝ) (S : State (Fock.FockAlg (Fin K × BoxMode N))),
      (∀ t, conj (g t) = g t) ∧ 0 < L ∧
      -((K : ℝ) * ((1 / (8 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
          + (π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2))
        ≤ (nullEnergyK L N K (Fock.fockModes (Fin K × BoxMode N)) S g).re ∧
      (nullEnergyK L N K (Fock.fockModes (Fin K × BoxMode N)) S g).re < 0 := by
  obtain ⟨g, hg, hne⟩ := exists_real_window
  obtain ⟨L, hF, hL⟩ := ((eventually_fourier_sq_ne g hg hne).and
    (eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨g, L, Fock.sqzState (b₀, ((⟨0, hN⟩ : Fin N), false)) (sqzCoef g L), hg, hL,
    (qei_null_box_1p1_K g hg hL N K _ _).1, ?_⟩
  rw [nullEnergyK_sqz g L hN b₀]
  exact sqzEnergy_re_neg g hg hL hF

/-! ## 5. Constants in Mathlib's Fourier convention (EX13) -/

/-- FH constant (c = 1, one chirality): `(1/12π)∫|g′|² = (π/3)∫ξ²|𝓕g(ξ)|²`. -/
theorem fh_const_fourier (g : 𝓢(ℝ, ℂ)) :
    (1 / (12 * π)) * ∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2
      = (π / 3) * ∫ ξ, ξ ^ 2 * ‖𝓕 (g : ℝ → ℂ) ξ‖ ^ 2 := by
  rw [integral_norm_sq_deriv]
  have e : ∀ ξ : ℝ, (2 * π * ξ) ^ 2 * ‖𝓕 (g : ℝ → ℂ) ξ‖ ^ 2
      = (4 * π ^ 2) * (ξ ^ 2 * ‖𝓕 (g : ℝ → ℂ) ξ‖ ^ 2) := fun ξ => by ring
  simp only [e]
  rw [integral_const_mul]
  field_simp
  ring

/-- Fewster–Eveson-type chiral constant (one boson, T_uu): `(1/8π)∫|g′|² = (π/2)∫ξ²|𝓕g(ξ)|²`;
so FH/FE = (π/3)/(π/2) = 2/3. -/
theorem fe_chiral_const_fourier (g : 𝓢(ℝ, ℂ)) :
    (1 / (8 * π)) * ∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2
      = (π / 2) * ∫ ξ, ξ ^ 2 * ‖𝓕 (g : ℝ → ℂ) ξ‖ ^ 2 := by
  rw [integral_norm_sq_deriv]
  have e : ∀ ξ : ℝ, (2 * π * ξ) ^ 2 * ‖𝓕 (g : ℝ → ℂ) ξ‖ ^ 2
      = (4 * π ^ 2) * (ξ ^ 2 * ‖𝓕 (g : ℝ → ℂ) ξ‖ ^ 2) := fun ξ => by ring
  simp only [e]
  rw [integral_const_mul]
  field_simp
  ring

end QEI
