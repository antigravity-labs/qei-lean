/-
Quantum energy inequalities (QEI): the NULL quantum energy inequality and the double smeared null energy
condition (DSNEC) in 1+1, massless.
Builds on QEI_CFT (`chiralP`, `energy_sqz_single`, `null_energy_sqz_single`) and, through it,
on QEI_M3, QEI_M2, QEI_Fourier, QEI_M1.  Compile ALONE, after QEI_CFT:  ./compila.sh QEI_Null.lean

Conventions.  u = t − x, v = t + x, ∂_u = ½(∂_t − ∂_x), ∂_v = ½(∂_t + ∂_x).  With the base
normalisation X_t = ∂_tφ/√2, X_x = ∂_xφ/√2 (`boxP`), the null components are
  X_u := (X_t − X_x)/√2 = ∂_uφ,   X_v := (X_t + X_x)/√2 = ∂_vφ,
so T_uu = (∂_uφ)² = :X_u²: (= T_R(u) of Fewster–Hollands, = T₋₋ of Fliss–Freivogel–Kontou with
x^± = t ± x) and T₀₀ = :X_t²: + :X_x²: = T_uu + T_vv.  The DEFINITION is (X_t − X_x)/√2 = ∂_uφ,
as `boxMode_hasDerivAt_u` below PROVES at every point.

References: FH = Fewster & Hollands, Rev. Math. Phys. 17 (2005) 577–612, arXiv:math-ph/0412028;
FFK = Fliss, Freivogel & Kontou, «The double smeared null energy condition», JHEP 2022,
arXiv:2111.05772; Ford & Roman 1995, arXiv:gr-qc/9410043; Fewster 2012, arXiv:1208.5399.

What is PROVED here (no `sorry`, no new `axiom`/`opaque`/`native_decide`):
* `nullP` (= `chiralP` of E1, `nullP_eq_chiralP`), `nullPv`: amplitudes of ∂_uφ and ∂_vφ, DEFINED
  from `boxP`; `boxMode_hasDerivAt_u/v` prove that `nullP·e^{2πi(−νt+κx)}` IS ∂_u of the mode at
  EVERY point (t, x) (not only x = 0), and likewise for v.  Right movers depend on u only
  (`boxMode_right_eq`), left movers on v only (`boxMode_left_eq`); `nullP` vanishes on left movers,
  `nullPv` on right movers; weights |p|² = π|n|/L² on the surviving half.
* `boxEnergy_eq_null_add`: ∫g²⟨T₀₀⟩ = ∫g²⟨T_uu⟩ + ∫g²⟨T_vv⟩ (any CCR realisation, any state).
* **`qei_null_box_1p1`** (NO physical hypothesis: only `CCRModes`, `State`, L > 0, g real
  Schwartz): for every cut-off N, every CCR realisation and every state — left movers in ANY
  state — ∫ g(u)² ⟨:T_uu:⟩ du is real and ≥ −(1/8π)∫|g′|² − (π/L)∫₀^∞ u|𝓕g(u)|² du; the same for
  T_vv (`qei_nullV_box_1p1`).  `nullEnergy_congr_right`: T_uu only sees the right movers' two-point
  numbers.  All modes at once, uniformly in the cut-off: `_all_modes`, `_liminf`, `_of_tendsto`.
* Witnesses with NEGATIVE null energy (non-vacuity with content): the squeezed state of the right
  mover n = +1 (`null_energy_sqz_eq`, `null_energy_neg`, `null_all_modes_sqz`,
  `exists_null_state_neg`, `exists_null_all_modes_state_neg`); and the squeezed LEFT mover
  n = −1, which has T_uu-energy exactly 0 and negative T_vv- and T₀₀-energy
  (`null_energy_left_sqz`, `nullV_energy_left_sqz`, `box_energy_left_sqz`).
* Continuum, CONDITIONAL (as in the base): `qei_null_1p1_of_interface`: IF E satisfies the named
  interface `QEIHyp` of M1 (Fewster 2012, S1–S3, hypotheses) with the c-number vacC/2 (a
  definition), THEN E ≥ −(1/8π)∫|g′|² (the hypothesis divided by 2: CONDITIONAL).
  Non-vacuity with E < 0: `QEIHyp.nullSharp` (the bound is ATTAINED inside the interface) and
  `exists_null_interface_neg`.  CAUTION: physics does not go that low.  For
  T_uu of the free boson (c = 1) the infimum over states is −(1/12π)∫g′² (FH Thm 4.1, «sharp»);
  `qei_fh_gap_fe` (QEI_Schwarz.lean) proves, for real smooth compactly supported
  windows g : ℝ → ℝ, that NO energy satisfying FH's interface `CFTQEIHyp` reaches −(c/8π)∫g′².
  What Lean proves is this gap INSIDE `CFTQEIHyp`; that the free boson's T_uu-energies satisfy
  `CFTQEIHyp 1` is FH (CITED, not in Lean; the normalisation c = 1 of the base's T_uu is checked in
  SymPy, `qei_checks.py` E1-13), and `nullSharp` uses Schwartz windows 𝓢(ℝ, ℂ), to which
  `qei_fh_gap_fe` applies only when they are real and compactly supported.  So, granting FH,
  `nullSharp` is not realised by a state; the Fewster-type interface is weaker than the physics
  (factor 3/2).  The same holds for `QEIHyp.vac1p1`/`vac3p1` of the base (QEI_M2.lean, not edited:
  the base is frozen).
* Null rays, BOTH families: `nullRayEnergy` / `nullRayEnergy_eq`: the average of T_uu along the
  null ray v = v₀, parametrised by the affine parameter u (FH §4.2), at the spacetime points
  (t, x) = ((u+v₀)/2, (v₀−u)/2), equals `nullEnergy` for EVERY v₀; `nullRayEnergyV` /
  `nullRayEnergyV_eq`: the average of T_vv along the null ray u = u₀, parametrised by v, equals
  `nullEnergyV` for EVERY u₀.  Hence the bounds hold along every null ray of 1+1 Minkowski space:
  `qei_nullRay_box_1p1` (T_uu, rays v = v₀) and `qei_nullRayV_box_1p1` (T_vv, rays u = u₀).
* DSNEC 1+1: `fieldFormAt` (the field at a general point (t, x)); `fieldFormAt_null`: the
  u-component at (t, x) equals the x = 0 component at time u = t − x (an equality of linear forms, no limit),
  and `fieldFormAt_nullV`: the v-component equals the x = 0 component at time v = t + x;
  `dsnecEnergy` = ∫∫ du dv a(v)² g(u)² ⟨:T_uu(u, v):⟩ (FFK's d²x^± = du dv = 2 dt dx);
  `dsnecEnergy_eq`: = (∫a²)·nullEnergy (Fubini without integrability, `integral_prod_mul`);
  **`dsnec_box_1p1`**: ≥ −(∫|a|²)[(1/8π)∫|g′|² + (π/L)∫₀^∞ u|𝓕g|²], real, no physical hypothesis;
  `exists_dsnec_state_neg`: a state with negative double-smeared null energy.

What is NOT here (honest reductions): the continuum free field itself (Fock space with unbounded
operators, Hadamard states) — only the conditional interface; the optimal constant 1/12π of
Fewster–Hollands (here 1/8π, Fewster–Eveson type; ratio 3/2); the DSNEC with a non-product
smearing; mass; 3+1 (the Fewster–Roman counterexample to a singly smeared null QEI in 4D, and the
4D DSNEC of FFK): not formalised.  QNEC, ANEC: horizon only.
-/
import QEI_CFT

open MeasureTheory Set ComplexConjugate FourierTransform SchwartzMap Filter Topology
open scoped Real ComplexOrder

noncomputable section

namespace QEI

/-! ## 1. Null amplitudes, defined from `boxP` -/

/-- Amplitude of `X_u := (X_t − X_x)/√2 = ∂_uφ` (`∂_u = ½(∂_t − ∂_x)`, `u = t − x`): DEFINED from
`boxP`.  It is FFK's `T₋₋` component (`x^± = t ± x`) and FH's `T_R(u)`. -/
def nullP (L : ℝ) {N : ℕ} (_ : Unit) (i : BoxMode N) : ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ) * (boxP L false i - boxP L true i)

/-- Amplitude of `X_v := (X_t + X_x)/√2 = ∂_vφ` (`∂_v = ½(∂_t + ∂_x)`, `v = t + x`). -/
def nullPv (L : ℝ) {N : ℕ} (_ : Unit) (i : BoxMode N) : ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ) * (boxP L false i + boxP L true i)

/-- `nullP` is E1's `chiralP` (same definition, two names). -/
theorem nullP_eq_chiralP (L : ℝ) {N : ℕ} :
    (nullP L : Unit → BoxMode N → ℂ) = chiralP L := rfl

theorem nullP_left (L : ℝ) {N : ℕ} (u : Unit) (i : BoxMode N) (h : i.2 = true) :
    nullP L u i = 0 :=
  chiralP_left L u i h

theorem nullP_right (L : ℝ) {N : ℕ} (u : Unit) (i : BoxMode N) (h : i.2 = false) :
    nullP L u i
      = -(Complex.I * (boxOmega L i : ℂ) * ((Real.sqrt (2 * L * boxOmega L i))⁻¹ : ℝ)) :=
  chiralP_right L u i h

theorem null_weight {L : ℝ} (hL : 0 < L) {N : ℕ} (u : Unit) (i : BoxMode N) :
    ‖nullP L u i‖ ^ 2 = if i.2 then 0 else π * ((i.1 : ℝ) + 1) / L ^ 2 :=
  chiralP_weight hL u i

/-- Right movers do not contribute to T_vv. -/
theorem nullPv_right (L : ℝ) {N : ℕ} (u : Unit) (i : BoxMode N) (h : i.2 = false) :
    nullPv L u i = 0 := by
  simp only [nullPv, boxP, boxK, h, Bool.false_eq_true, ↓reduceIte, one_mul]
  ring

/-- Left movers: `nullPv = −i ω (2Lω)^{−1/2}`. -/
theorem nullPv_left (L : ℝ) {N : ℕ} (u : Unit) (i : BoxMode N) (h : i.2 = true) :
    nullPv L u i
      = -(Complex.I * (boxOmega L i : ℂ) * ((Real.sqrt (2 * L * boxOmega L i))⁻¹ : ℝ)) := by
  have ht : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    norm_num
  simp only [nullPv, boxP, boxK, h, ↓reduceIte, Bool.false_eq_true, neg_mul, one_mul,
    Complex.ofReal_neg]
  linear_combination (-2 * Complex.I * (boxOmega L i : ℂ) *
    (((Real.sqrt (2 * L * boxOmega L i))⁻¹ : ℝ) : ℂ)) * ht

theorem nullV_weight {L : ℝ} (hL : 0 < L) {N : ℕ} (u : Unit) (i : BoxMode N) :
    ‖nullPv L u i‖ ^ 2 = if i.2 then π * ((i.1 : ℝ) + 1) / L ^ 2 else 0 := by
  obtain ⟨m, s⟩ := i
  cases s
  · rw [nullPv_right L u _ rfl]
    simp
  · have hω := boxOmega_pos hL (N := N) (m, true)
    rw [nullPv_left L u _ rfl]
    simp only [↓reduceIte, norm_neg, norm_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, one_mul, mul_pow, sq_abs]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    unfold boxOmega
    field_simp

/-! ## 2. The modes as functions of u and v; the null amplitudes are the null derivatives -/

/-- Spatial wave number in cycles, `κ_n = k_n/2π = n/L` (signed). -/
def boxKc (L : ℝ) {N : ℕ} (i : BoxMode N) : ℝ := (if i.2 then -1 else 1) * boxNu L i

/-- Right movers (`n > 0`) depend on `u = t − x` only. -/
theorem boxMode_right_eq (L : ℝ) {N : ℕ} (i : BoxMode N) (h : i.2 = false) (t x : ℝ) :
    boxMode L i t x = boxMode L i (t - x) 0 := by
  simp only [boxMode, boxK, h, Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [show -(boxOmega L i * t) + boxOmega L i * x = -(boxOmega L i * (t - x)) + boxOmega L i * 0
    by ring]

/-- Left movers (`n < 0`) depend on `v = t + x` only. -/
theorem boxMode_left_eq (L : ℝ) {N : ℕ} (i : BoxMode N) (h : i.2 = true) (t x : ℝ) :
    boxMode L i t x = boxMode L i (t + x) 0 := by
  simp only [boxMode, boxK, h, ↓reduceIte]
  rw [show -(boxOmega L i * t) + -1 * boxOmega L i * x
      = -(boxOmega L i * (t + x)) + -1 * boxOmega L i * 0 by ring]

/-- The phase of the mode at a general point: `e^{−iωt + ikx} = e^{2πi(−νt + κx)}`. -/
theorem cexpI_boxPhase (L : ℝ) {N : ℕ} (i : BoxMode N) (t x : ℝ) :
    cexpI (-(boxNu L i * t) + boxKc L i * x)
      = Complex.exp (↑(-(boxOmega L i * t) + boxK L i * x) * Complex.I) := by
  unfold cexpI
  rw [show 2 * π * (-(boxNu L i * t) + boxKc L i * x) = -(boxOmega L i * t) + boxK L i * x by
    simp only [boxKc, boxK, boxOmega, boxNu]
    split_ifs <;> ring]

/-- **`nullP` IS ∂_u of the mode, at every point**: moving along `(t + s/2, x − s/2)` changes `u`
by `s` and keeps `v`; the derivative at `s = 0` is `nullP · e^{2πi(−νt + κx)}`. -/
theorem boxMode_hasDerivAt_u {L : ℝ} {N : ℕ} (i : BoxMode N) (t x : ℝ) :
    HasDerivAt (fun s : ℝ => boxMode L i (t + s / 2) (x - s / 2))
      (nullP L () i * cexpI (-(boxNu L i * t) + boxKc L i * x)) 0 := by
  have hr : HasDerivAt (fun s : ℝ => -(boxOmega L i * (t + s / 2)) + boxK L i * (x - s / 2))
      (-(boxOmega L i + boxK L i) / 2) 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).const_mul (-(boxOmega L i + boxK L i) / 2)).const_add
      (-(boxOmega L i * t) + boxK L i * x)
    convert h0 using 1
    · funext s
      simp only [id]
      ring
    · ring
  have hd : HasDerivAt
      (fun s : ℝ => (↑(-(boxOmega L i * (t + s / 2)) + boxK L i * (x - s / 2)) * Complex.I : ℂ))
      (((-(boxOmega L i + boxK L i) / 2 : ℝ) : ℂ) * Complex.I) 0 :=
    hr.ofReal_comp.mul_const Complex.I
  have h := (hd.cexp).const_mul (((Real.sqrt (2 * L * boxOmega L i))⁻¹ : ℝ) : ℂ)
  unfold boxMode
  convert h using 1
  simp only [zero_div, add_zero, sub_zero]
  rw [cexpI_boxPhase]
  have ht : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    norm_num
  simp only [nullP, boxP, ↓reduceIte, Bool.false_eq_true]
  set E := Complex.exp (↑(-(boxOmega L i * t) + boxK L i * x) * Complex.I) with hE
  set m : ℂ := (((Real.sqrt (2 * L * boxOmega L i))⁻¹ : ℝ) : ℂ) with hm
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_ofNat]
  linear_combination (-Complex.I * ((boxOmega L i : ℂ) + (boxK L i : ℂ)) * m * E) * ht

/-- **`nullPv` IS ∂_v of the mode, at every point** (`(t + s/2, x + s/2)`). -/
theorem boxMode_hasDerivAt_v {L : ℝ} {N : ℕ} (i : BoxMode N) (t x : ℝ) :
    HasDerivAt (fun s : ℝ => boxMode L i (t + s / 2) (x + s / 2))
      (nullPv L () i * cexpI (-(boxNu L i * t) + boxKc L i * x)) 0 := by
  have hr : HasDerivAt (fun s : ℝ => -(boxOmega L i * (t + s / 2)) + boxK L i * (x + s / 2))
      ((-boxOmega L i + boxK L i) / 2) 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).const_mul ((-boxOmega L i + boxK L i) / 2)).const_add
      (-(boxOmega L i * t) + boxK L i * x)
    convert h0 using 1
    · funext s
      simp only [id]
      ring
    · ring
  have hd : HasDerivAt
      (fun s : ℝ => (↑(-(boxOmega L i * (t + s / 2)) + boxK L i * (x + s / 2)) * Complex.I : ℂ))
      ((((-boxOmega L i + boxK L i) / 2 : ℝ) : ℂ) * Complex.I) 0 :=
    hr.ofReal_comp.mul_const Complex.I
  have h := (hd.cexp).const_mul (((Real.sqrt (2 * L * boxOmega L i))⁻¹ : ℝ) : ℂ)
  unfold boxMode
  convert h using 1
  simp only [zero_div, add_zero]
  rw [cexpI_boxPhase]
  have ht : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    norm_num
  simp only [nullPv, boxP, ↓reduceIte, Bool.false_eq_true]
  set E := Complex.exp (↑(-(boxOmega L i * t) + boxK L i * x) * Complex.I) with hE
  set m : ℂ := (((Real.sqrt (2 * L * boxOmega L i))⁻¹ : ℝ) : ℂ) with hm
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_ofNat]
  linear_combination (Complex.I * ((boxK L i : ℂ) - (boxOmega L i : ℂ)) * m * E) * ht

/-! ## 3. Null energies; T₀₀ = T_uu + T_vv -/

theorem amp_rot {ι : Type*} (r : ℝ) (a b : ι → ℂ) (s : Bool) (j : ι) (σ : ℂ) (hσ : conj σ = σ) :
    amp (fun k => (r : ℂ) * (a k + σ * b k)) s j = (r : ℂ) * (amp a s j + σ * amp b s j) := by
  cases s <;> simp [amp, hσ]

section Rotate

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [StarRing A] [Algebra ℂ A]

/-- **Rotation of two field components into null components**: for ANY two components `P false`,
`P true` (amplitudes) and any linear state, `E[P] = E[(P₀ − P₁)/√2] + E[(P₀ + P₁)/√2]` (the
identity `x₀x₀′ + x₁x₁′ = ½[(x₀−x₁)(x₀′−x₁′) + (x₀+x₁)(x₀′+x₁′)]` inside the mode sums). -/
theorem energy_rotate (M : CCRModes ι A) (S : State A) (g : 𝓢(ℝ, ℂ)) (P : Bool → ι → ℂ)
    (ν : ι → ℝ) :
    energy M S g P ν
      = energy M S g (fun (_ : Unit) k => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (P false k - P true k)) ν
        + energy M S g (fun (_ : Unit) k => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (P false k + P true k))
          ν := by
  have ht : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    norm_num
  have hm : ∀ k, (fun (_ : Unit) k => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (P false k - P true k)) () k
      = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (P false k + (-1 : ℂ) * P true k) := fun k => by ring
  have hp : ∀ k, (fun (_ : Unit) k => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (P false k + P true k)) () k
      = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (P false k + (1 : ℂ) * P true k) := fun k => by ring
  have c1 : conj (-1 : ℂ) = -1 := by simp
  have c2 : conj (1 : ℂ) = 1 := by simp
  rw [energy_eq_sum, energy_eq_sum, energy_eq_sum, Fintype.sum_bool, Fintype.sum_unique (ι := Unit),
    Fintype.sum_unique (ι := Unit), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  have e1 : (fun k => (fun (_ : Unit) k => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (P false k - P true k))
      default k) = fun k => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (P false k + (-1 : ℂ) * P true k) :=
    funext hm
  have e2 : (fun k => (fun (_ : Unit) k => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (P false k + P true k))
      default k) = fun k => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (P false k + (1 : ℂ) * P true k) :=
    funext hp
  rw [e1, e2, amp_rot _ _ _ s₁ j _ c1, amp_rot _ _ _ s₂ k _ c1, amp_rot _ _ _ s₁ j _ c2,
    amp_rot _ _ _ s₂ k _ c2]
  linear_combination (-2 * (amp (P false) s₁ j * amp (P false) s₂ k
      + amp (P true) s₁ j * amp (P true) s₂ k) *
    𝓕 (fun t => g t ^ 2) (-(frq ν s₁ j + frq ν s₂ k)) * twoPt M S j k s₁ s₂) * ht

end Rotate

/-- `∫ g(u)² ⟨:T_uu(u, x = 0):⟩ du` for the box field truncated to `n = ±1, …, ±N` (any CCR
realisation, any state).  Along `x = 0`, `u = t`; by `fieldFormAt_null` (§6) this is also the
average along any line `v = const` (a null ray), parametrised by `u`. -/
def nullEnergy {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (L : ℝ) (N : ℕ)
    (M : CCRModes (BoxMode N) A) (S : State A) (g : 𝓢(ℝ, ℂ)) : ℂ :=
  energy M S g (nullP L) (boxNu L)

/-- `∫ g(v)² ⟨:T_vv(v, x = 0):⟩ dv`. -/
def nullEnergyV {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (L : ℝ) (N : ℕ)
    (M : CCRModes (BoxMode N) A) (S : State A) (g : 𝓢(ℝ, ℂ)) : ℂ :=
  energy M S g (nullPv L) (boxNu L)

/-- **T₀₀ = T_uu + T_vv**, smeared, for every CCR realisation and every state. -/
theorem boxEnergy_eq_null_add {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (L : ℝ) (N : ℕ)
    (M : CCRModes (BoxMode N) A) (S : State A) (g : 𝓢(ℝ, ℂ)) :
    boxEnergy L N M S g = nullEnergy L N M S g + nullEnergyV L N M S g :=
  energy_rotate M S g (boxP L) (boxNu L)

theorem amp_nullP_left (L : ℝ) {N : ℕ} (u : Unit) (i : BoxMode N) (h : i.2 = true) (s : Bool) :
    amp (nullP L u) s i = 0 := by
  cases s <;> simp [amp, nullP_left L u i h]

/-- **T_uu only sees the right movers**: two (realisation, state) pairs whose two-point numbers
agree on the right movers have the same smeared null energy, whatever the left movers do. -/
theorem nullEnergy_congr_right {A A' : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Ring A']
    [StarRing A'] [Algebra ℂ A'] (L : ℝ) (N : ℕ) (M : CCRModes (BoxMode N) A) (S : State A)
    (M' : CCRModes (BoxMode N) A') (S' : State A') (g : 𝓢(ℝ, ℂ))
    (h : ∀ j k : BoxMode N, j.2 = false → k.2 = false → ∀ s₁ s₂,
      twoPt M S j k s₁ s₂ = twoPt M' S' j k s₁ s₂) :
    nullEnergy L N M S g = nullEnergy L N M' S' g := by
  unfold nullEnergy
  rw [energy_eq_sum, energy_eq_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s₁ _ =>
      Finset.sum_congr rfl fun s₂ _ => ?_
  cases hj : j.2
  · cases hk : k.2
    · rw [h j k hj hk]
    · rw [amp_nullP_left L q k hk s₂]
      ring
  · rw [amp_nullP_left L q j hj s₁]
    ring

/-! ## 4. The null QEI in the box (no physical hypothesis) -/

theorem null_cnumber_eq {L : ℝ} (hL : 0 < L) (N : ℕ) (g : 𝓢(ℝ, ℂ))
    (hg : ∀ t, conj (g t) = g t) (ξ : ℝ) :
    ∑ q, ∑ k, ‖(smearForm g (nullP L : Unit → BoxMode N → ℂ) (boxNu L) q ξ).y k‖ ^ 2
      = boxC g L N ξ / 2 :=
  chiral_cnumber_eq hL N g hg ξ

theorem nullV_cnumber_eq {L : ℝ} (hL : 0 < L) (N : ℕ) (g : 𝓢(ℝ, ℂ))
    (hg : ∀ t, conj (g t) = g t) (ξ : ℝ) :
    ∑ q, ∑ k, ‖(smearForm g (nullPv L : Unit → BoxMode N → ℂ) (boxNu L) q ξ).y k‖ ^ 2
      = boxC g L N ξ / 2 := by
  rw [smearForm_cnumber g hg, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, nullV_weight hL, Fintype.sum_bool, boxNu, ↓reduceIte,
    Bool.false_eq_true, zero_mul, add_zero]
  rw [boxC, ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- Half of the box bound: from `qei_modes` with a c-number equal to `boxC/2`. -/
theorem qei_half_box {ι A Q : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [StarRing A]
    [Algebra ℂ A] [StarModule ℂ A] [Fintype Q] (M : CCRModes ι A) (S : State A) (g : 𝓢(ℝ, ℂ))
    (hg : ∀ t, conj (g t) = g t) (p : Q → ι → ℂ) (ν : ι → ℝ) {L : ℝ} (hL : 0 < L) (N : ℕ)
    (hc : ∀ ξ, ∑ q, ∑ k, ‖(smearForm g p ν q ξ).y k‖ ^ 2 = boxC g L N ξ / 2) :
    -((1 / (8 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
      ≤ (energy M S g p ν).re ∧ (energy M S g p ν).im = 0 := by
  obtain ⟨h1, h2⟩ := qei_modes M S g hg p ν
  simp only [hc] at h1
  rw [integral_div] at h1
  refine ⟨le_trans ?_ h1, h2⟩
  have hb := (box_cnumber_le g hg hL N).2
  have e : (1 / (8 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2
      = ((1 / (4 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (2 * π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2) / 2 := by
    field_simp
    ring
  rw [e]
  linarith

/-- **Null QEI in the box, 1+1, massless — no physical hypothesis.**  For every cut-off `N`,
every CCR realisation `M` of the `2N` modes and every state `S` (the left movers may be in ANY
state), `∫ g(u)² ⟨:T_uu:⟩ du` is real and
`≥ −(1/8π)∫|g′|² − (π/L)∫₀^∞ u|𝓕g(u)|² du`.  Exactly half the constants of `qei_box_1p1`; the
continuum constant 1/8π is the Fewster–Eveson-type chiral constant (the optimal one, 1/12π, is
Fewster–Hollands', math-ph/0412028, not proved here).  Physics: Ford–Roman 1995 (gr-qc/9410043)
already have a null QEI in the box; this is a machine-checked version, not new physics.
Hypotheses: only `CCRModes`, `State` (definitions), `0 < L`, `g` real Schwartz. -/
theorem qei_null_box_1p1 {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L) (N : ℕ)
    (M : CCRModes (BoxMode N) A) (S : State A) :
    -((1 / (8 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
      ≤ (nullEnergy L N M S g).re ∧ (nullEnergy L N M S g).im = 0 :=
  qei_half_box M S g hg _ _ hL N (null_cnumber_eq hL N g hg)

/-- The same for the left-moving null component `T_vv`. -/
theorem qei_nullV_box_1p1 {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L) (N : ℕ)
    (M : CCRModes (BoxMode N) A) (S : State A) :
    -((1 / (8 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
      ≤ (nullEnergyV L N M S g).re ∧ (nullEnergyV L N M S g).im = 0 :=
  qei_half_box M S g hg _ _ hL N (nullV_cnumber_eq hL N g hg)

/-! ### All modes at once, uniformly in the cut-off (pattern of QEI_M3 §3) -/

/-- `E_{R,N}`: the smeared null energy of the box field with ALL modes, mode sum cut at `|n| ≤ N`. -/
def nullEnergyAll {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (L : ℝ)
    (M : CCRModes (ℕ × Bool) A) (S : State A) (g : 𝓢(ℝ, ℂ)) (N : ℕ) : ℂ :=
  nullEnergy L N (M.restrict (boxTrunc N) (boxTrunc_injective N)) S g

theorem qei_null_box_1p1_all_modes {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L)
    (M : CCRModes (ℕ × Bool) A) (S : State A) (N : ℕ) :
    -((1 / (8 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
      ≤ (nullEnergyAll L M S g N).re ∧ (nullEnergyAll L M S g N).im = 0 :=
  qei_null_box_1p1 g hg hL N _ S

theorem qei_null_box_1p1_liminf {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L)
    (M : CCRModes (ℕ × Bool) A) (S : State A) :
    ((-((1 / (8 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2) : ℝ) : EReal)
      ≤ liminf (fun N => ((nullEnergyAll L M S g N).re : EReal)) atTop :=
  le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun N =>
    EReal.coe_le_coe_iff.2 (qei_null_box_1p1_all_modes g hg hL M S N).1)

theorem qei_null_box_1p1_of_tendsto {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L)
    (M : CCRModes (ℕ × Bool) A) (S : State A) {E : ℂ}
    (hE : Tendsto (nullEnergyAll L M S g) atTop (𝓝 E)) :
    -((1 / (8 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
      ≤ E.re ∧ E.im = 0 := by
  have h := qei_null_box_1p1_all_modes g hg hL M S
  refine ⟨ge_of_tendsto' ((Complex.continuous_re.tendsto E).comp hE) fun N => (h N).1, ?_⟩
  have h0 : (Complex.im ∘ nullEnergyAll L M S g) = fun _ => (0 : ℝ) := funext fun N => (h N).2
  have hlim := (Complex.continuous_im.tendsto E).comp hE
  rw [h0] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-! ## 5. Witnesses: negative null energy -/

/-- The squeezed state of the right mover `n = +1` (any embedding `e` of the box modes into a Fock
model): `nullEnergy = sqzEnergy g L c` (QEI_M3), for every squeeze parameter `c`. -/
theorem null_energy_sqz_eq (g : 𝓢(ℝ, ℂ)) (L : ℝ) {N : ℕ} (hN : 0 < N) {κ : Type*}
    [DecidableEq κ] (e : BoxMode N → κ) (he : Function.Injective e) (c : ℂ) :
    nullEnergy L N ((Fock.fockModes κ).restrict e he)
      (Fock.sqzState (e ((⟨0, hN⟩ : Fin N), false)) c) g = sqzEnergy g L c :=
  null_energy_sqz_single g L hN e he c

/-- **Negative null energy in the box**: if `𝓕(g²)(2/L) ≠ 0` there is a state of the `N`-mode Fock
model with `Re ∫ g² ⟨:T_uu:⟩ < 0`. -/
theorem null_energy_neg (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (hF : 𝓕 (fun t => g t ^ 2) (2 / L) ≠ 0) :
    ∃ S : State (Fock.FockAlg (BoxMode N)),
      (nullEnergy L N (Fock.fockModes (BoxMode N)) S g).re < 0 := by
  refine ⟨Fock.sqzState ((⟨0, hN⟩ : Fin N), false) (sqzCoef g L), ?_⟩
  have h : nullEnergy L N (Fock.fockModes (BoxMode N))
      (Fock.sqzState ((⟨0, hN⟩ : Fin N), false) (sqzCoef g L)) g = sqzEnergy g L (sqzCoef g L) :=
    null_energy_sqz_eq g L hN id Function.injective_id (sqzCoef g L)
  rw [h]
  exact sqzEnergy_re_neg g hg hL hF

/-- **A concrete instance with negative null energy** that satisfies `qei_null_box_1p1`. -/
theorem exists_null_state_neg {N : ℕ} (hN : 0 < N) :
    ∃ (g : 𝓢(ℝ, ℂ)) (L : ℝ) (S : State (Fock.FockAlg (BoxMode N))), (∀ t, conj (g t) = g t) ∧
      0 < L ∧
      -((1 / (8 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
          + (π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
        ≤ (nullEnergy L N (Fock.fockModes (BoxMode N)) S g).re ∧
      (nullEnergy L N (Fock.fockModes (BoxMode N)) S g).re < 0 := by
  obtain ⟨g, hg, hne⟩ := exists_real_window
  obtain ⟨L, hF, hL⟩ := ((eventually_fourier_sq_ne g hg hne).and
    (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨S, hS⟩ := null_energy_neg g hg hL hN hF
  exact ⟨g, L, S, hg, hL, (qei_null_box_1p1 g hg hL N _ S).1, hS⟩

/-- **N → ∞ with negative null energy**: in the Fock model with ALL box modes, the squeezed right
mover `n = +1` has `E_{R,N} = sqzEnergy` for every `N ≥ 1`, so `E_{R,N}` converges, and the limit
satisfies the null QEI and is `< 0`. -/
theorem null_all_modes_sqz (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L)
    (hF : 𝓕 (fun t => g t ^ 2) (2 / L) ≠ 0) :
    (∀ N, 0 < N → nullEnergyAll L (Fock.fockModes (ℕ × Bool))
        (Fock.sqzState ((0 : ℕ), false) (sqzCoef g L)) g N = sqzEnergy g L (sqzCoef g L)) ∧
    Tendsto (nullEnergyAll L (Fock.fockModes (ℕ × Bool))
        (Fock.sqzState ((0 : ℕ), false) (sqzCoef g L)) g) atTop
        (𝓝 (sqzEnergy g L (sqzCoef g L))) ∧
    -((1 / (8 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
      ≤ (sqzEnergy g L (sqzCoef g L)).re ∧
    (sqzEnergy g L (sqzCoef g L)).re < 0 := by
  have h1 : ∀ N, 0 < N → nullEnergyAll L (Fock.fockModes (ℕ × Bool))
      (Fock.sqzState ((0 : ℕ), false) (sqzCoef g L)) g N = sqzEnergy g L (sqzCoef g L) :=
    fun N hN => null_energy_sqz_eq g L hN (boxTrunc N) (boxTrunc_injective N) (sqzCoef g L)
  have h2 : Tendsto (nullEnergyAll L (Fock.fockModes (ℕ × Bool))
      (Fock.sqzState ((0 : ℕ), false) (sqzCoef g L)) g) atTop
      (𝓝 (sqzEnergy g L (sqzCoef g L))) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun N hN => (h1 N hN).symm)
  exact ⟨h1, h2, (qei_null_box_1p1_of_tendsto g hg hL _ _ h2).1, sqzEnergy_re_neg g hg hL hF⟩

theorem exists_null_all_modes_state_neg :
    ∃ (g : 𝓢(ℝ, ℂ)) (L : ℝ) (S : State (Fock.FockAlg (ℕ × Bool))) (E : ℂ),
      (∀ t, conj (g t) = g t) ∧ 0 < L ∧
      Tendsto (nullEnergyAll L (Fock.fockModes (ℕ × Bool)) S g) atTop (𝓝 E) ∧
      -((1 / (8 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
          + (π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2) ≤ E.re ∧
      E.re < 0 := by
  obtain ⟨g, hg, hne⟩ := exists_real_window
  obtain ⟨L, hF, hL⟩ := ((eventually_fourier_sq_ne g hg hne).and
    (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨-, h2, h3, h4⟩ := null_all_modes_sqz g hg hL hF
  exact ⟨g, L, _, _, hg, hL, h2, h3, h4⟩

/-! ### The left movers are invisible to T_uu (control witnesses) -/

/-- The squeezed state of the LEFT mover `n = −1`: its T_uu-energy is exactly `0`. -/
theorem null_energy_left_sqz (g : 𝓢(ℝ, ℂ)) (L : ℝ) {N : ℕ} (hN : 0 < N) {κ : Type*}
    [DecidableEq κ] (e : BoxMode N → κ) (he : Function.Injective e) (c : ℂ) :
    nullEnergy L N ((Fock.fockModes κ).restrict e he)
      (Fock.sqzState (e ((⟨0, hN⟩ : Fin N), true)) c) g = 0 := by
  unfold nullEnergy
  rw [energy_sqz_single]
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun s₁ _ =>
    Finset.sum_eq_zero fun s₂ _ => ?_
  rw [amp_nullP_left L q _ rfl s₁]
  ring

/-- … while its T_vv-energy is `sqzEnergy` (the mirror image of `null_energy_sqz_single`). -/
theorem nullV_energy_left_sqz (g : 𝓢(ℝ, ℂ)) (L : ℝ) {N : ℕ} (hN : 0 < N) {κ : Type*}
    [DecidableEq κ] (e : BoxMode N → κ) (he : Function.Injective e) (c : ℂ) :
    nullEnergyV L N ((Fock.fockModes κ).restrict e he)
      (Fock.sqzState (e ((⟨0, hN⟩ : Fin N), true)) c) g = sqzEnergy g L c := by
  set k₀ : BoxMode N := ((⟨0, hN⟩ : Fin N), true) with hk₀
  unfold nullEnergyV
  rw [energy_sqz_single]
  have hν : boxNu L k₀ = 1 / L := by simp [hk₀, boxNu]
  have hω : boxOmega L k₀ = 2 * π / L := by simp [hk₀, boxOmega]
  set Q' : ℝ := boxOmega L k₀ * (Real.sqrt (2 * L * boxOmega L k₀))⁻¹ with hQ'
  have hchi : nullPv L () k₀ = -(Complex.I * (Q' : ℂ)) := by
    rw [nullPv_left L () k₀ rfl, hQ']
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

/-- **Control witness**: the squeezed left mover has NEGATIVE T₀₀-energy but ZERO T_uu-energy —
the null QEI is not obtained by restricting the state, it holds with the left movers excited. -/
theorem box_energy_left_sqz (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (hF : 𝓕 (fun t => g t ^ 2) (2 / L) ≠ 0) :
    (nullEnergy L N (Fock.fockModes (BoxMode N))
        (Fock.sqzState ((⟨0, hN⟩ : Fin N), true) (sqzCoef g L)) g) = 0 ∧
      (boxEnergy L N (Fock.fockModes (BoxMode N))
        (Fock.sqzState ((⟨0, hN⟩ : Fin N), true) (sqzCoef g L)) g).re < 0 := by
  have h0 : nullEnergy L N (Fock.fockModes (BoxMode N))
      (Fock.sqzState ((⟨0, hN⟩ : Fin N), true) (sqzCoef g L)) g = 0 :=
    null_energy_left_sqz g L hN id Function.injective_id (sqzCoef g L)
  have hV : nullEnergyV L N (Fock.fockModes (BoxMode N))
      (Fock.sqzState ((⟨0, hN⟩ : Fin N), true) (sqzCoef g L)) g = sqzEnergy g L (sqzCoef g L) :=
    nullV_energy_left_sqz g L hN id Function.injective_id (sqzCoef g L)
  refine ⟨h0, ?_⟩
  rw [boxEnergy_eq_null_add, h0, hV, zero_add]
  exact sqzEnergy_re_neg g hg hL hF

/-! ## 6. Continuum, conditional (named interface of the base), with a non-trivial witness -/

/-- **Null QEI in the continuum, FROM THE INTERFACE** (analysis only, like
`qei_flat_1p1_of_interface`): if `E` satisfies `QEIHyp` (Fewster 2012, S1–S3: HYPOTHESES) with the
chiral c-number `vacC g / 2` (a DEFINITION), then `E` is real and `E ≥ −(1/8π)∫|g′|²`.  That the
continuum T_uu of the free field satisfies the interface is cited, not proved. -/
theorem qei_null_1p1_of_interface (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {E : ℂ}
    (H : QEIHyp E fun ξ => ((vacC g ξ / 2 : ℝ) : ℂ)) :
    -((1 / (8 * π)) * ∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2) ≤ E.re ∧ E.im = 0 := by
  obtain ⟨hi, he⟩ := two_integral_vacC g hg
  have h := qei_of_hyp_real H (hi.div_const 2)
  rw [integral_div] at h
  have e : 2 * ((∫ ξ in Ioi 0, vacC g ξ) / 2) = (1 / (8 * π)) * ∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2 := by
    rw [show (1 / (8 * π)) * ∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2
        = ((1 / (4 * π)) * ∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2) / 2 by field_simp; ring, ← he]
    ring
  rwa [e] at h

/-- `ξ ↦ f |ξ|` is integrable on ℝ if `f` is integrable on `(0, ∞)`. -/
theorem integrable_comp_abs_of_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Integrable (fun x => f |x|) := by
  have hf' : IntegrableOn (fun x => f |x|) (Ioi 0) :=
    hf.congr_fun (fun x hx => by rw [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have int_Iic : IntegrableOn (fun x ↦ f |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf'
  have h := int_Iic.union hf'
  rwa [Iic_union_Ioi, integrableOn_univ] at h

/-- **The interface bound is ATTAINED** (non-vacuity with content): `h(ξ) = −vacC(|ξ|)/2` satisfies
S1–S3 with `E = −(1/8π)∫|g′|²`, which is `< 0` for every real window `g ≢ 0`
(`exists_null_interface_neg`).  It shows the interface is consistent and its constant sharp
INSIDE the interface; it does NOT show that this `h` is the point-split two-point function of a
state.  Granting FH, no state realises it: the
interface admits −1/8π, but physics (FH Thm 4.1, «sharp»; T_uu of the free boson,
c = 1) does not go below −1/12π.  What Lean PROVES is narrower: `qei_fh_gap_fe` (QEI_Schwarz.lean)
shows that no energy satisfying FH's interface `CFTQEIHyp c` reaches −(c/8π)∫g′², for real smooth
compactly supported g : ℝ → ℝ.  That the free boson's T_uu satisfies `CFTQEIHyp 1` is FH (CITED;
c = 1 checked in SymPy, `qei_checks.py` E1-13), and the windows here are in 𝓢(ℝ, ℂ).  The witness
proves non-vacuity of the interface, not a physical state. -/
def QEIHyp.nullSharp (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) :
    QEIHyp (((-((1 / (8 * π)) * ∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)) : ℝ) : ℂ)
      fun ξ => ((vacC g ξ / 2 : ℝ) : ℂ) where
  h := fun ξ => ((-(vacC g |ξ| / 2) : ℝ) : ℂ)
  H_desdoblar := by
    rw [integral_complex_ofReal]
    congr 1
    obtain ⟨hi, he⟩ := two_integral_vacC g hg
    have h2 := integral_comp_abs (f := fun ξ => -(vacC g ξ / 2))
    beta_reduce at h2
    rw [h2, integral_neg, integral_div]
    rw [show (1 / (8 * π)) * ∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2
        = ((1 / (4 * π)) * ∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2) / 2 by field_simp; ring, ← he]
    ring
  H_integrable :=
    ((integrable_comp_abs_of_Ioi ((two_integral_vacC g hg).1.div_const 2)).neg).ofReal
  H_simetria := fun ξ => by simp only [abs_neg]
  H_positividad := fun ξ hξ => by
    show (0 : ℂ) ≤ ((-(vacC g |ξ| / 2) : ℝ) : ℂ) + ((vacC g ξ / 2 : ℝ) : ℂ)
    rw [abs_of_pos hξ, ← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero]

/-- `∫|g′|² > 0` for every Schwartz `g ≢ 0` (a Schwartz function with `g′ ≡ 0` is constant and
integrable, hence `0`). -/
theorem integral_norm_sq_deriv_pos (g : 𝓢(ℝ, ℂ)) (hne : ∃ t, g t ≠ 0) :
    0 < ∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2 := by
  obtain ⟨t₀, ht₀⟩ := hne
  have hex : ∃ t, deriv (g : ℝ → ℂ) t ≠ 0 := by
    by_contra hc
    push Not at hc
    have hconst := is_const_of_deriv_eq_zero g.differentiable hc
    have hint : Integrable (fun _ : ℝ => g t₀) :=
      g.integrable.congr (Eventually.of_forall fun t => hconst t t₀)
    rcases integrable_const_iff.mp hint with h0 | hfin
    · exact ht₀ h0
    · have h1 := measure_lt_top (volume : Measure ℝ) univ
      rw [Real.volume_univ] at h1
      exact lt_irrefl _ h1
  obtain ⟨t₁, ht₁⟩ := hex
  have hc : Continuous fun t => ‖deriv (g : ℝ → ℂ) t‖ ^ 2 :=
    ((derivCLM ℂ ℂ g).continuous.norm).pow 2
  have hi : Integrable fun t => ‖deriv (g : ℝ → ℂ) t‖ ^ 2 := by
    simpa using integrable_pow_mul_norm_sq (derivCLM ℂ ℂ g) 0
  exact integral_pos_of_integrable_nonneg_ne_zero (x := t₁) hc hi (fun t => sq_nonneg _)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht₁))

/-- **The continuum interface admits E < 0** (with a real window). -/
theorem exists_null_interface_neg :
    ∃ (g : 𝓢(ℝ, ℂ)) (E : ℂ), (∀ t, conj (g t) = g t) ∧
      Nonempty (QEIHyp E fun ξ => ((vacC g ξ / 2 : ℝ) : ℂ)) ∧ E.re < 0 := by
  obtain ⟨g, hg, hne⟩ := exists_real_window
  refine ⟨g, _, hg, ⟨QEIHyp.nullSharp g hg⟩, ?_⟩
  rw [Complex.ofReal_re]
  have := integral_norm_sq_deriv_pos g hne
  have hπ : 0 < 1 / (8 * π) := by positivity
  nlinarith

/-! ## 7. DSNEC in 1+1: the double null smearing -/

/-- The field component at a general point `(t, x)`: phases `e^{2πi(−ν t + κ x)}` (`κ = k/2π`). -/
def fieldFormAt {ι Q : Type*} (p : Q → ι → ℂ) (ν κ : ι → ℝ) (q : Q) (t x : ℝ) : LinForm ι :=
  ⟨fun k => p q k * cexpI (-(ν k * t) + κ k * x), fun k => conj (p q k) * cexpI (ν k * t - κ k * x)⟩

theorem fieldFormAt_zero {ι Q : Type*} (p : Q → ι → ℂ) (ν κ : ι → ℝ) (q : Q) (t : ℝ) :
    fieldFormAt p ν κ q t 0 = fieldForm p ν q t := by
  simp only [fieldFormAt, fieldForm, mul_zero, add_zero, sub_zero, neg_mul]

/-- **The u-component at `(t, x)` is the `x = 0` component at time `u = t − x`** (right movers
depend on u only; left movers have `nullP = 0`).  An equality of linear forms, for every
`(t, x)`: no limit, no integrability. -/
theorem fieldFormAt_null (L : ℝ) {N : ℕ} (q : Unit) (t x : ℝ) :
    fieldFormAt (nullP L : Unit → BoxMode N → ℂ) (boxNu L) (boxKc L) q t x
      = fieldForm (nullP L) (boxNu L) q (t - x) := by
  unfold fieldFormAt fieldForm
  refine congrArg₂ LinForm.mk (funext fun k => ?_) (funext fun k => ?_)
  · rcases k with ⟨m, s⟩
    cases s
    · simp only [boxKc, Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [show -(boxNu L (m, false) * t) + boxNu L (m, false) * x
        = -boxNu L (m, false) * (t - x) by ring]
    · rw [nullP_left L q (m, true) rfl, zero_mul, zero_mul]
  · rcases k with ⟨m, s⟩
    cases s
    · simp only [boxKc, Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [show boxNu L (m, false) * t - boxNu L (m, false) * x
        = boxNu L (m, false) * (t - x) by ring]
    · rw [nullP_left L q (m, true) rfl, map_zero, zero_mul, zero_mul]

theorem null_coord (u v : ℝ) : (u + v) / 2 - (v - u) / 2 = u := by ring

/-- **Average of T_uu along the null ray `v = v₀`** with affine parameter `u`
(`(t, x) = ((u+v₀)/2, (v₀−u)/2)`, so `t − x = u`, `t + x = v₀`): FH's «null» QEI is stated along
such rays (FH §4.2). -/
def nullRayEnergy {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (L : ℝ) (N : ℕ)
    (M : CCRModes (BoxMode N) A) (S : State A) (g : 𝓢(ℝ, ℂ)) (v₀ : ℝ) : ℂ :=
  ∫ u, g u ^ 2 * S.ω (∑ q, M.nord
      (fieldFormAt (nullP L) (boxNu L) (boxKc L) q ((u + v₀) / 2) ((v₀ - u) / 2))
      (fieldFormAt (nullP L) (boxNu L) (boxKc L) q ((u + v₀) / 2) ((v₀ - u) / 2)))

/-- **`nullEnergy` IS the null-ray average, on every null ray `v = v₀`**: an
equality of integrands (`fieldFormAt_null`), no limit, no integrability.  So `qei_null_box_1p1`
bounds the T_uu-average along any null ray. -/
theorem nullRayEnergy_eq {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (L : ℝ) (N : ℕ)
    (M : CCRModes (BoxMode N) A) (S : State A) (g : 𝓢(ℝ, ℂ)) (v₀ : ℝ) :
    nullRayEnergy L N M S g v₀ = nullEnergy L N M S g := by
  unfold nullRayEnergy nullEnergy energy
  simp only [fieldFormAt_null, null_coord]

/-- **The bound along every null ray `v = v₀`** (T_uu): `qei_null_box_1p1` through
`nullRayEnergy_eq`. -/
theorem qei_nullRay_box_1p1 {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L) (N : ℕ)
    (M : CCRModes (BoxMode N) A) (S : State A) (v₀ : ℝ) :
    -((1 / (8 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
      ≤ (nullRayEnergy L N M S g v₀).re ∧ (nullRayEnergy L N M S g v₀).im = 0 := by
  rw [nullRayEnergy_eq]
  exact qei_null_box_1p1 g hg hL N M S

/-- **The v-component at `(t, x)` is the `x = 0` component at time `v = t + x`** (left movers
depend on v only; right movers have `nullPv = 0`).  An equality of linear forms, for every
`(t, x)`: no limit, no integrability.  Mirror image of `fieldFormAt_null`. -/
theorem fieldFormAt_nullV (L : ℝ) {N : ℕ} (q : Unit) (t x : ℝ) :
    fieldFormAt (nullPv L : Unit → BoxMode N → ℂ) (boxNu L) (boxKc L) q t x
      = fieldForm (nullPv L) (boxNu L) q (t + x) := by
  unfold fieldFormAt fieldForm
  refine congrArg₂ LinForm.mk (funext fun k => ?_) (funext fun k => ?_)
  · rcases k with ⟨m, s⟩
    cases s
    · rw [nullPv_right L q (m, false) rfl, zero_mul, zero_mul]
    · congr 2
      simp only [boxKc, ↓reduceIte]
      ring
  · rcases k with ⟨m, s⟩
    cases s
    · rw [nullPv_right L q (m, false) rfl, map_zero, zero_mul, zero_mul]
    · congr 2
      simp only [boxKc, ↓reduceIte]
      ring

theorem null_coord_v (u v : ℝ) : (u + v) / 2 + (v - u) / 2 = v := by ring

/-- **Average of T_vv along the null ray `u = u₀`** with affine parameter `v`
(`(t, x) = ((u₀+v)/2, (v−u₀)/2)`, so `t − x = u₀`, `t + x = v`): the other family of null rays
(Fewster–Hollands 2005, §4.2: «a similar statement holds … for the right moving light ray»). -/
def nullRayEnergyV {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (L : ℝ) (N : ℕ)
    (M : CCRModes (BoxMode N) A) (S : State A) (g : 𝓢(ℝ, ℂ)) (u₀ : ℝ) : ℂ :=
  ∫ v, g v ^ 2 * S.ω (∑ q, M.nord
      (fieldFormAt (nullPv L) (boxNu L) (boxKc L) q ((u₀ + v) / 2) ((v - u₀) / 2))
      (fieldFormAt (nullPv L) (boxNu L) (boxKc L) q ((u₀ + v) / 2) ((v - u₀) / 2)))

/-- **`nullEnergyV` IS the null-ray average of T_vv, on every null ray `u = u₀`**: an equality of
integrands (`fieldFormAt_nullV`), no limit, no integrability. -/
theorem nullRayEnergyV_eq {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (L : ℝ) (N : ℕ)
    (M : CCRModes (BoxMode N) A) (S : State A) (g : 𝓢(ℝ, ℂ)) (u₀ : ℝ) :
    nullRayEnergyV L N M S g u₀ = nullEnergyV L N M S g := by
  unfold nullRayEnergyV nullEnergyV energy
  simp only [fieldFormAt_nullV, null_coord_v]

/-- **The bound along every null ray `u = u₀`** (T_vv): `qei_nullV_box_1p1` through
`nullRayEnergyV_eq`.  With `qei_nullRay_box_1p1`, both families of null rays of 1+1 Minkowski
space are covered. -/
theorem qei_nullRayV_box_1p1 {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L) (N : ℕ)
    (M : CCRModes (BoxMode N) A) (S : State A) (u₀ : ℝ) :
    -((1 / (8 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
      ≤ (nullRayEnergyV L N M S g u₀).re ∧ (nullRayEnergyV L N M S g u₀).im = 0 := by
  rw [nullRayEnergyV_eq]
  exact qei_nullV_box_1p1 g hg hL N M S

/-- **Double smeared null energy** `∫∫ du dv a(v)² g(u)² ⟨:T_uu(u, v):⟩`, with `T_uu` evaluated at
the spacetime point `(t, x) = ((u+v)/2, (v−u)/2)` through `fieldFormAt` (the field at a general
point).  The measure is `du dv` (FFK's `d²x^±`, arXiv:2111.05772, §1 «Conventions»:
`dt dx¹ = ½ dx⁺dx⁻`). -/
def dsnecEnergy {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (L : ℝ) (N : ℕ)
    (M : CCRModes (BoxMode N) A) (S : State A) (a g : 𝓢(ℝ, ℂ)) : ℂ :=
  ∫ z : ℝ × ℝ, a z.2 ^ 2 * (g z.1 ^ 2 * S.ω (∑ q, M.nord
      (fieldFormAt (nullP L) (boxNu L) (boxKc L) q ((z.1 + z.2) / 2) ((z.2 - z.1) / 2))
      (fieldFormAt (nullP L) (boxNu L) (boxKc L) q ((z.1 + z.2) / 2) ((z.2 - z.1) / 2))))

/-- **The double smearing factorises** (T_uu does not depend on v): `dsnecEnergy = (∫a²)·nullEnergy`.
Fubini WITHOUT integrability hypotheses (`integral_prod_mul`: both sides are 0 if a factor is not
integrable). -/
theorem dsnecEnergy_eq {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (L : ℝ) (N : ℕ)
    (M : CCRModes (BoxMode N) A) (S : State A) (a g : 𝓢(ℝ, ℂ)) :
    dsnecEnergy L N M S a g = (∫ v, a v ^ 2) * nullEnergy L N M S g := by
  have key : ∀ F G : ℝ → ℂ, ∫ z : ℝ × ℝ, G z.2 * F z.1 = (∫ v, G v) * ∫ u, F u := by
    intro F G
    rw [show (fun z : ℝ × ℝ => G z.2 * F z.1) = fun z => F z.1 * G z.2 from
      funext fun z => mul_comm _ _, Measure.volume_eq_prod, integral_prod_mul, mul_comm]
  unfold dsnecEnergy nullEnergy energy
  simp only [fieldFormAt_null, null_coord]
  exact key (fun u => g u ^ 2 * S.ω (∑ q, M.nord (fieldForm (nullP L) (boxNu L) q u)
    (fieldForm (nullP L) (boxNu L) q u))) (fun v => a v ^ 2)

/-- For a real `a`: `∫ a² = ∫ |a|²` (as a complex number). -/
theorem integral_sq_of_real (a : 𝓢(ℝ, ℂ)) (ha : ∀ v, conj (a v) = a v) :
    (∫ v, a v ^ 2) = ((∫ v, ‖a v‖ ^ 2 : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  congr 1
  funext v
  have hr := Complex.conj_eq_iff_re.mp (ha v)
  rw [← hr, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  push_cast
  ring

/-- **DSNEC in the box, 1+1, massless, product smearing — no physical hypothesis.**  For real
Schwartz `a`, `g`, every cut-off `N`, every CCR realisation and every state,
`∫∫ du dv a(v)² g(u)² ⟨:T_uu:⟩` is real and
`≥ −(∫|a|²)[(1/8π)∫|g′|² + (π/L)∫₀^∞ u|𝓕g(u)|² du]`.  In the continuum limit of the constant this
is the m = 0 limit of FFK's 2D formula (arXiv:2111.05772, §3.1); in 1+1 the second
smearing only multiplies by `∫a²` (FH 2005, arXiv:math-ph/0412028, §4.2, null averages). -/
theorem dsnec_box_1p1 {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (a g : 𝓢(ℝ, ℂ)) (ha : ∀ v, conj (a v) = a v) (hg : ∀ t, conj (g t) = g t) {L : ℝ}
    (hL : 0 < L) (N : ℕ) (M : CCRModes (BoxMode N) A) (S : State A) :
    -((∫ v, ‖a v‖ ^ 2) * ((1 / (8 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2))
      ≤ (dsnecEnergy L N M S a g).re ∧ (dsnecEnergy L N M S a g).im = 0 := by
  obtain ⟨h1, h2⟩ := qei_null_box_1p1 g hg hL N M S
  rw [dsnecEnergy_eq, integral_sq_of_real a ha, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have hX : 0 ≤ ∫ v, ‖a v‖ ^ 2 := integral_nonneg fun v => sq_nonneg _
  refine ⟨?_, by rw [h2, mul_zero]⟩
  have := mul_le_mul_of_nonneg_left h1 hX
  linarith

/-- `∫|a|² > 0` for a Schwartz `a ≢ 0`. -/
theorem integral_norm_sq_pos (a : 𝓢(ℝ, ℂ)) (hne : ∃ t, a t ≠ 0) : 0 < ∫ v, ‖a v‖ ^ 2 := by
  obtain ⟨t, ht⟩ := hne
  have hi : Integrable fun v => ‖a v‖ ^ 2 := by simpa using integrable_pow_mul_norm_sq a 0
  exact integral_pos_of_integrable_nonneg_ne_zero (x := t) (a.continuous.norm.pow 2) hi
    (fun v => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht))

/-- **A state with negative double-smeared null energy** satisfying `dsnec_box_1p1` (the squeezed
right mover; `a = g` a real bump). -/
theorem exists_dsnec_state_neg {N : ℕ} (hN : 0 < N) :
    ∃ (a g : 𝓢(ℝ, ℂ)) (L : ℝ) (S : State (Fock.FockAlg (BoxMode N))),
      (∀ v, conj (a v) = a v) ∧ (∀ t, conj (g t) = g t) ∧ 0 < L ∧
      -((∫ v, ‖a v‖ ^ 2) * ((1 / (8 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
          + (π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2))
        ≤ (dsnecEnergy L N (Fock.fockModes (BoxMode N)) S a g).re ∧
      (dsnecEnergy L N (Fock.fockModes (BoxMode N)) S a g).re < 0 := by
  obtain ⟨g, hg, hne⟩ := exists_real_window
  obtain ⟨L, hF, hL⟩ := ((eventually_fourier_sq_ne g hg hne).and
    (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨S, hS⟩ := null_energy_neg g hg hL hN hF
  refine ⟨g, g, L, S, hg, hg, hL, (dsnec_box_1p1 g g hg hg hL N _ S).1, ?_⟩
  rw [dsnecEnergy_eq, integral_sq_of_real g hg, Complex.re_ofReal_mul]
  exact mul_neg_of_pos_of_neg (integral_norm_sq_pos g hne) hS

end QEI
