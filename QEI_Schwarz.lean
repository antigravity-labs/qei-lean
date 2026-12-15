/-
Quantum energy inequalities (QEI): the Fewster–Hollands bound for a chiral CFT of central charge c,
in CONDITIONAL form (named interface `CFTQEIHyp`).
Only Mathlib, no local imports.  Compile ALONE:  ./compila.sh QEI_Schwarz.lean

Source abbreviation: FH = Fewster & Hollands, «Quantum energy inequalities in two-dimensional
conformal field theory», Rev. Math. Phys. 17 (2005) 577–612, arXiv:math-ph/0412028.

What is PROVED here (no `sorry`, no new `axiom`/`opaque`/`native_decide`):
* `schwarzian_reparam`: for V′ = k⁻² (the reparametrisation `reparam k`), the REAL Schwarzian
  derivative {V,v} = V‴/V′ − (3/2)(V″/V′)² (FH §2) equals −2k″/k (FH §2 with H = k²).
* `integral_sq_mul_schwarzian`: for admissible k, ∫ k²{V_k, v} dv = 2∫ k′² (integration by
  parts with no boundary term, FH §2 and, rigorously, the proof of FH Thm 4.1).
* `qei_fh_regularised`: FH's bound for admissible (regularised) windows H = k² (proof of FH
  Thm 4.1).
* **`qei_fh_window`**: FH Theorem 4.1 for windows G = g², g real, smooth, with compact support:
  ∫ g² ⟨T⟩ ≥ −(c/12π) ∫ g′².  The regularisation of FH §4 (FH Lemma 4.2 and the proof of
  FH Thm 4.1) is PROVED, not assumed, in a variant (§6 below):
  1/H = 1/(g²+ε) + (D_ε/ε) ρ(· − n), which makes the splice condition exact by construction.
* `qei_fh_static`: the static observer, −((c_L+c_R)/12π)∫g′² (FH §4.2).
* `qei_fh_gap_fe`: under the interface, the Fewster–Eveson-type value −(c/8π)∫g′² is NEVER reached
  (strict gap, factor 3/2): so a witness reaching −(1/8π)∫g′² (e.g. `QEIHyp.nullSharp` of
  QEI_Null.lean, c = 1) is not the T_uu-energy of any vector satisfying FH's hypotheses.
* Non-vacuity and sharpness INSIDE the interface: `CFTQEIHyp.trivial` (E = 0),
  `CFTQEIHyp.coherent` (FH's formula ⟨T⟩ = (c/12π) φ″/φ for ψ = U(ρ)⁻¹Ω, proof of FH
  Lemma 4.3; the hypotheses H_P are PROVED by a ground-state identity),
  **`exists_cft_interface_neg`** (with an ADMISSIBLE profile φ = k, i.e. one that comes from a
  diffeomorphism of the compactified light ray (FH §2), and a compactly supported window g = χk,
  E(g²) = −(c/12π)∫k′² < 0), `qei_fh_attained` and `qei_fh_const_optimal` (c/12π cannot be
  improved under these hypotheses, for admissible windows k²).
* Physical energy functional: `physE T H = ∫ H T` (Bochner).  For an INTEGRABLE density T (FH:
  ⟨T(v)⟩_ψ = O(v⁻⁴), FH §3.3) `physE_lineal` and `physE_decay` PROVE the fields `H_lineal` (on
  BOUNDED continuous windows) and `H_decay`; `CFTQEIHyp.ofDensity` builds the interface from
  T ∈ L¹ plus the two physical fields only.  `physE_not_lineal_all` (counterexample
  T = (1+v²)⁻¹) shows why `H_lineal` must be restricted to bounded windows: linearity on ALL
  continuous windows is FALSE for physE.
* The negative-energy witness through `ofDensity`: `coherentE_eq_physE`
  (`coherentE c φ = physE ((c/12π) φ″/φ)`), `CFTQEIHyp.coherentOfDensity` and
  **`exists_cft_density_neg`**: a continuous compactly supported density T = (c/12π) k″/k with k
  admissible, the interface built by `ofDensity`, and ∫ g² T = −(c/12π)∫k′² < 0.
* Optimality for smooth compactly supported windows (§11): **`exists_cft_window_below`** and
  **`qei_fh_window_optimal`**: for every c′ < c there are E satisfying `CFTQEIHyp c` (built by
  `ofDensity`) and g smooth with compact support such that E(g²) < −(c′/12π)∫g′²; so the
  constant of `qei_fh_window` cannot be improved inside the interface.  The window is g = χ_ℓ k
  with χ_ℓ(v) = χ(v/ℓ) a dilated cut-off (`winCutoff`): ∫ g′² = ∫ k′² + κ²(∫χ′²)/ℓ
  (`integral_deriv_winCutoff_scaled_sq`).

What is ASSUMED (fields of `CFTQEIHyp`, each with its place in FH, see the docstring of
`CFTQEIHyp`): the transformation law with the Schwarzian (H_transform), positivity of the
transformed momentum (H_P), decay (H_decay), linearity of E on BOUNDED continuous windows
(H_lineal), c > 0 (H_carga).  H_lineal and H_decay are not physics: they hold for every
E = physE T with T ∈ L¹ (PROVED, `CFTQEIHyp.ofDensity`).  `H_transform` + `H_P` with a free
`Ptrans` are EQUIVALENT to «E(k²) ≥ −(c/24π)∫k²{V_k} for admissible k»: all the physics is there,
as with `QEIHyp` in the base (so `qei_fh_regularised` is the hypothesis plus one integration by
parts; the content of this file is the regularisation in `qei_fh_window`).  Lean does NOT prove that any
concrete CFT (not even the free boson) satisfies the interface: that is FH's theorem (Prop. 3.1,
Lemma 4.2) and needs unitary representations of Diff₊(S¹)~, which Mathlib does not have.  The
witness `CFTQEIHyp.coherent` is a function that satisfies the interface; that, for ADMISSIBLE φ,
it is the energy of a STATE of a CFT is FH (proof of Lemma 4.3), cited.  `c > 0` is a parameter of
the interface: unitary CFTs only have the c values of the FQS/GKO classification (FH §5.1);
nothing about specific theories (Majorana fermion, minimal models) is in Lean.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter Topology
open scoped Real ContDiff

noncomputable section

namespace QEI.FH

/-! ## 1. Calculus on the line -/

theorem contDiff_deriv_of_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

theorem differentiable_of_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  (contDiff_infty_iff_deriv.mp hf).1

/-- `∫ f′ = 0` for a smooth `f` with compact support. -/
theorem integral_deriv_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ v, deriv f v = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => ((differentiable_of_smooth hf) x).hasDerivAt)
    ((contDiff_deriv_of_smooth hf).continuous.integrable_of_hasCompactSupport hc.deriv)
    (hf.continuous.integrable_of_hasCompactSupport hc)

/-- Integration by parts without boundary terms: `∫ k k″ = −∫ k′²` when `k′` has compact support
(`k` itself need not: it may tend to a constant). -/
theorem integral_mul_deriv_deriv {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hc : HasCompactSupport (deriv k)) :
    ∫ v, k v * deriv (deriv k) v = -∫ v, deriv k v ^ 2 := by
  have hk1 := differentiable_of_smooth hk
  have hk' := contDiff_deriv_of_smooth hk
  have hk2 := differentiable_of_smooth hk'
  have hk'' := contDiff_deriv_of_smooth hk'
  have hf : ContDiff ℝ ∞ (fun v => k v * deriv k v) := hk.mul hk'
  have hfc : HasCompactSupport (fun v => k v * deriv k v) := hc.mul_left
  have hd : ∀ v, deriv (fun v => k v * deriv k v) v
      = deriv k v ^ 2 + k v * deriv (deriv k) v := fun v => by
    have h : HasDerivAt (fun v => k v * deriv k v)
        (deriv k v * deriv k v + k v * deriv (deriv k) v) v :=
      (hk1 v).hasDerivAt.mul (hk2 v).hasDerivAt
    rw [h.deriv]; ring
  have h0 := integral_deriv_eq_zero hf hfc
  simp only [hd] at h0
  have i1 : Integrable fun v => deriv k v ^ 2 := by
    have : HasCompactSupport fun v => deriv k v * deriv k v := hc.mul_left
    refine ((hk'.continuous.mul hk'.continuous).integrable_of_hasCompactSupport this).congr ?_
    exact Eventually.of_forall fun v => by simp [sq]
  have i2 : Integrable fun v => k v * deriv (deriv k) v :=
    (hk.continuous.mul hk''.continuous).integrable_of_hasCompactSupport hc.deriv.mul_left
  rw [integral_add i1 i2] at h0
  linarith

/-! ## 2. The Schwarzian derivative of the reparametrisation V′ = k⁻² -/

/-- Real Schwarzian derivative `{V,v} = V‴/V′ − (3/2)(V″/V′)²` (FH §2). -/
def schwarzian (V : ℝ → ℝ) (v : ℝ) : ℝ :=
  iteratedDeriv 3 V v / deriv V v - (3 / 2) * (iteratedDeriv 2 V v / deriv V v) ^ 2

/-- The reparametrisation with `V′ = k⁻²`, i.e. `V′ = H⁻¹` for `H = k²` (FH §2). -/
def reparam (k : ℝ → ℝ) (v : ℝ) : ℝ := ∫ w in (0 : ℝ)..v, (k w)⁻¹ ^ 2

theorem deriv_reparam {k : ℝ → ℝ} (hk : Continuous k) (hpos : ∀ v, 0 < k v) :
    deriv (reparam k) = fun v => (k v)⁻¹ ^ 2 := by
  funext v
  exact Continuous.deriv_integral _ ((hk.inv₀ fun w => (hpos w).ne').pow 2) 0 v

theorem hasDerivAt_inv_sq {k : ℝ → ℝ} (hk : Differentiable ℝ k) (hpos : ∀ v, 0 < k v) (v : ℝ) :
    HasDerivAt (fun v => (k v)⁻¹ ^ 2) (-2 * deriv k v / k v ^ 3) v := by
  have h := ((hk v).hasDerivAt.pow 2).inv (pow_ne_zero 2 (hpos v).ne')
  have e : (fun v => (k v)⁻¹ ^ 2) = fun v => (k v ^ 2)⁻¹ := funext fun v => inv_pow (k v) 2
  rw [e]
  convert h using 1
  have := (hpos v).ne'
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem hasDerivAt_W1 {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hpos : ∀ v, 0 < k v) (v : ℝ) :
    HasDerivAt (fun v => -2 * deriv k v / k v ^ 3)
      (-2 * deriv (deriv k) v / k v ^ 3 + 6 * deriv k v ^ 2 / k v ^ 4) v := by
  have hk1 := differentiable_of_smooth hk
  have hk2 := differentiable_of_smooth (contDiff_deriv_of_smooth hk)
  have h := ((hk2 v).hasDerivAt.const_mul (-2)).div ((hk1 v).hasDerivAt.pow 3)
    (pow_ne_zero 3 (hpos v).ne')
  convert h using 1
  have := (hpos v).ne'
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- **The Schwarzian of `V = reparam k` is `−2k″/k`** (FH §2 with H = k²;
checked symbolically in comprobaciones/ext_diseno.py, X1). -/
theorem schwarzian_reparam {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hpos : ∀ v, 0 < k v) (v : ℝ) :
    schwarzian (reparam k) v = -2 * deriv (deriv k) v / k v := by
  have hk1 := differentiable_of_smooth hk
  have h1 : deriv (reparam k) = fun v => (k v)⁻¹ ^ 2 := deriv_reparam hk.continuous hpos
  have h2 : deriv (deriv (reparam k)) = fun v => -2 * deriv k v / k v ^ 3 := by
    rw [h1]; funext w; exact (hasDerivAt_inv_sq hk1 hpos w).deriv
  have h3 : deriv (deriv (deriv (reparam k))) v
      = -2 * deriv (deriv k) v / k v ^ 3 + 6 * deriv k v ^ 2 / k v ^ 4 := by
    rw [h2]; exact (hasDerivAt_W1 hk hpos v).deriv
  have i2 : iteratedDeriv 2 (reparam k) = deriv (deriv (reparam k)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have i3 : iteratedDeriv 3 (reparam k) = deriv (deriv (deriv (reparam k))) := by
    rw [iteratedDeriv_succ, i2]
  rw [schwarzian, i3, i2, h3, h2, h1]
  have := (hpos v).ne'
  field_simp
  ring

/-! ## 3. Admissible windows and the integrated anomaly -/

/-- **Admissible regularised window** `H = k²` (FH Lemma 4.2): `k` smooth, `k > 0`,
`k = κ` outside a compact set, and the splice condition `∫ (k⁻² − κ⁻²) = 0`, i.e. `V = reparam k`
is `v/κ² + const` with the SAME constant at both ends.  These are the conditions under which FH
obtain a diffeomorphism of the compactified light ray (FH §2); they restrict where
`H_transform` is applied.  (The integrand is continuous with compact support, so the Bochner
integral is a genuine integral: no «non-integrable ⇒ 0» loophole.) -/
def Admissible (k : ℝ → ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ContDiff ℝ ∞ k ∧ (∀ v, 0 < k v) ∧ HasCompactSupport (fun v => k v - κ) ∧
    ∫ v, ((k v)⁻¹ ^ 2 - κ⁻¹ ^ 2) = 0

theorem Admissible.smooth {k : ℝ → ℝ} (hk : Admissible k) : ContDiff ℝ ∞ k := by
  obtain ⟨_, _, h, _⟩ := hk; exact h

theorem Admissible.pos {k : ℝ → ℝ} (hk : Admissible k) : ∀ v, 0 < k v := by
  obtain ⟨_, _, _, h, _⟩ := hk; exact h

theorem Admissible.deriv_hasCompactSupport {k : ℝ → ℝ} (hk : Admissible k) :
    HasCompactSupport (deriv k) := by
  obtain ⟨κ, _, _, _, hc, _⟩ := hk
  have e : deriv (fun v => k v - κ) = deriv k := funext fun v => deriv_sub_const κ
  rw [← e]; exact hc.deriv

theorem Admissible.integrable_deriv_sq {k : ℝ → ℝ} (hk : Admissible k) :
    Integrable fun v => deriv k v ^ 2 := by
  have hc := hk.deriv_hasCompactSupport
  have hk' := contDiff_deriv_of_smooth hk.smooth
  have : HasCompactSupport fun v => deriv k v * deriv k v := hc.mul_left
  refine ((hk'.continuous.mul hk'.continuous).integrable_of_hasCompactSupport this).congr ?_
  exact Eventually.of_forall fun v => by simp [sq]

/-- **The integrated anomaly**: `∫ k²{V_k, v} = 2∫ k′²` for admissible `k` (FH §2; the
integration by parts has no boundary term because `k′` has compact support, as in the proof of
FH Thm 4.1; numerically comprobaciones/ext_diseno.py, X2). -/
theorem integral_sq_mul_schwarzian {k : ℝ → ℝ} (hk : Admissible k) :
    ∫ v, k v ^ 2 * schwarzian (reparam k) v = 2 * ∫ v, deriv k v ^ 2 := by
  have hpos := hk.pos
  have e : ∀ v, k v ^ 2 * schwarzian (reparam k) v = -2 * (k v * deriv (deriv k) v) := by
    intro v
    rw [schwarzian_reparam hk.smooth hpos v]
    have := (hpos v).ne'
    field_simp
  simp only [e]
  rw [integral_const_mul, integral_mul_deriv_deriv hk.smooth hk.deriv_hasCompactSupport]
  ring

/-! ## 4. The interface (FH's physical input) and the bound for admissible windows -/

/-- **Interface `CFTQEIHyp c E`** — FH's physical input for ONE chiral component of stress-energy
of central charge `c`, and ONE fixed vector ψ; `E H` stands for `∫ H(v) ⟨T(v)⟩_ψ dv`.
* `Ptrans`      — `⟨P⟩` in the transformed vector ψ_V.
* `H_carga`     — `c > 0` (FH §3.3, axiom A.1).
* `H_lineal`    — `E` is linear on BOUNDED continuous windows.  For `E = physE T = ∫ H T` with
  `T ∈ L¹` this is PROVED (`physE_lineal`; FH: ⟨T(v)⟩_ψ = O(v⁻⁴), FH §3.3).  It is NOT
  required on all continuous windows: that would be FALSE for physE as soon as `T` is not
  compactly supported (`physE_not_lineal_all`).  The proof of `qei_fh_window`
  only uses bounded windows (g², 1, g² + ε, η(· − n) ∈ [0, 1)).
* `H_transform` — transformation law with the Schwarzian (FH §2) integrated against an
  admissible window, after the change of variable `V` (FH §2); it includes that the
  diffeomorphism is implemented by a unitary (FH Prop. 3.1).  HYPOTHESIS.
* `H_P`         — positivity of the momentum in ψ_V (FH §2; FH §3.3, axiom A.3).
  HYPOTHESIS.
* `H_decay`     — `E(η(· − n)) → 0` for continuous compactly supported `η` (⟨T(v)⟩_ψ = O(v⁻⁴),
  FH §3.3, used in the proof of FH Thm 4.1).  For `E = physE T` with `T ∈ L¹` it is PROVED
  (`physE_decay`, dominated convergence).
`CFTQEIHyp.ofDensity` builds the interface from `T ∈ L¹` and the two physical fields only. -/
structure CFTQEIHyp (c : ℝ) (E : (ℝ → ℝ) → ℝ) where
  /-- `⟨P⟩_{ψ_V}` -/
  Ptrans : (ℝ → ℝ) → ℝ
  H_carga : 0 < c
  H_lineal : ∀ F G : ℝ → ℝ, Continuous F → Continuous G → (∃ C, ∀ v, |F v| ≤ C) →
    (∃ C, ∀ v, |G v| ≤ C) → ∀ b : ℝ, E (F + b • G) = E F + b * E G
  H_transform : ∀ k, Admissible k →
    E (fun v => k v ^ 2) = Ptrans k - c / (24 * π) * ∫ v, k v ^ 2 * schwarzian (reparam k) v
  H_P : ∀ k, Admissible k → 0 ≤ Ptrans k
  H_decay : ∀ η : ℝ → ℝ, Continuous η → HasCompactSupport η →
    Tendsto (fun n : ℕ => E (fun v => η (v - n))) atTop (𝓝 0)

/-- **FH's bound for admissible (regularised) windows** `H = k²` (proof of FH Thm 4.1):
`E(k²) ≥ −(c/12π)∫ k′²`.  CONDITIONAL and short: it is `H_transform` + `H_P` plus the integrated
anomaly `integral_sq_mul_schwarzian` (one integration by parts).  The non-trivial step of this file is
`qei_fh_window` (the regularisation). -/
theorem qei_fh_regularised {c : ℝ} {E : (ℝ → ℝ) → ℝ} (H : CFTQEIHyp c E) {k : ℝ → ℝ}
    (hk : Admissible k) :
    -(c / (12 * π)) * ∫ v, deriv k v ^ 2 ≤ E (fun v => k v ^ 2) := by
  rw [H.H_transform k hk, integral_sq_mul_schwarzian hk]
  have hP := H.H_P k hk
  have e : c / (24 * π) * (2 * ∫ v, deriv k v ^ 2) = c / (12 * π) * ∫ v, deriv k v ^ 2 := by
    field_simp; ring
  rw [e]
  linarith

/-! ## 5. A fixed plateau ρ ≥ 0, ∫ρ = 1, supported in [−1, 1] -/

theorem exists_bump : ∃ β : ℝ → ℝ, tsupport β ⊆ Icc (-1) 1 ∧ HasCompactSupport β ∧
    ContDiff ℝ ∞ β ∧ range β ⊆ Icc 0 1 ∧ β 0 = 1 :=
  exists_contDiff_tsupport_subset (n := ⊤) (Icc_mem_nhds (by norm_num) (by norm_num))

/-- A smooth bump with values in `[0, 1]`, `= 1` at 0, supported in `[−1, 1]`. -/
def bump : ℝ → ℝ := exists_bump.choose

theorem bump_tsupport : tsupport bump ⊆ Icc (-1) 1 := exists_bump.choose_spec.1
theorem bump_hasCompactSupport : HasCompactSupport bump := exists_bump.choose_spec.2.1
theorem bump_smooth : ContDiff ℝ ∞ bump := exists_bump.choose_spec.2.2.1
theorem bump_mem (v : ℝ) : bump v ∈ Icc (0 : ℝ) 1 :=
  exists_bump.choose_spec.2.2.2.1 (mem_range_self v)
theorem bump_nonneg (v : ℝ) : 0 ≤ bump v := (bump_mem v).1
theorem bump_zero : bump 0 = 1 := exists_bump.choose_spec.2.2.2.2

theorem bump_eq_zero {v : ℝ} (hv : v ∉ Icc (-1 : ℝ) 1) : bump v = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hv (bump_tsupport h)

theorem deriv_bump_eq_zero {v : ℝ} (hv : v ∉ Icc (-1 : ℝ) 1) : deriv bump v = 0 :=
  deriv_of_notMem_tsupport fun h => hv (bump_tsupport h)

theorem integral_bump_pos : 0 < ∫ v, bump v :=
  bump_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero bump_hasCompactSupport
    bump_nonneg (x := 0) (by rw [bump_zero]; norm_num)

/-- The plateau `ρ = bump / ∫ bump`: smooth, `ρ ≥ 0`, `∫ ρ = 1`, supported in `[−1, 1]`. -/
def plateau (v : ℝ) : ℝ := bump v / ∫ w, bump w

theorem plateau_smooth : ContDiff ℝ ∞ plateau := bump_smooth.div_const _

theorem plateau_nonneg (v : ℝ) : 0 ≤ plateau v :=
  div_nonneg (bump_nonneg v) integral_bump_pos.le

theorem integral_plateau : ∫ v, plateau v = 1 := by
  unfold plateau
  rw [integral_div, div_self integral_bump_pos.ne']

theorem plateau_eq_zero {v : ℝ} (hv : v ∉ Icc (-1 : ℝ) 1) : plateau v = 0 := by
  rw [plateau, bump_eq_zero hv, zero_div]

theorem deriv_plateau_eq_zero {v : ℝ} (hv : v ∉ Icc (-1 : ℝ) 1) : deriv plateau v = 0 := by
  have e : deriv plateau = fun v => deriv bump v / ∫ w, bump w := by
    funext w
    exact ((differentiable_of_smooth bump_smooth w).hasDerivAt.div_const _).deriv
  rw [e]; simp [deriv_bump_eq_zero hv]

theorem plateau_hasCompactSupport : HasCompactSupport plateau :=
  HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun _ hv => plateau_eq_zero hv

theorem integrable_plateau : Integrable plateau :=
  plateau_smooth.continuous.integrable_of_hasCompactSupport plateau_hasCompactSupport

theorem integrable_deriv_plateau_sq : Integrable fun v => deriv plateau v ^ 2 := by
  have hc : HasCompactSupport fun v => deriv plateau v ^ 2 :=
    HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun _ hv => by
      simp [deriv_plateau_eq_zero hv]
  exact ((contDiff_deriv_of_smooth plateau_smooth).continuous.pow 2).integrable_of_hasCompactSupport hc

/-! ## 6. The regularised window (a variant of FH Lemma 4.2)

For a window `g` (smooth, compact support), `ε > 0` and a shift `n`:
`1/H = W := 1/(g²+ε) + (D_ε/ε) ρ(· − n)` with `D_ε = ∫ g²/(g²+ε)`, and `k = H^{1/2} = W^{-1/2}`.
The splice `∫(W − 1/ε) = −D_ε/ε + D_ε/ε = 0` holds EXACTLY for every `n` (no dilation, no
intermediate value theorem).  When the supports of `g` and `ρ(· − n)` are disjoint,
`H = g² + ε(1 − η(· − n))` with `η = D_ε ρ/(1 + D_ε ρ) ∈ [0, 1)`: FH's form (proof of FH Thm 4.1). -/

/-- `D_ε = ∫ g²/(g²+ε)`. -/
def regD (g : ℝ → ℝ) (ε : ℝ) : ℝ := ∫ v, g v ^ 2 / (g v ^ 2 + ε)

/-- `W = 1/H = 1/(g²+ε) + (D_ε/ε) ρ(· − n)`. -/
def regW (g : ℝ → ℝ) (ε n : ℝ) (v : ℝ) : ℝ := (g v ^ 2 + ε)⁻¹ + regD g ε / ε * plateau (v - n)

/-- `k = √H = W^{-1/2}`. -/
def regK (g : ℝ → ℝ) (ε n : ℝ) (v : ℝ) : ℝ := (Real.sqrt (regW g ε n v))⁻¹

/-- `η = D_ε ρ/(1 + D_ε ρ)`. -/
def regEta (g : ℝ → ℝ) (ε : ℝ) (v : ℝ) : ℝ := regD g ε * plateau v / (1 + regD g ε * plateau v)

section Reg

variable {g : ℝ → ℝ} {ε : ℝ}

theorem regD_nonneg (hε : 0 < ε) : 0 ≤ regD g ε :=
  integral_nonneg fun v => div_nonneg (sq_nonneg _) (by positivity)

theorem hasCompactSupport_ratio (hgc : HasCompactSupport g) :
    HasCompactSupport fun v => g v ^ 2 / (g v ^ 2 + ε) :=
  hgc.comp_left (g := fun x => x ^ 2 / (x ^ 2 + ε)) (by simp)

theorem integrable_ratio (hg : Continuous g) (hgc : HasCompactSupport g) (hε : 0 < ε) :
    Integrable fun v => g v ^ 2 / (g v ^ 2 + ε) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (hasCompactSupport_ratio hgc)
  exact (hg.pow 2).div ((hg.pow 2).add continuous_const) fun v => by positivity

/-- `D_ε ≤ |tsupport g|` (uniformly in ε). -/
theorem regD_le (hg : Continuous g) (hgc : HasCompactSupport g) (hε : 0 < ε) :
    regD g ε ≤ volume.real (tsupport g) := by
  have hs : MeasurableSet (tsupport g) := (isClosed_tsupport g).measurableSet
  rw [← integral_indicator_one hs]
  refine integral_mono (integrable_ratio hg hgc hε)
    ((continuousOn_const.integrableOn_compact hgc.isCompact).integrable_indicator hs) fun v => ?_
  by_cases hv : v ∈ tsupport g
  · rw [indicator_of_mem hv, Pi.one_apply]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  · rw [indicator_of_notMem hv, image_eq_zero_of_notMem_tsupport hv]
    simp

theorem regW_pos (hε : 0 < ε) (n v : ℝ) : 0 < regW g ε n v := by
  unfold regW
  have := regD_nonneg (g := g) hε
  have := plateau_nonneg (v - n)
  positivity

theorem regW_smooth (hg : ContDiff ℝ ∞ g) (hε : 0 < ε) (n : ℝ) : ContDiff ℝ ∞ (regW g ε n) := by
  unfold regW
  refine ContDiff.add ?_ ?_
  · exact ((hg.pow 2).add contDiff_const).inv fun v => by positivity
  · exact contDiff_const.mul (plateau_smooth.comp (contDiff_id.sub contDiff_const))

theorem regK_smooth (hg : ContDiff ℝ ∞ g) (hε : 0 < ε) (n : ℝ) : ContDiff ℝ ∞ (regK g ε n) := by
  unfold regK
  exact ((regW_smooth hg hε n).sqrt fun v => (regW_pos hε n v).ne').inv
    fun v => (Real.sqrt_pos.mpr (regW_pos hε n v)).ne'

theorem regK_pos (hε : 0 < ε) (n v : ℝ) : 0 < regK g ε n v := by
  unfold regK
  exact inv_pos.mpr (Real.sqrt_pos.mpr (regW_pos hε n v))

theorem regK_inv_sq (hε : 0 < ε) (n v : ℝ) : (regK g ε n v)⁻¹ ^ 2 = regW g ε n v := by
  unfold regK
  rw [inv_inv, Real.sq_sqrt (regW_pos hε n v).le]

theorem regK_sq (hε : 0 < ε) (n v : ℝ) : regK g ε n v ^ 2 = (regW g ε n v)⁻¹ := by
  unfold regK
  rw [inv_pow, Real.sq_sqrt (regW_pos hε n v).le]

/-- **The regularised window is admissible** (FH Lemma 4.2 (2)-(3), in the variant of §6), with
`κ = √ε`, for every shift `n`. -/
theorem regK_admissible (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hε : 0 < ε) (n : ℝ) :
    Admissible (regK g ε n) := by
  refine ⟨Real.sqrt ε, Real.sqrt_pos.mpr hε, regK_smooth hg hε n, regK_pos hε n, ?_, ?_⟩
  · refine HasCompactSupport.intro (hgc.isCompact.union (isCompact_Icc (a := n - 1) (b := n + 1)))
      fun v hv => ?_
    have h1 : g v = 0 := image_eq_zero_of_notMem_tsupport fun h => hv (Or.inl h)
    have h2 : plateau (v - n) = 0 := plateau_eq_zero fun h => hv (Or.inr ⟨by linarith [h.1],
      by linarith [h.2]⟩)
    simp only [regK, regW, h1, h2]
    simp [Real.sqrt_inv]
  · have e : ∀ v, (regK g ε n v)⁻¹ ^ 2 - (Real.sqrt ε)⁻¹ ^ 2
        = -(1 / ε) * (g v ^ 2 / (g v ^ 2 + ε)) + regD g ε / ε * plateau (v - n) := by
      intro v
      rw [regK_inv_sq hε, inv_pow, Real.sq_sqrt hε.le, regW]
      have : 0 < g v ^ 2 + ε := by positivity
      field_simp
      ring
    simp only [e]
    rw [integral_add ((integrable_ratio hg.continuous hgc hε).const_mul _)
        ((integrable_plateau.comp_sub_right n).const_mul _),
      integral_const_mul, integral_const_mul, integral_sub_right_eq_self (fun v => plateau v) n,
      integral_plateau, ← regD]
    field_simp
    ring

/-- Pointwise derivative bound for the regularised window when the supports are disjoint
(proof of FH Thm 4.1, with an O(ε) remainder instead of FH's dilation):
`(k′)² ≤ (g′)² + (ε D_ε²/4) ρ′(· − n)²`. -/
theorem regK_deriv_sq_le (hg : ContDiff ℝ ∞ g) (hε : 0 < ε) (n : ℝ)
    (hdisj : ∀ v, v - n ∈ Icc (-1 : ℝ) 1 → v ∉ tsupport g) (v : ℝ) :
    deriv (regK g ε n) v ^ 2
      ≤ deriv g v ^ 2 + ε * regD g ε ^ 2 / 4 * deriv plateau (v - n) ^ 2 := by
  set D := regD g ε with hD
  have hD0 : 0 ≤ D := regD_nonneg hε
  have hg1 := differentiable_of_smooth hg
  have hp1 := differentiable_of_smooth plateau_smooth
  set w := regW g ε n v with hw
  have hwpos : 0 < w := regW_pos hε n v
  set S := g v ^ 2 + ε with hS
  have hSpos : 0 < S := by positivity
  set w' := -(2 * g v * deriv g v) / S ^ 2 + D / ε * deriv plateau (v - n) with hw'
  have hW : HasDerivAt (regW g ε n) w' v := by
    have ha : HasDerivAt (fun v => (g v ^ 2 + ε)⁻¹) (-(2 * g v * deriv g v) / S ^ 2) v := by
      have h := (((hg1 v).hasDerivAt.pow 2).add_const ε).inv hSpos.ne'
      convert h using 1
      simp only [hS, Pi.pow_apply]
      push_cast
      ring
    have hb : HasDerivAt (fun v => D / ε * plateau (v - n)) (D / ε * deriv plateau (v - n)) v :=
      ((hp1 (v - n)).hasDerivAt.comp_sub_const v n).const_mul (D / ε)
    exact ha.add hb
  have hK : HasDerivAt (regK g ε n)
      (-(w' / (2 * Real.sqrt w)) / Real.sqrt w ^ 2) v := by
    have h := (hW.sqrt hwpos.ne').inv (Real.sqrt_pos.mpr hwpos).ne'
    exact h
  rw [hK.deriv]
  have hsq : Real.sqrt w ^ 2 = w := Real.sq_sqrt hwpos.le
  have hs0 : 0 < Real.sqrt w := Real.sqrt_pos.mpr hwpos
  have hform : (-(w' / (2 * Real.sqrt w)) / Real.sqrt w ^ 2) ^ 2 = w' ^ 2 / (4 * w ^ 3) := by
    clear_value w w' S D
    generalize Real.sqrt w = s at hsq hs0 ⊢
    rw [← hsq]
    field_simp
    ring
  rw [hform]
  by_cases hA : v - n ∈ Icc (-1 : ℝ) 1
  · -- on the plateau: g = g′ = 0 there
    have hnot := hdisj v hA
    have g0 : g v = 0 := image_eq_zero_of_notMem_tsupport hnot
    have g1 : deriv g v = 0 := deriv_of_notMem_tsupport hnot
    have hwge : ε⁻¹ ≤ w := by
      simp only [hw, regW, g0]
      have := plateau_nonneg (v - n)
      have : 0 ≤ D / ε * plateau (v - n) := by positivity
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      linarith
    have hw'e : w' = D / ε * deriv plateau (v - n) := by simp [hw', g0]
    rw [hw'e, g1]
    have hw3 : ε⁻¹ ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (by positivity) hwge 3
    have key : (D / ε * deriv plateau (v - n)) ^ 2 / (4 * w ^ 3)
        ≤ (D / ε * deriv plateau (v - n)) ^ 2 / (4 * ε⁻¹ ^ 3) := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have e2 : (D / ε * deriv plateau (v - n)) ^ 2 / (4 * ε⁻¹ ^ 3)
        = ε * D ^ 2 / 4 * deriv plateau (v - n) ^ 2 := by
      field_simp
    nlinarith [key, e2]
  · -- off the plateau: ρ(· − n) = ρ′(· − n) = 0 there
    have p0 : plateau (v - n) = 0 := plateau_eq_zero hA
    have p1 : deriv plateau (v - n) = 0 := deriv_plateau_eq_zero hA
    have hwe : w = S⁻¹ := by simp [hw, regW, p0, hS]
    have hw'e : w' = -(2 * g v * deriv g v) / S ^ 2 := by simp [hw', p1]
    rw [hwe, hw'e, p1]
    have e3 : (-(2 * g v * deriv g v) / S ^ 2) ^ 2 / (4 * S⁻¹ ^ 3)
        = g v ^ 2 * deriv g v ^ 2 / S := by
      field_simp
      ring
    rw [e3]
    have : g v ^ 2 * deriv g v ^ 2 / S ≤ deriv g v ^ 2 := by
      rw [div_le_iff₀ hSpos]
      nlinarith [sq_nonneg (deriv g v), hε]
    simpa using this

/-- With disjoint supports the regularised window is FH's `H = g² + ε − ε η(· − n)`
(proof of FH Thm 4.1). -/
theorem regK_sq_eq (hε : 0 < ε) (n : ℝ) (hdisj : ∀ v, v - n ∈ Icc (-1 : ℝ) 1 → v ∉ tsupport g)
    (v : ℝ) : regK g ε n v ^ 2 = g v ^ 2 + ε - ε * regEta g ε (v - n) := by
  rw [regK_sq hε]
  have hD0 : 0 ≤ regD g ε := regD_nonneg hε
  by_cases hA : v - n ∈ Icc (-1 : ℝ) 1
  · have g0 : g v = 0 := image_eq_zero_of_notMem_tsupport (hdisj v hA)
    simp only [regW, regEta, g0]
    have := plateau_nonneg (v - n)
    have : 0 < 1 + regD g ε * plateau (v - n) := by positivity
    field_simp
    ring
  · have p0 : plateau (v - n) = 0 := plateau_eq_zero hA
    simp [regW, regEta, p0]

theorem regEta_continuous (hε : 0 < ε) : Continuous (regEta g ε) := by
  unfold regEta
  have hD0 : 0 ≤ regD g ε := regD_nonneg hε
  refine (continuous_const.mul plateau_smooth.continuous).div
    (continuous_const.add (continuous_const.mul plateau_smooth.continuous)) fun v => ?_
  have := plateau_nonneg v
  positivity

theorem regEta_hasCompactSupport : HasCompactSupport (regEta g ε) :=
  plateau_hasCompactSupport.comp_left (g := fun x => regD g ε * x / (1 + regD g ε * x)) (by simp)

/-- `0 ≤ η < 1`; in particular `|η| ≤ 1`: `η(· − n)` is a BOUNDED window, as `H_lineal` requires. -/
theorem regEta_abs_le_one (hε : 0 < ε) (v : ℝ) : |regEta g ε v| ≤ 1 := by
  have hD0 : 0 ≤ regD g ε := regD_nonneg hε
  have hp := plateau_nonneg v
  have h0 : 0 ≤ regD g ε * plateau v := mul_nonneg hD0 hp
  unfold regEta
  rw [abs_of_nonneg (div_nonneg h0 (by linarith)), div_le_one (by linarith)]
  linarith

end Reg

/-! ## 7. FH Theorem 4.1 for windows G = g² (the regularisation proved) -/

/-- **FH Theorem 4.1 for windows `G = g²`, `g` real, smooth, compactly supported**
(FH Thm 4.1): under the interface, `∫ g² ⟨T⟩_ψ ≥ −(c/12π) ∫ g′²`.  The regularisation of FH §4
is PROVED here (variant of §6): for `ε > 0` and large `n`, `H = k²` with `k = regK g ε n`
admissible; `E(H) = E(g²) + ε E(1) − ε E(η(· − n))` by linearity (proof of FH Thm 4.1, our `E(1)` is
FH's `⟨P⟩_ψ`); `∫ k′² ≤ ∫ g′² + (ε D_ε²/4)∫ρ′²`, `D_ε ≤ |supp g|`; `n → ∞` by `H_decay`
(proof of FH Thm 4.1); then `ε → 0`.  Only `G = g²` is treated: then `G′²/(4(G+ε)) ≤ g′²` pointwise and
FH's Corollary A.2 is not needed. -/
theorem qei_fh_window {c : ℝ} {E : (ℝ → ℝ) → ℝ} (H : CFTQEIHyp c E) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    -(c / (12 * π)) * ∫ v, deriv g v ^ 2 ≤ E (fun v => g v ^ 2) := by
  have hc : 0 < c := H.H_carga
  have hc12 : 0 ≤ c / (12 * π) := by positivity
  set A := ∫ v, deriv g v ^ 2 with hA
  set C := ∫ v, deriv plateau v ^ 2 with hCdef
  have hC : 0 ≤ C := integral_nonneg fun v => sq_nonneg _
  set Vg := volume.real (tsupport g) with hVg
  have hg' := contDiff_deriv_of_smooth hg
  have hgsq : Integrable fun v => deriv g v ^ 2 := by
    have : HasCompactSupport fun v => deriv g v * deriv g v := hgc.deriv.mul_left
    refine ((hg'.continuous.mul hg'.continuous).integrable_of_hasCompactSupport this).congr ?_
    exact Eventually.of_forall fun v => by simp [sq]
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  -- every window used below is BOUNDED (H_lineal only speaks of bounded windows)
  have hcs2 : HasCompactSupport (fun x => g x ^ 2) := hgc.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have hco2 : Continuous (fun x => g x ^ 2) := hg.continuous.pow 2
  obtain ⟨Cg, hCg⟩ := hco2.bounded_above_of_compact_support hcs2
  have hbg : ∃ C, ∀ v, |g v ^ 2| ≤ C := ⟨Cg, fun v => by
    have := hCg v; rwa [Real.norm_eq_abs] at this⟩
  have hb1 : ∃ C, ∀ v, |(fun _ : ℝ => (1 : ℝ)) v| ≤ C := ⟨1, fun _ => by simp⟩
  -- step 1: for each ε > 0, `E(g²) + ε E(1) ≥ −(c/12π)(A + ε D_ε² C/4)`
  have key : ∀ ε > 0, -(c / (12 * π)) * (A + ε * regD g ε ^ 2 / 4 * C)
      ≤ E (fun v => g v ^ 2) + ε * E (fun _ => 1) := by
    intro ε hε
    have hdisj : ∀ n : ℕ, R + 2 ≤ (n : ℝ) →
        ∀ v : ℝ, v - (n : ℝ) ∈ Icc (-1 : ℝ) 1 → v ∉ tsupport g := by
      intro n hn v hv hvg
      have := hR hvg
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      have h1 := hv.1
      have := le_abs_self v
      linarith
    have hev : ∀ᶠ n : ℕ in atTop, -(c / (12 * π)) * (A + ε * regD g ε ^ 2 / 4 * C)
        ≤ E (fun v => g v ^ 2) + ε * E (fun _ => 1) - ε * E (fun v => regEta g ε (v - n)) := by
      obtain ⟨N, hN⟩ := exists_nat_ge (R + 2)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : R + 2 ≤ (n : ℝ) := le_trans hN (by exact_mod_cast hn)
      have hd := hdisj n hn'
      have hk := regK_admissible hg hgc hε n
      -- linearity: E(k²) = E(g²) + ε E(1) − ε E(η_n)
      have hfun : (fun v => regK g ε n v ^ 2)
          = ((fun v => g v ^ 2) + ε • fun _ => (1 : ℝ)) + (-ε) • fun v => regEta g ε (v - n) := by
        funext v
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [regK_sq_eq hε n hd v]
        ring
      have hcont1 : Continuous ((fun v => g v ^ 2) + ε • fun _ => (1 : ℝ)) :=
        (hg.continuous.pow 2).add (continuous_const.smul continuous_const)
      have hcont2 : Continuous fun v => regEta g ε (v - n) :=
        (regEta_continuous hε).comp (continuous_id.sub continuous_const)
      have hbnd1 : ∃ C, ∀ v, |(((fun v => g v ^ 2) + ε • fun _ => (1 : ℝ)) : ℝ → ℝ) v| ≤ C := by
        obtain ⟨C, hC⟩ := hbg
        refine ⟨C + ε, fun v => ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
        calc |g v ^ 2 + ε| ≤ |g v ^ 2| + |ε| := abs_add_le _ _
          _ ≤ C + ε := by rw [abs_of_pos hε]; linarith [hC v]
      have hbnd2 : ∃ C, ∀ v, |(fun v => regEta g ε (v - n)) v| ≤ C :=
        ⟨1, fun v => regEta_abs_le_one hε (v - n)⟩
      have hlin : E (fun v => regK g ε n v ^ 2)
          = E (fun v => g v ^ 2) + ε * E (fun _ => 1) - ε * E (fun v => regEta g ε (v - n)) := by
        rw [hfun, H.H_lineal _ _ hcont1 hcont2 hbnd1 hbnd2,
          H.H_lineal (fun v => g v ^ 2) (fun _ => (1 : ℝ)) (hg.continuous.pow 2) continuous_const
            hbg hb1]
        ring
      -- the regularised bound and the derivative estimate
      have hreg := qei_fh_regularised H hk
      have hint : ∫ v, deriv (regK g ε n) v ^ 2 ≤ A + ε * regD g ε ^ 2 / 4 * C := by
        have hi2 : Integrable fun v => deriv g v ^ 2
            + ε * regD g ε ^ 2 / 4 * deriv plateau (v - n) ^ 2 :=
          hgsq.add ((integrable_deriv_plateau_sq.comp_sub_right n).const_mul _)
        calc ∫ v, deriv (regK g ε n) v ^ 2
            ≤ ∫ v, (deriv g v ^ 2 + ε * regD g ε ^ 2 / 4 * deriv plateau (v - n) ^ 2) :=
              integral_mono hk.integrable_deriv_sq hi2 fun v => regK_deriv_sq_le hg hε n hd v
          _ = A + ε * regD g ε ^ 2 / 4 * C := by
              rw [integral_add hgsq ((integrable_deriv_plateau_sq.comp_sub_right n).const_mul _),
                integral_const_mul,
                integral_sub_right_eq_self (fun v => deriv plateau v ^ 2) n]
      have hmono : -(c / (12 * π)) * (A + ε * regD g ε ^ 2 / 4 * C)
          ≤ -(c / (12 * π)) * ∫ v, deriv (regK g ε n) v ^ 2 := by
        have := mul_le_mul_of_nonneg_left hint hc12
        linarith
      rw [← hlin]
      exact le_trans hmono hreg
    -- n → ∞: the η-term drops out (H_decay)
    have hlim : Tendsto (fun n : ℕ => E (fun v => g v ^ 2) + ε * E (fun _ => 1)
        - ε * E (fun v => regEta g ε (v - n))) atTop
        (𝓝 (E (fun v => g v ^ 2) + ε * E (fun _ => 1))) := by
      have h := (H.H_decay (regEta g ε) (regEta_continuous hε) regEta_hasCompactSupport).const_mul ε
      rw [mul_zero] at h
      simpa using (tendsto_const_nhds (x := E (fun v => g v ^ 2) + ε * E (fun _ => 1))).sub h
    exact ge_of_tendsto hlim hev
  -- step 2: ε → 0, with `D_ε ≤ |supp g|`
  set M := c / (12 * π) * (Vg ^ 2 / 4 * C) + |E (fun _ => 1)| with hM
  have hM0 : 0 ≤ M := by positivity
  have step : ∀ ε > 0, -(c / (12 * π)) * A ≤ E (fun v => g v ^ 2) + ε * M := by
    intro ε hε
    have h := key ε hε
    have hD0 : 0 ≤ regD g ε := regD_nonneg hε
    have hDle : regD g ε ≤ Vg := regD_le hg.continuous hgc hε
    have hD2 : regD g ε ^ 2 ≤ Vg ^ 2 := pow_le_pow_left₀ hD0 hDle 2
    have h1 : c / (12 * π) * (ε * regD g ε ^ 2 / 4 * C) ≤ ε * (c / (12 * π) * (Vg ^ 2 / 4 * C)) := by
      have : ε * regD g ε ^ 2 / 4 * C ≤ ε * (Vg ^ 2 / 4 * C) := by
        have := mul_le_mul_of_nonneg_left hD2 hε.le
        have := mul_le_mul_of_nonneg_right this hC
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hc12]
    have h2 : ε * E (fun _ => 1) ≤ ε * |E (fun _ => 1)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
    have h3 : ε * M = ε * (c / (12 * π) * (Vg ^ 2 / 4 * C)) + ε * |E (fun _ => 1)| := by
      rw [hM]; ring
    have hexp : -(c / (12 * π)) * (A + ε * regD g ε ^ 2 / 4 * C)
        = -(c / (12 * π)) * A - c / (12 * π) * (ε * regD g ε ^ 2 / 4 * C) := by ring
    rw [hexp] at h
    rw [h3]
    clear_value A C Vg M
    generalize c / (12 * π) = a at h h1 ⊢
    generalize E (fun _ => 1) = e1 at h h2 ⊢
    generalize E (fun v => g v ^ 2) = e0 at h ⊢
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hε : 0 < δ / (M + 1) := by positivity
  have h := step (δ / (M + 1)) hε
  have : δ / (M + 1) * M ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Static observer** (FH §4.2): left- and right-moving components of central charges
`c_L`, `c_R`: `∫ g² (⟨T_L⟩ + ⟨T_R⟩) ≥ −((c_L + c_R)/12π) ∫ g′²`. -/
theorem qei_fh_static {cL cR : ℝ} {EL ER : (ℝ → ℝ) → ℝ} (HL : CFTQEIHyp cL EL)
    (HR : CFTQEIHyp cR ER) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    -((cL + cR) / (12 * π)) * ∫ v, deriv g v ^ 2
      ≤ EL (fun v => g v ^ 2) + ER (fun v => g v ^ 2) := by
  have h1 := qei_fh_window HL hg hgc
  have h2 := qei_fh_window HR hg hgc
  have e : -((cL + cR) / (12 * π)) * ∫ v, deriv g v ^ 2
      = -(cL / (12 * π)) * (∫ v, deriv g v ^ 2) + -(cR / (12 * π)) * ∫ v, deriv g v ^ 2 := by
    ring
  linarith

/-- **Strict gap to the Fewster–Eveson-type value**: under the interface, for a
window with `∫ g′² > 0`, `E(g²) > −(c/8π)∫ g′²` (the FH constant c/12π is 2/3 of c/8π).  Hence
an energy reaching `−(1/8π)∫ g′²` — such as `QEIHyp.nullSharp` of QEI_Null.lean, which lives in
the weaker Fewster-type interface of the base — is NOT the T_uu-energy (c = 1) of any vector
satisfying FH's hypotheses.  (That the free boson's T_uu satisfies them is FH, cited.) -/
theorem qei_fh_gap_fe {c : ℝ} {E : (ℝ → ℝ) → ℝ} (H : CFTQEIHyp c E) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hpos : 0 < ∫ v, deriv g v ^ 2) :
    -(c / (8 * π)) * ∫ v, deriv g v ^ 2 < E (fun v => g v ^ 2) := by
  have h := qei_fh_window H hg hgc
  have hc := H.H_carga
  have hlt : c / (12 * π) < c / (8 * π) :=
    div_lt_div_of_pos_left hc (by positivity) (by nlinarith [Real.pi_pos])
  nlinarith

/-! ## 8. Witnesses of the interface, and sharpness inside it -/

/-- Trivial witness: `E = 0` (the vacuum of any CFT, ⟨T⟩_Ω = 0), with `Ptrans k` the anomaly
term `(c/24π)∫k²{V_k} = (c/12π)∫k′² ≥ 0`. -/
def CFTQEIHyp.trivial {c : ℝ} (hc : 0 < c) : CFTQEIHyp c (fun _ => 0) where
  Ptrans k := c / (24 * π) * ∫ v, k v ^ 2 * schwarzian (reparam k) v
  H_carga := hc
  H_lineal _ _ _ _ _ _ _ := by ring
  H_transform _ _ := by ring
  H_P k hk := by
    rw [integral_sq_mul_schwarzian hk]
    have : 0 ≤ ∫ v, deriv k v ^ 2 := integral_nonneg fun v => sq_nonneg _
    positivity
  H_decay _ _ _ := tendsto_const_nhds

/-- FH's energy profile of the vectors `U(ρ)⁻¹Ω` (proof of FH Lemma 4.3):
`⟨T(v)⟩ = (c/12π) φ″/φ` with `φ = √H`; `coherentE c φ H = (c/12π) ∫ H φ″/φ`.
Here it is only a FUNCTION of the window; that it is the energy of a state of a CFT is FH. -/
def coherentE (c : ℝ) (φ : ℝ → ℝ) (H : ℝ → ℝ) : ℝ :=
  c / (12 * π) * ∫ v, H v * (deriv (deriv φ) v / φ v)

section Coherent

variable {φ : ℝ → ℝ}

theorem continuous_ratio (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ v, 0 < φ v) :
    Continuous fun v => deriv (deriv φ) v / φ v :=
  (contDiff_deriv_of_smooth (contDiff_deriv_of_smooth hφ)).continuous.div hφ.continuous
    fun v => (hpos v).ne'

theorem hasCompactSupport_ratio2 (hφc : HasCompactSupport (deriv φ)) :
    HasCompactSupport fun v => deriv (deriv φ) v / φ v :=
  hφc.deriv.mono' fun v hv => subset_tsupport _ fun h0 => hv (by simp [h0])

theorem integrable_mul_ratio (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ v, 0 < φ v)
    (hφc : HasCompactSupport (deriv φ)) {F : ℝ → ℝ} (hF : Continuous F) :
    Integrable fun v => F v * (deriv (deriv φ) v / φ v) :=
  (hF.mul (continuous_ratio hφ hpos)).integrable_of_hasCompactSupport
    (hasCompactSupport_ratio2 hφc).mul_left

/-- **Ground-state identity** (numerically comprobaciones/ext_diseno.py, X3): for admissible `k`
and `φ > 0` smooth with `φ′` of compact support, `∫ k′² + ∫ k² φ″/φ = ∫ (k′ − k φ′/φ)² ≥ 0`
(FH's positivity of ⟨P⟩ in the transformed vector, for the witness). -/
theorem ground_state_nonneg (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ v, 0 < φ v)
    (hφc : HasCompactSupport (deriv φ)) {k : ℝ → ℝ} (hk : Admissible k) :
    0 ≤ (∫ v, k v ^ 2 * (deriv (deriv φ) v / φ v)) + ∫ v, deriv k v ^ 2 := by
  have hk1 := differentiable_of_smooth hk.smooth
  have hφ1 := differentiable_of_smooth hφ
  have hφ' := contDiff_deriv_of_smooth hφ
  have hφ2 := differentiable_of_smooth hφ'
  set f : ℝ → ℝ := fun v => k v ^ 2 * deriv φ v / φ v with hf
  have hfs : ContDiff ℝ ∞ f :=
    ((hk.smooth.pow 2).mul hφ').div hφ fun v => (hpos v).ne'
  have hfc : HasCompactSupport f :=
    hφc.mono' fun v hv => subset_tsupport _ fun h0 => hv (by simp [hf, h0])
  have hdf : ∀ v, deriv f v = 2 * k v * deriv k v * deriv φ v / φ v
      + k v ^ 2 * (deriv (deriv φ) v / φ v) - k v ^ 2 * deriv φ v ^ 2 / φ v ^ 2 := by
    intro v
    have h : HasDerivAt f ((((2 * k v * deriv k v) * deriv φ v + k v ^ 2 * deriv (deriv φ) v)
        * φ v - k v ^ 2 * deriv φ v * deriv φ v) / φ v ^ 2) v := by
      have h0 := (((hk1 v).hasDerivAt.pow 2).mul (hφ2 v).hasDerivAt).div (hφ1 v).hasDerivAt
        (hpos v).ne'
      convert h0 using 1
      simp only [Pi.pow_apply, Pi.mul_apply]
      push_cast
      ring
    rw [h.deriv]
    have := (hpos v).ne'
    field_simp
  have hid : ∀ v, k v ^ 2 * (deriv (deriv φ) v / φ v) + deriv k v ^ 2
      = (deriv k v - k v * deriv φ v / φ v) ^ 2 + deriv f v := by
    intro v
    rw [hdf v]
    have := (hpos v).ne'
    field_simp
    ring
  have i1 : Integrable fun v => k v ^ 2 * (deriv (deriv φ) v / φ v) :=
    integrable_mul_ratio hφ hpos hφc (hk.smooth.continuous.pow 2)
  have i2 := hk.integrable_deriv_sq
  have i3 : Integrable (deriv f) :=
    (contDiff_deriv_of_smooth hfs).continuous.integrable_of_hasCompactSupport hfc.deriv
  have i4 : Integrable fun v => (deriv k v - k v * deriv φ v / φ v) ^ 2 := by
    refine ((i1.add i2).sub i3).congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hid v]; ring
  refine le_of_le_of_eq ?_ (integral_add i1 i2)
  simp only [hid]
  rw [integral_add i4 i3, integral_deriv_eq_zero hfs hfc, add_zero]
  exact integral_nonneg fun v => sq_nonneg _

/-- **Non-trivial witness**: FH's energy profile `(c/12π)φ″/φ` satisfies the interface, for every
smooth `φ > 0` with `φ′` of compact support.  `Ptrans k = (c/12π)(∫k²φ″/φ + ∫k′²)`; `H_P` is the
ground-state identity (PROVED); `H_decay` holds because `φ″/φ` has compact support.  As a
mathematical object this accepts every such φ; only for ADMISSIBLE φ (splice condition, FH §2)
is it FH's energy profile of a vector U(ρ)⁻¹Ω (proof of FH Lemma 4.3, cited).  The negative-energy
witness `exists_cft_interface_neg` uses an admissible φ. -/
def CFTQEIHyp.coherent {c : ℝ} (hc : 0 < c) (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ v, 0 < φ v)
    (hφc : HasCompactSupport (deriv φ)) : CFTQEIHyp c (coherentE c φ) where
  Ptrans k := c / (12 * π) * ((∫ v, k v ^ 2 * (deriv (deriv φ) v / φ v)) + ∫ v, deriv k v ^ 2)
  H_carga := hc
  H_lineal F G hF hG _ _ b := by
    unfold coherentE
    have iF := integrable_mul_ratio hφ hpos hφc hF
    have iG := (integrable_mul_ratio hφ hpos hφc hG).const_mul b
    have e : (fun v => (F + b • G) v * (deriv (deriv φ) v / φ v))
        = fun v => F v * (deriv (deriv φ) v / φ v) + b * (G v * (deriv (deriv φ) v / φ v)) := by
      funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, integral_add iF iG, integral_const_mul]
    ring
  H_transform k hk := by
    unfold coherentE
    rw [integral_sq_mul_schwarzian hk]
    ring
  H_P k hk := mul_nonneg (by positivity) (ground_state_nonneg hφ hpos hφc hk)
  H_decay η hη hηc := by
    unfold coherentE
    obtain ⟨R₁, hR₁⟩ := hηc.isCompact.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨R₂, hR₂⟩ := (hasCompactSupport_ratio2 hφc).isCompact.isBounded.subset_closedBall
      (0 : ℝ)
    obtain ⟨N, hN⟩ := exists_nat_gt (R₁ + R₂)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : R₁ + R₂ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
    have h0 : (fun v => η (v - n) * (deriv (deriv φ) v / φ v)) = fun _ => 0 := by
      funext v
      by_cases h1 : v - n ∈ tsupport η
      · have h2 : v ∉ tsupport fun v => deriv (deriv φ) v / φ v := by
          intro h2
          have a1 := hR₁ h1
          have a2 := hR₂ h2
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at a1 a2
          have := abs_le.mp a1
          have := abs_le.mp a2
          linarith
        rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
    rw [h0, integral_zero, mul_zero]

/-- **The bound is attained inside the interface** (FH §2): with `φ = k` admissible,
`E_k(k²) = −(c/12π) ∫ k′²`. -/
theorem qei_fh_attained (c : ℝ) {k : ℝ → ℝ} (hk : Admissible k) :
    coherentE c k (fun v => k v ^ 2) = -(c / (12 * π)) * ∫ v, deriv k v ^ 2 := by
  unfold coherentE
  have e : ∀ v, k v ^ 2 * (deriv (deriv k) v / k v) = k v * deriv (deriv k) v := by
    intro v; have := (hk.pos v).ne'; field_simp
  simp only [e]
  rw [integral_mul_deriv_deriv hk.smooth hk.deriv_hasCompactSupport]
  ring

end Coherent

/-- **A non-constant admissible window** (obtained from the regularised window of
`bump` with `ε = 1`, `n = 4`): `k(0)² = 2`, `k(10)² = 1`, so `∫ k′² > 0`. -/
theorem exists_admissible_nonconst : ∃ k : ℝ → ℝ, Admissible k ∧ 0 < ∫ v, deriv k v ^ 2 := by
  have hk := regK_admissible bump_smooth bump_hasCompactSupport one_pos 4
  refine ⟨regK bump 1 4, hk, ?_⟩
  have k0 : regK bump 1 4 0 ^ 2 = 2 := by
    rw [regK_sq one_pos, regW, bump_zero, plateau_eq_zero (by norm_num)]
    norm_num
  have k10 : regK bump 1 4 10 ^ 2 = 1 := by
    rw [regK_sq one_pos, regW, bump_eq_zero (by norm_num), plateau_eq_zero (by norm_num)]
    norm_num
  have hne : ∃ x, deriv (regK bump 1 4) x ^ 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h := is_const_of_deriv_eq_zero (differentiable_of_smooth hk.smooth)
      (fun x => pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (hcon x)) 0 10
    have : regK bump 1 4 0 ^ 2 = regK bump 1 4 10 ^ 2 := by rw [h]
    rw [k0, k10] at this
    norm_num at this
  obtain ⟨x, hx⟩ := hne
  have hc : HasCompactSupport fun v => deriv (regK bump 1 4) v ^ 2 := by
    have := hk.deriv_hasCompactSupport
    exact this.mono' fun v hv => subset_tsupport _ fun h0 => hv (by simp [h0])
  exact ((contDiff_deriv_of_smooth hk.smooth).continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hc (fun v => sq_nonneg _) hx

/-- **An instance with NEGATIVE energy, with an ADMISSIBLE profile and a compactly supported window**
`k` admissible and non-constant (`exists_admissible_nonconst`): it comes from
a diffeomorphism of the compactified light ray (splice condition, FH §2), so `coherentE c k`
is FH's energy profile of ψ = U(ρ)⁻¹Ω (proof of FH Lemma 4.3, CITED).  The window is `g = χ k` with `χ` a
smooth bump equal to 1 on a ball containing `tsupport k′`; then `g² k″/k = k k″` everywhere and
`E(g²) = (c/12π)∫ k k″ = −(c/12π)∫ k′² < 0` — the FH bound for the window `k²` is attained. -/
theorem exists_cft_interface_neg {c : ℝ} (hc : 0 < c) :
    ∃ k : ℝ → ℝ, Admissible k ∧ Nonempty (CFTQEIHyp c (coherentE c k)) ∧
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
        coherentE c k (fun v => g v ^ 2) = -(c / (12 * π)) * ∫ v, deriv k v ^ 2 ∧
        coherentE c k (fun v => g v ^ 2) < 0 := by
  obtain ⟨k, hk, hpos⟩ := exists_admissible_nonconst
  obtain ⟨R, hR⟩ := hk.deriv_hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let χ : ContDiffBump (0 : ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hsub : tsupport (deriv k) ⊆ Metric.closedBall (0 : ℝ) (|R| + 1) :=
    hR.trans (Metric.closedBall_subset_closedBall (by linarith [le_abs_self R]))
  set g : ℝ → ℝ := fun v => χ v * k v with hgdef
  have hgs : ContDiff ℝ ∞ g := χ.contDiff.mul hk.smooth
  have hgc : HasCompactSupport g := χ.hasCompactSupport.mul_right
  have hpt : ∀ v, g v ^ 2 * (deriv (deriv k) v / k v) = k v ^ 2 * (deriv (deriv k) v / k v) := by
    intro v
    by_cases hv : v ∈ Metric.closedBall (0 : ℝ) (|R| + 1)
    · have h1 : χ v = 1 := χ.one_of_mem_closedBall hv
      simp only [hgdef, h1, one_mul]
    · have h0 : deriv (deriv k) v = 0 := deriv_of_notMem_tsupport fun h => hv (hsub h)
      simp [h0]
  have heq : coherentE c k (fun v => g v ^ 2) = coherentE c k (fun v => k v ^ 2) := by
    unfold coherentE
    simp only [hpt]
  have hval := qei_fh_attained c hk
  refine ⟨k, hk, ⟨CFTQEIHyp.coherent hc hk.smooth hk.pos hk.deriv_hasCompactSupport⟩, g, hgs, hgc,
    heq.trans hval, ?_⟩
  rw [heq, hval]
  have : 0 < c / (12 * π) := by positivity
  nlinarith

/-- **The constant c/12π is optimal under the interface** (FH's sharpness, but only INSIDE the
interface; the physical sharpness of FH — infimum over ψ ∈ 𝒟, needing the vacuum — is not in
Lean): for every `c′ < c` some witness of `CFTQEIHyp c` violates the bound with `c′`.
Scope: this statement is for ADMISSIBLE windows `k²` (which tend to `κ² > 0` at infinity); for the
smooth compactly supported windows `g²` of `qei_fh_window` see `qei_fh_window_optimal` (§11). -/
theorem qei_fh_const_optimal {c : ℝ} (hc : 0 < c) {c' : ℝ} (hc' : c' < c) :
    ¬ ∀ E : (ℝ → ℝ) → ℝ, CFTQEIHyp c E → ∀ k, Admissible k →
      -(c' / (12 * π)) * ∫ v, deriv k v ^ 2 ≤ E (fun v => k v ^ 2) := by
  intro h
  obtain ⟨k, hk, hpos⟩ := exists_admissible_nonconst
  have H := CFTQEIHyp.coherent hc hk.smooth hk.pos hk.deriv_hasCompactSupport
  have h1 := h _ H k hk
  rw [qei_fh_attained c hk] at h1
  have : c' / (12 * π) < c / (12 * π) := div_lt_div_of_pos_right hc' (by positivity)
  nlinarith

/-! ## 9. The physical energy functional `∫ H T`

`physE T H = ∫ H(v) T(v) dv` (Bochner).  For `T ∈ L¹` (FH: ⟨T(v)⟩_ψ = O(v⁻⁴), FH §3.3) the
two non-physical fields of `CFTQEIHyp` are THEOREMS: linearity on bounded continuous windows and
decay.  Linearity on ALL continuous windows is false (`physE_not_lineal_all`). -/

/-- `E_T(H) = ∫ H T`. -/
def physE (T : ℝ → ℝ) (H : ℝ → ℝ) : ℝ := ∫ v, H v * T v

/-- **`H_lineal` holds for physE with `T ∈ L¹`** (bounded continuous windows). -/
theorem physE_lineal {T : ℝ → ℝ} (hT : Integrable T) {F G : ℝ → ℝ} (hF : Continuous F)
    (hG : Continuous G) (hFb : ∃ C, ∀ v, |F v| ≤ C) (hGb : ∃ C, ∀ v, |G v| ≤ C) (b : ℝ) :
    physE T (F + b • G) = physE T F + b * physE T G := by
  obtain ⟨CF, hCF⟩ := hFb
  obtain ⟨CG, hCG⟩ := hGb
  have iF : Integrable fun v => F v * T v :=
    hT.bdd_mul hF.aestronglyMeasurable (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hCF v)
  have iG : Integrable fun v => G v * T v :=
    hT.bdd_mul hG.aestronglyMeasurable (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hCG v)
  unfold physE
  have e : (fun v => (F + b • G) v * T v) = fun v => F v * T v + b * (G v * T v) := by
    funext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, integral_add iF (iG.const_mul b), integral_const_mul]

/-- **`H_decay` holds for physE with `T ∈ L¹`** (dominated convergence: `η(v − n) → 0` pointwise,
`|η(v − n) T(v)| ≤ sup|η| · |T(v)|`). -/
theorem physE_decay {T : ℝ → ℝ} (hT : Integrable T) {η : ℝ → ℝ} (hη : Continuous η)
    (hηc : HasCompactSupport η) :
    Tendsto (fun n : ℕ => physE T (fun v => η (v - n))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hη.bounded_above_of_compact_support hηc
  obtain ⟨R, hR⟩ := hηc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have h := tendsto_integral_of_dominated_convergence (μ := volume) (fun v => C * ‖T v‖)
    (F := fun (n : ℕ) v => η (v - n) * T v) (f := fun _ => (0 : ℝ))
    (fun n => ((hη.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
      hT.aestronglyMeasurable))
    (hT.norm.const_mul C)
    (fun n => ae_of_all _ fun v => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    (ae_of_all _ fun v => by
      obtain ⟨N, hN⟩ := exists_nat_gt (v + R)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : v + R < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
      have hnot : v - n ∉ tsupport η := by
        intro hmem
        have := hR hmem
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
        have := neg_abs_le (v - n)
        linarith
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul])
  simpa [physE] using h

/-- **The interface from an integrable energy density.**  Given `T ∈ L¹`, the fields `H_lineal`
and `H_decay` are PROVED (`physE_lineal`, `physE_decay`); only the physical input remains as
hypotheses: the transformation law (`htr`, FH §2 + Prop. 3.1) and positivity (`hP`,
FH §2). -/
def CFTQEIHyp.ofDensity {c : ℝ} (hc : 0 < c) {T : ℝ → ℝ} (hT : Integrable T)
    (Ptrans : (ℝ → ℝ) → ℝ)
    (htr : ∀ k, Admissible k → physE T (fun v => k v ^ 2)
      = Ptrans k - c / (24 * π) * ∫ v, k v ^ 2 * schwarzian (reparam k) v)
    (hP : ∀ k, Admissible k → 0 ≤ Ptrans k) : CFTQEIHyp c (physE T) where
  Ptrans := Ptrans
  H_carga := hc
  H_lineal _ _ hF hG hFb hGb b := physE_lineal hT hF hG hFb hGb b
  H_transform := htr
  H_P := hP
  H_decay _ hη hηc := physE_decay hT hη hηc

/-- **Why `H_lineal` is restricted to bounded windows** (a counterexample, kept as a theorem): for
the integrable, NOT compactly supported density `T = (1 + v²)⁻¹`, physE is NOT linear on all
continuous windows.  With `F = 1 + v²` and `G = −(1 + v²) + 1`: `physE T F = ∫ 1 = 0` (non-integrable ⇒ 0 in Bochner), `physE T G = 0`
(`G T = −1 + T` not integrable), but `physE T (F + G) = ∫ T = π`. -/
theorem physE_not_lineal_all :
    ¬ ∀ F G : ℝ → ℝ, Continuous F → Continuous G → ∀ b : ℝ,
      physE (fun v => (1 + v ^ 2)⁻¹) (F + b • G)
        = physE (fun v => (1 + v ^ 2)⁻¹) F + b * physE (fun v => (1 + v ^ 2)⁻¹) G := by
  intro h
  have hw : ∀ v : ℝ, (1 + v ^ 2) ≠ 0 := fun v => by positivity
  set F : ℝ → ℝ := fun v => 1 + v ^ 2 with hFd
  set G : ℝ → ℝ := fun v => -(1 + v ^ 2) + 1 with hGd
  have hF : Continuous F := by rw [hFd]; fun_prop
  have hG : Continuous G := by rw [hGd]; fun_prop
  have key := h F G hF hG 1
  have e1 : physE (fun v => (1 + v ^ 2)⁻¹) (F + (1 : ℝ) • G) = π := by
    unfold physE
    have : (fun v : ℝ => (F + (1 : ℝ) • G) v * (1 + v ^ 2)⁻¹) = fun v => (1 + v ^ 2)⁻¹ := by
      funext v; simp [hFd, hGd]
    rw [this, integral_univ_inv_one_add_sq]
  have e2 : physE (fun v => (1 + v ^ 2)⁻¹) F = 0 := by
    unfold physE
    have : (fun v : ℝ => F v * (1 + v ^ 2)⁻¹) = fun _ => (1 : ℝ) := by
      funext v; exact mul_inv_cancel₀ (hw v)
    rw [this, integral_const]; simp [Measure.real]
  have e3 : physE (fun v => (1 + v ^ 2)⁻¹) G = 0 := by
    unfold physE
    apply integral_undef
    intro hint
    have hi : Integrable fun v : ℝ => (1 + v ^ 2)⁻¹ := integrable_inv_one_add_sq
    have h2 : Integrable fun _ : ℝ => (-1 : ℝ) := by
      refine (hint.sub hi).congr (Eventually.of_forall fun v => ?_)
      have := hw v
      simp only [hGd, Pi.sub_apply]
      field_simp
      ring
    rcases integrable_const_iff.mp h2 with h0 | hfin
    · norm_num at h0
    · have h1 := measure_lt_top (volume : Measure ℝ) Set.univ
      rw [Real.volume_univ] at h1
      exact lt_irrefl _ h1
  rw [e1, e2, e3] at key
  have := Real.pi_pos
  linarith

/-! ## 10. The negative-energy witness through `ofDensity`

FH's energy profile `coherentE c φ` IS a `physE` with the continuous, compactly supported (hence
integrable) density `(c/12π) φ″/φ`.  So the witness of §8 also passes through
`CFTQEIHyp.ofDensity`: linearity and decay as THEOREMS for `T ∈ L¹` are used, not
only proved. -/

/-- FH's energy density of the vector U(ρ)⁻¹Ω (proof of FH Lemma 4.3): `T(v) = (c/12π) φ″(v)/φ(v)`. -/
def coherentDensity (c : ℝ) (φ : ℝ → ℝ) (v : ℝ) : ℝ :=
  c / (12 * π) * (deriv (deriv φ) v / φ v)

/-- `coherentE c φ = physE ((c/12π) φ″/φ)` (no hypotheses: pull the constant into the integral). -/
theorem coherentE_eq_physE (c : ℝ) (φ H : ℝ → ℝ) :
    coherentE c φ H = physE (coherentDensity c φ) H := by
  unfold coherentE physE coherentDensity
  rw [← integral_const_mul]
  congr 1
  funext v
  ring

theorem coherentDensity_continuous {c : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hpos : ∀ v, 0 < φ v) : Continuous (coherentDensity c φ) :=
  continuous_const.mul (continuous_ratio hφ hpos)

theorem coherentDensity_hasCompactSupport {c : ℝ} {φ : ℝ → ℝ}
    (hφc : HasCompactSupport (deriv φ)) : HasCompactSupport (coherentDensity c φ) :=
  (hasCompactSupport_ratio2 hφc).mul_left

theorem coherentDensity_integrable {c : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hpos : ∀ v, 0 < φ v) (hφc : HasCompactSupport (deriv φ)) :
    Integrable (coherentDensity c φ) :=
  (coherentDensity_continuous hφ hpos).integrable_of_hasCompactSupport
    (coherentDensity_hasCompactSupport hφc)

/-- The coherent witness built with `CFTQEIHyp.ofDensity`: only `H_transform` and `H_P` are
supplied (from `CFTQEIHyp.coherent`); `H_lineal` and `H_decay` come from `physE_lineal` and
`physE_decay`. -/
def CFTQEIHyp.coherentOfDensity {c : ℝ} (hc : 0 < c) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hpos : ∀ v, 0 < φ v) (hφc : HasCompactSupport (deriv φ)) :
    CFTQEIHyp c (physE (coherentDensity c φ)) :=
  CFTQEIHyp.ofDensity hc (coherentDensity_integrable hφ hpos hφc)
    (CFTQEIHyp.coherent hc hφ hpos hφc).Ptrans
    (fun k hk => by
      rw [← coherentE_eq_physE]
      exact (CFTQEIHyp.coherent hc hφ hpos hφc).H_transform k hk)
    (CFTQEIHyp.coherent hc hφ hpos hφc).H_P

/-- **Negative energy from an integrable density, through `ofDensity`**.
There are an admissible `k` and the continuous, compactly supported density `T = (c/12π) k″/k`
(FH's profile of U(ρ)⁻¹Ω, proof of FH Lemma 4.3, CITED as physics) such that `physE T` satisfies
the interface — built by `CFTQEIHyp.ofDensity` — and a smooth compactly supported window `g` with
`∫ g² T = −(c/12π)∫ k′² < 0`: the energy is genuinely negative.  (This is the regularized
bound in `k²` being reached, NOT the bound of `qei_fh_window` for `g`: with `g = χk`,
`∫ g′² = ∫ k′² + κ²∫ χ′² > ∫ k′²`, so `E(g²)` lies strictly above `−(c/12π)∫ g′²`.  Optimality
for such windows is `exists_cft_window_below`, with a dilated cut-off.) -/
theorem exists_cft_density_neg {c : ℝ} (hc : 0 < c) :
    ∃ k : ℝ → ℝ, Admissible k ∧ Continuous (coherentDensity c k) ∧
      HasCompactSupport (coherentDensity c k) ∧
      Nonempty (CFTQEIHyp c (physE (coherentDensity c k))) ∧
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
        physE (coherentDensity c k) (fun v => g v ^ 2) = -(c / (12 * π)) * ∫ v, deriv k v ^ 2 ∧
        physE (coherentDensity c k) (fun v => g v ^ 2) < 0 := by
  obtain ⟨k, hk, _, g, hgs, hgc, heq, hneg⟩ := exists_cft_interface_neg hc
  rw [coherentE_eq_physE] at heq hneg
  exact ⟨k, hk, coherentDensity_continuous hk.smooth hk.pos,
    coherentDensity_hasCompactSupport hk.deriv_hasCompactSupport,
    ⟨CFTQEIHyp.coherentOfDensity hc hk.smooth hk.pos hk.deriv_hasCompactSupport⟩,
    g, hgs, hgc, heq, hneg⟩

/-! ## 11. Optimality of `qei_fh_window` for smooth compactly supported windows

`qei_fh_const_optimal` uses admissible windows `k²`, which tend to `κ² > 0` at infinity.  Here the
window is `g = χ_ℓ k`, smooth with compact support, where `χ_ℓ(v) = winCutoff(v/ℓ)` equals 1 on
the region where `k` is not constant: `E(g²) = −(c/12π)∫k′²` is unchanged, while
`∫ g′² = ∫ k′² + κ² (∫ winCutoff′²)/ℓ → ∫ k′²` as `ℓ → ∞`. -/

/-- A fixed smooth cut-off: `winCutoff = 1` on `[−1, 1]`, `= 0` outside `(−2, 2)`. -/
def winCutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The dilated cut-off `v ↦ winCutoff (v/ℓ)` equals 1 on `[−ℓ, ℓ]`. -/
theorem winCutoff_scaled_eq_one {ℓ : ℝ} (hℓ : 0 < ℓ) {v : ℝ} (hv : |v| ≤ ℓ) :
    winCutoff (v / ℓ) = 1 := by
  apply winCutoff.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hℓ]
  exact (div_le_one hℓ).mpr hv

/-- Its derivative vanishes on `(−ℓ, ℓ)`. -/
theorem deriv_winCutoff_scaled_eq_zero {ℓ : ℝ} (hℓ : 0 < ℓ) {v : ℝ} (hv : |v| < ℓ) :
    deriv (fun w => winCutoff (w / ℓ)) v = 0 := by
  have hU : Metric.ball (0 : ℝ) ℓ ∈ 𝓝 v :=
    Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hv)
  have h : (fun w => winCutoff (w / ℓ)) =ᶠ[𝓝 v] fun _ => (1 : ℝ) := by
    filter_upwards [hU] with w hw
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hw
    exact winCutoff_scaled_eq_one hℓ hw.le
  rw [h.deriv_eq, deriv_const]

/-- **Dilation lowers the gradient energy**: `∫ ((d/dv) winCutoff(v/ℓ))² = (∫ winCutoff′²)/ℓ`. -/
theorem integral_deriv_winCutoff_scaled_sq {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ v, deriv (fun w => winCutoff (w / ℓ)) v ^ 2 = (∫ w, deriv winCutoff w ^ 2) / ℓ := by
  have hd : ∀ v, deriv (fun w => winCutoff (w / ℓ)) v = deriv winCutoff (v / ℓ) * (1 / ℓ) := by
    intro v
    have h1 : HasDerivAt (fun w : ℝ => w / ℓ) (1 / ℓ) v := (hasDerivAt_id v).div_const ℓ
    have h2 := ((differentiable_of_smooth winCutoff.contDiff) (v / ℓ)).hasDerivAt.comp v h1
    exact h2.deriv
  have e : (fun v => deriv (fun w => winCutoff (w / ℓ)) v ^ 2)
      = fun v => (ℓ ^ 2)⁻¹ * (fun w => deriv winCutoff w ^ 2) (v / ℓ) := by
    funext v
    rw [hd v]
    field_simp
  rw [e, integral_const_mul, Measure.integral_comp_div (fun w => deriv winCutoff w ^ 2) ℓ,
    abs_of_pos hℓ, smul_eq_mul]
  field_simp

/-- **`qei_fh_window` cannot be improved, for smooth compactly supported windows** (FH's sharpness
statement, Thm 4.1, inside the interface).  For every `c′ < c` there are an admissible `k`, the
interface `CFTQEIHyp c` for the integrable density `T = (c/12π) k″/k` (built by
`CFTQEIHyp.coherentOfDensity`) and a smooth compactly supported window `g` with
`∫ g² T < −(c′/12π) ∫ g′²`.  The window is `g = χ_ℓ k`, `χ_ℓ(v) = winCutoff(v/ℓ)`: then
`∫ g² T = −(c/12π)∫ k′²` (`qei_fh_attained`) and `∫ g′² = ∫ k′² + κ² (∫ winCutoff′²)/ℓ`, which
tends to `∫ k′²` as `ℓ → ∞`. -/
theorem exists_cft_window_below {c : ℝ} (hc : 0 < c) {c' : ℝ} (hc' : c' < c) :
    ∃ k : ℝ → ℝ, Admissible k ∧ Nonempty (CFTQEIHyp c (physE (coherentDensity c k))) ∧
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
        physE (coherentDensity c k) (fun v => g v ^ 2) < -(c' / (12 * π)) * ∫ v, deriv g v ^ 2 := by
  obtain ⟨k, hk, hA⟩ := exists_admissible_nonconst
  obtain ⟨κ, -, -, -, hkc, -⟩ := id hk
  set A := ∫ v, deriv k v ^ 2 with hAdef
  set B := ∫ w, deriv winCutoff w ^ 2 with hBdef
  have hB : 0 ≤ B := integral_nonneg fun w => sq_nonneg _
  obtain ⟨R₁, hR₁⟩ := hkc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨R₂, hR₂⟩ := hk.deriv_hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R := |R₁| + |R₂| with hRdef
  have hR0 : 0 ≤ R := by positivity
  have hcc : 0 < (c - c') * A := mul_pos (by linarith) hA
  set Q := |c'| * κ ^ 2 * B / ((c - c') * A) with hQdef
  have hQ : 0 ≤ Q := by positivity
  set ℓ := R + 1 + Q with hℓdef
  have hℓ : 0 < ℓ := by linarith
  have hRℓ : R < ℓ := by linarith
  -- outside `[−R, R]`: `k = κ` and `k′ = 0`
  have hout : ∀ v, R < |v| → k v = κ ∧ deriv k v = 0 := by
    intro v hv
    refine ⟨?_, ?_⟩
    · have hn : v ∉ tsupport fun v => k v - κ := by
        intro h
        have := hR₁ h
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
        linarith [le_abs_self R₁, abs_nonneg R₂]
      have h0 : k v - κ = 0 := image_eq_zero_of_notMem_tsupport (f := fun v => k v - κ) hn
      linarith
    · have hn : v ∉ tsupport (deriv k) := by
        intro h
        have := hR₂ h
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
        linarith [le_abs_self R₂, abs_nonneg R₁]
      exact image_eq_zero_of_notMem_tsupport hn
  have hout2 : ∀ v, R < |v| → deriv (deriv k) v = 0 := by
    intro v hv
    apply deriv_of_notMem_tsupport
    intro h
    have := hR₂ h
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith [le_abs_self R₂, abs_nonneg R₁]
  set χ : ℝ → ℝ := fun w => winCutoff (w / ℓ) with hχdef
  have hχs : ContDiff ℝ ∞ χ := winCutoff.contDiff.comp (contDiff_id.div_const ℓ)
  have hχc : HasCompactSupport χ := by
    have e : χ = fun x => winCutoff (ℓ⁻¹ • x) :=
      funext fun x => by simp only [hχdef, smul_eq_mul, div_eq_inv_mul]
    rw [e]
    exact winCutoff.hasCompactSupport.comp_smul (inv_ne_zero hℓ.ne')
  have hχ1 : Differentiable ℝ χ := differentiable_of_smooth hχs
  have hk1 : Differentiable ℝ k := differentiable_of_smooth hk.smooth
  set g : ℝ → ℝ := fun v => χ v * k v with hgdef
  have hgs : ContDiff ℝ ∞ g := hχs.mul hk.smooth
  have hgc : HasCompactSupport g := hχc.mul_right
  have hdg : ∀ v, deriv g v = deriv χ v * k v + χ v * deriv k v := fun v =>
    ((hχ1 v).hasDerivAt.mul (hk1 v).hasDerivAt).deriv
  -- `g′² = k′² + κ² χ′²` pointwise (the two terms have disjoint supports)
  have hpt : ∀ v, deriv g v ^ 2 = deriv k v ^ 2 + κ ^ 2 * deriv χ v ^ 2 := by
    intro v
    rw [hdg v]
    by_cases hv : |v| ≤ R
    · have h1 : χ v = 1 := winCutoff_scaled_eq_one hℓ (by linarith)
      have h0 : deriv χ v = 0 := deriv_winCutoff_scaled_eq_zero hℓ (by linarith)
      rw [h1, h0]; ring
    · obtain ⟨e1, e2⟩ := hout v (not_le.mp hv)
      rw [e1, e2]; ring
  have iK := hk.integrable_deriv_sq
  have iX : Integrable fun v => deriv χ v ^ 2 := by
    have hc2 : HasCompactSupport fun v => deriv χ v ^ 2 :=
      hχc.deriv.mono' fun v hv => subset_tsupport _ fun h0 => hv (by simp [h0])
    exact ((contDiff_deriv_of_smooth hχs).continuous.pow 2).integrable_of_hasCompactSupport hc2
  have hX : ∫ v, deriv χ v ^ 2 = B / ℓ := integral_deriv_winCutoff_scaled_sq hℓ
  have hG : ∫ v, deriv g v ^ 2 = A + κ ^ 2 * (B / ℓ) := by
    simp only [hpt]
    rw [integral_add iK (iX.const_mul _), integral_const_mul, hX]
  -- `g² k″/k = k² k″/k` pointwise, so the energy is the attained value `−(c/12π)∫k′²`
  have hpt2 : ∀ v, g v ^ 2 * (deriv (deriv k) v / k v) = k v ^ 2 * (deriv (deriv k) v / k v) := by
    intro v
    by_cases hv : |v| ≤ R
    · have h1 : χ v = 1 := winCutoff_scaled_eq_one hℓ (by linarith)
      simp only [hgdef, h1, one_mul]
    · simp [hout2 v (not_le.mp hv)]
  have hE : physE (coherentDensity c k) (fun v => g v ^ 2) = -(c / (12 * π)) * A := by
    rw [← coherentE_eq_physE]
    refine Eq.trans ?_ (qei_fh_attained c hk)
    unfold coherentE
    simp only [hpt2]
  refine ⟨k, hk, ⟨CFTQEIHyp.coherentOfDensity hc hk.smooth hk.pos hk.deriv_hasCompactSupport⟩,
    g, hgs, hgc, ?_⟩
  rw [hE, hG]
  have hX0 : 0 ≤ κ ^ 2 * (B / ℓ) := by positivity
  have hsmall : |c'| * (κ ^ 2 * (B / ℓ)) < (c - c') * A := by
    have h1 : Q < ℓ := by linarith
    rw [hQdef, div_lt_iff₀ hcc] at h1
    rw [show |c'| * (κ ^ 2 * (B / ℓ)) = (|c'| * κ ^ 2 * B) / ℓ by ring, div_lt_iff₀ hℓ]
    linarith
  have hkey : c' * (A + κ ^ 2 * (B / ℓ)) < c * A := by
    have := mul_le_mul_of_nonneg_right (le_abs_self c') hX0
    nlinarith
  have hpi : 0 < 12 * π := by positivity
  rw [show -(c / (12 * π)) * A = -(c * A) / (12 * π) by ring,
    show -(c' / (12 * π)) * (A + κ ^ 2 * (B / ℓ)) = -(c' * (A + κ ^ 2 * (B / ℓ))) / (12 * π) by ring]
  exact div_lt_div_of_pos_right (neg_lt_neg hkey) hpi

/-- **The constant c/12π of `qei_fh_window` is optimal for smooth compactly supported windows**
(inside the interface): for every `c′ < c`, the bound `E(g²) ≥ −(c′/12π)∫ g′²` fails for some `E`
satisfying `CFTQEIHyp c` and some smooth compactly supported `g` (`exists_cft_window_below`). -/
theorem qei_fh_window_optimal {c : ℝ} (hc : 0 < c) {c' : ℝ} (hc' : c' < c) :
    ¬ ∀ E : (ℝ → ℝ) → ℝ, CFTQEIHyp c E → ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      -(c' / (12 * π)) * ∫ v, deriv g v ^ 2 ≤ E (fun v => g v ^ 2) := by
  intro h
  obtain ⟨k, -, ⟨H⟩, g, hgs, hgc, hlt⟩ := exists_cft_window_below hc hc'
  exact absurd (h _ H g hgs hgc) (not_le.mpr hlt)

end QEI.FH
