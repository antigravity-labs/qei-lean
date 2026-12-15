/-
Line 17 — Quantum energy inequalities (QEI), milestone M1:
quantum positivity core and algebraic reduction.  Design: DISENO.md (§Hitos, M1).

What is PROVED here (no `sorry`, no new `axiom`/`opaque`):
* For N bosonic modes in an abstract unital *-algebra (`CCRModes`: [a_j, a_k†] = δ_jk,
  [a_j, a_k] = 0) and any algebraic state (`State`: ω linear, ω(x*x) ≥ 0, ω(1) = 1),
  the normal-ordered square of any linear form O = Σ x_k a_k + y_k a_k† satisfies
      ω(:O*O:) ≥ −Σ_k |y_k|²                                    (`state_nord_ge`)
  This is step P4–P6 of Fewster–Eveson 1998 (fuentes/fewster-eveson-1998/bound.tex:246-317)
  and Lemma 1 of Ford–Roman 1997, without Fock space and without Dirac deltas.
* Normal ordering is symmetric (`nord_comm`), hence O_{−ξ} = O_ξ* makes ξ ↦ ω(:O_ξ*O_ξ:) even
  (`nord_even_of_star`), and an even integrable function bounded below on (0,∞) folds onto the
  half line (`fold_half_line`).
* The continuum interface `QEIHyp` (Fewster 2012, steps S1–S3, as NAMED hypotheses) implies
  0 ≤ E + 2∫₀^∞ c (`qei_of_hyp`), and the finite-mode model satisfies that interface with the
  symmetry and positivity hypotheses PROVED (`QEIHyp.ofModes`); only the unsplitting identity
  (S1) and integrability remain as inputs, discharged in M2.
* Why an abstract *-algebra: the CCR cannot hold in any normed algebra
  (Wielandt–Wintner, `no_bounded_ccr`), so no `CCRModes` with ≥ 1 mode lives in bounded
  operators (`CCRModes.isEmpty_of_normed`).
* Non-vacuity, PROVED for any set of modes: a Fock witness (`Fock.fockModes`, `Fock.vacuum`):
  adjointable operators on finite-particle states, `a_k|n⟩ = √n_k |n−δ_k⟩`, vacuum state, with
  `⟨0|a_k a_k†|0⟩ = 1` (`Fock.vacuum_a_astar`).  Also `QEIHyp.trivial` and 0-mode witnesses.

Compile ALONE, with nice (the machine is loaded):
  (from a Lake project pinned to Mathlib v4.36.0)  nice -n 10 lake env lean "<this file>"
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Analysis.Real.Sqrt

open MeasureTheory Set ComplexConjugate
open scoped ComplexOrder

noncomputable section

namespace QEI

/-! ## 1. The model: N bosonic modes, states, linear forms -/

/-- Model axioms (named): bosonic modes `a k` in a unital *-algebra `A`,
`[a_j, a_k†] = δ_jk · 1` and `[a_j, a_k] = 0`.  This is the *definition* of the free field's
mode algebra (canonical commutation relations), not physical input.
Source (continuum version, with δ): fuentes/fewster-eveson-1998/bound.tex:183. -/
structure CCRModes (ι A : Type*) [DecidableEq ι] [Ring A] [StarRing A] where
  /-- annihilation operators -/
  a : ι → A
  /-- `[a_j, a_k†] = δ_jk` -/
  ccr : ∀ j k, a j * star (a k) - star (a k) * a j = if j = k then 1 else 0
  /-- `[a_j, a_k] = 0` -/
  comm : ∀ j k, a j * a k = a k * a j

/-- Algebraic state: a positive, normalised linear functional.  This is the *definition* of a
quantum state (fuentes/fewster-2012/AEI2012_arXiv.tex:1104-1109), not physical input. -/
structure State (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] where
  /-- expectation value -/
  ω : A →ₗ[ℂ] ℂ
  /-- positivity `ω(x*x) ≥ 0` (complex order: real and nonnegative) -/
  pos : ∀ x : A, 0 ≤ ω (star x * x)
  /-- normalisation `ω(1) = 1` -/
  norm : ω 1 = 1

/-- Coefficients of a linear form `Σ_k (x_k a_k + y_k a_k†)` in the modes. -/
@[ext]
structure LinForm (ι : Type*) where
  /-- coefficient of `a_k` -/
  x : ι → ℂ
  /-- coefficient of `a_k†` -/
  y : ι → ℂ

/-- Coefficients of the adjoint form: `(Σ x a + y a†)* = Σ conj y · a + conj x · a†`. -/
def LinForm.star {ι : Type*} (u : LinForm ι) : LinForm ι :=
  ⟨fun k => conj (u.y k), fun k => conj (u.x k)⟩

@[simp] theorem LinForm.star_x {ι : Type*} (u : LinForm ι) (k : ι) :
    u.star.x k = conj (u.y k) := rfl

@[simp] theorem LinForm.star_y {ι : Type*} (u : LinForm ι) (k : ι) :
    u.star.y k = conj (u.x k) := rfl

@[simp] theorem LinForm.star_star {ι : Type*} (u : LinForm ι) : u.star.star = u := by
  ext k <;> simp

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [StarRing A] [Algebra ℂ A]
  [StarModule ℂ A]

namespace CCRModes

variable (M : CCRModes ι A)

/-- The algebra element `Σ_k (x_k a_k + y_k a_k†)`. -/
def toAlg (u : LinForm ι) : A := ∑ k, (u.x k • M.a k + u.y k • star (M.a k))

/-- Normal-ordered product `:toAlg u · toAlg v:` (all `a†` to the left of all `a`),
written out explicitly. -/
def nord (u v : LinForm ι) : A :=
  ∑ j, ∑ k, ((u.x j * v.x k) • (M.a j * M.a k) + (u.x j * v.y k) • (star (M.a k) * M.a j)
    + (u.y j * v.x k) • (star (M.a j) * M.a k)
    + (u.y j * v.y k) • (star (M.a j) * star (M.a k)))

omit [Fintype ι] [Algebra ℂ A] [StarModule ℂ A] in
theorem ccr' (j k : ι) :
    M.a j * star (M.a k) = star (M.a k) * M.a j + if j = k then 1 else 0 := by
  rw [← M.ccr j k]; abel

omit [Fintype ι] [Algebra ℂ A] [StarModule ℂ A] in
theorem star_comm (j k : ι) :
    star (M.a j) * star (M.a k) = star (M.a k) * star (M.a j) := by
  rw [← star_mul, ← star_mul, M.comm]

/-- `(Σ x a + y a†)* = Σ conj y · a + conj x · a†`. -/
theorem toAlg_star (u : LinForm ι) : star (M.toAlg u) = M.toAlg u.star := by
  simp only [toAlg, star_sum, star_add, star_smul, star_star, LinForm.star_x, LinForm.star_y,
    Complex.star_def]
  exact Finset.sum_congr rfl fun k _ => add_comm _ _

omit [StarModule ℂ A] in
/-- Reordering with the CCR: `O_u O_v = :O_u O_v: + (Σ_k x_k y'_k) · 1`  (DISENO.md, E3). -/
theorem mul_eq_nord_add (u v : LinForm ι) :
    M.toAlg u * M.toAlg v = M.nord u v + (∑ k, u.x k * v.y k) • (1 : A) := by
  have hterm : ∀ j k, (u.x j • M.a j + u.y j • star (M.a j)) * (v.x k • M.a k + v.y k • star (M.a k))
      = ((u.x j * v.x k) • (M.a j * M.a k) + (u.x j * v.y k) • (star (M.a k) * M.a j)
        + (u.y j * v.x k) • (star (M.a j) * M.a k)
        + (u.y j * v.y k) • (star (M.a j) * star (M.a k)))
        + (u.x j * v.y k) • (if j = k then (1 : A) else 0) := by
    intro j k
    simp only [add_mul, mul_add, smul_mul_smul_comm]
    rw [M.ccr' j k, smul_add]
    abel
  unfold toAlg
  rw [Finset.sum_mul_sum]
  simp only [hterm, Finset.sum_add_distrib]
  unfold nord
  simp only [Finset.sum_add_distrib]
  congr 1
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_smul]

omit [StarModule ℂ A] in
/-- Normal ordering is symmetric: `:O_u O_v: = :O_v O_u:` (uses `[a_j, a_k] = 0`). -/
theorem nord_comm (u v : LinForm ι) : M.nord u v = M.nord v u := by
  unfold nord
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [M.comm k j, M.star_comm k j, mul_comm (v.x k) (u.x j), mul_comm (v.x k) (u.y j),
    mul_comm (v.y k) (u.x j), mul_comm (v.y k) (u.y j)]
  abel

/-- **Quantum positivity, proved** (DISENO.md, E3): for every state and every linear form,
`ω(:O*O:) ≥ −Σ_k |y_k|²`.  Only hypotheses: `CCRModes` and `State` (definitions). -/
theorem state_nord_ge (S : State A) (u : LinForm ι) :
    0 ≤ S.ω (M.nord u.star u) + ((∑ k, ‖u.y k‖ ^ 2 : ℝ) : ℂ) := by
  have h := S.pos (M.toAlg u)
  rw [M.toAlg_star, M.mul_eq_nord_add, map_add, map_smul, S.norm, smul_eq_mul, mul_one] at h
  have hs : (∑ k, u.star.x k * u.y k) = ((∑ k, ‖u.y k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun k _ => Complex.conj_mul' (u.y k)
  rwa [hs] at h

omit [StarModule ℂ A] in
/-- Folding (DISENO.md, E5): if `O_{−ξ} = O_ξ*` then `:O_{−ξ}* O_{−ξ}: = :O_ξ* O_ξ:`. -/
theorem nord_even_of_star {O : ℝ → LinForm ι} (hO : ∀ ξ, O (-ξ) = (O ξ).star) (ξ : ℝ) :
    M.nord (O (-ξ)).star (O (-ξ)) = M.nord (O ξ).star (O ξ) := by
  rw [hO, LinForm.star_star, M.nord_comm]

end CCRModes

/-! ## 2. Folding an even function onto the half line -/

/-- If `h` is even and integrable and `h + c ≥ 0` on `(0, ∞)`, then `∫h + 2∫₀^∞ c ≥ 0`
(DISENO.md, E5; complex order: the left side is real and nonnegative). -/
theorem fold_half_line {h c : ℝ → ℂ} (hh : Integrable h) (heven : ∀ ξ, h (-ξ) = h ξ)
    (hpos : ∀ ξ > 0, 0 ≤ h ξ + c ξ) (hc : IntegrableOn c (Ioi 0)) :
    0 ≤ (∫ ξ, h ξ) + 2 * ∫ ξ in Ioi 0, c ξ := by
  have hsplit : (∫ ξ, h ξ) = 2 * ∫ ξ in Ioi (0 : ℝ), h ξ := by
    have h1 := integral_add_compl (μ := volume) (measurableSet_Ioi (a := (0 : ℝ))) hh
    rw [compl_Ioi] at h1
    have h2 := integral_comp_neg_Ioi (0 : ℝ) h
    simp only [heven, neg_zero] at h2
    rw [← h1, ← h2, two_mul]
  have hhi : IntegrableOn h (Ioi 0) := hh.integrableOn
  have hi : Integrable (fun ξ => h ξ + c ξ) (volume.restrict (Ioi 0)) := hhi.add hc
  have hnn : 0 ≤ ∫ ξ in Ioi (0 : ℝ), (h ξ + c ξ) := by
    rw [Complex.nonneg_iff]
    constructor
    · have hre := integral_re hi
      simp only [RCLike.re_to_complex] at hre
      rw [← hre]
      exact setIntegral_nonneg measurableSet_Ioi fun ξ (hξ : ξ ∈ Ioi (0 : ℝ)) =>
        (Complex.nonneg_iff.mp (hpos ξ hξ)).1
    · have him := integral_im hi
      simp only [RCLike.im_to_complex] at him
      have hz : ∫ ξ in Ioi (0 : ℝ), (h ξ + c ξ).im = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : ξ ∈ Ioi (0 : ℝ)) =>
          (Complex.nonneg_iff.mp (hpos ξ hξ)).2.symm
      rw [← him, hz, integral_zero]
  rw [hsplit, ← mul_add, ← integral_add hhi hc, two_mul]
  exact add_nonneg hnn hnn

/-! ## 3. The continuum interface (Fewster 2012, S1–S3) and the generic QEI -/

/-- Continuum interface: the quantum input of Fewster's proof as NAMED hypotheses, generic in the
c-number `c` (DISENO.md, §Hipótesis con nombre).  `h ξ` stands for `Σ_Q F(ḡ_ξ ⊗ g_ξ)`.
* `H_desdoblar`  — S1, unsplitting (fuentes/fewster-2012/AEI2012_arXiv.tex:1239-1252)
* `H_simetria`   — S2, symmetry of F (AEI2012:1233-1234, 1255-1260)
* `H_positividad` — S3, positive type of F + G^R (AEI2012:1263-1274)
In the finite-mode model S2 and S3 are theorems (`QEIHyp.ofModes`). -/
structure QEIHyp (E : ℂ) (c : ℝ → ℂ) where
  /-- the point-split integrand after Fourier transform -/
  h : ℝ → ℂ
  H_desdoblar : E = ∫ ξ, h ξ
  H_integrable : Integrable h
  H_simetria : ∀ ξ, h (-ξ) = h ξ
  H_positividad : ∀ ξ > 0, 0 ≤ h ξ + c ξ

/-- Generic QEI from the interface: `0 ≤ E + 2∫₀^∞ c` (so `E` is real up to `c`, and
`E ≥ −2∫₀^∞ c`). -/
theorem qei_of_hyp {E : ℂ} {c : ℝ → ℂ} (H : QEIHyp E c) (hc : IntegrableOn c (Ioi 0)) :
    0 ≤ E + 2 * ∫ ξ in Ioi 0, c ξ := by
  rw [H.H_desdoblar]
  exact fold_half_line H.H_integrable H.H_simetria H.H_positividad hc

/-- Real form of `qei_of_hyp` for a real c-number `r`: `E` is real and `E ≥ −2∫₀^∞ r`. -/
theorem qei_of_hyp_real {E : ℂ} {r : ℝ → ℝ} (H : QEIHyp E fun ξ => (r ξ : ℂ))
    (hr : IntegrableOn r (Ioi 0)) :
    -(2 * ∫ ξ in Ioi 0, r ξ) ≤ E.re ∧ E.im = 0 := by
  have h := qei_of_hyp H hr.ofReal
  rw [integral_complex_ofReal, Complex.nonneg_iff] at h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat] at h
  constructor <;> linarith [h.1, h.2]

/-- Non-vacuity witness of the interface (trivial: `h = 0`, `E = 0`), for any `c ≥ 0`. -/
def QEIHyp.trivial {c : ℝ → ℂ} (hc : ∀ ξ > 0, 0 ≤ c ξ) : QEIHyp 0 c where
  h := fun _ => 0
  H_desdoblar := by simp
  H_integrable := integrable_zero ℝ ℂ volume
  H_simetria := fun _ => rfl
  H_positividad := fun ξ hξ => by simpa using hc ξ hξ

/-- **The finite-mode model satisfies the interface**, with S2 (`H_simetria`) and S3
(`H_positividad`) PROVED from `CCRModes` + `State`.  The c-number is `Σ_k |y_k(ξ)|²`.
Inputs: a family `O ξ` of linear forms with `O_{−ξ} = O_ξ*` (true for real windows, M2) and the
integrability of `ξ ↦ ω(:O_ξ*O_ξ:)` (regularity, discharged in M2). -/
def QEIHyp.ofModes (M : CCRModes ι A) (S : State A) (O : ℝ → LinForm ι)
    (hO : ∀ ξ, O (-ξ) = (O ξ).star)
    (hint : Integrable fun ξ => S.ω (M.nord (O ξ).star (O ξ))) :
    QEIHyp (∫ ξ, S.ω (M.nord (O ξ).star (O ξ)))
      (fun ξ => ((∑ k, ‖(O ξ).y k‖ ^ 2 : ℝ) : ℂ)) where
  h := fun ξ => S.ω (M.nord (O ξ).star (O ξ))
  H_desdoblar := rfl
  H_integrable := hint
  H_simetria := fun ξ => by simp only [M.nord_even_of_star hO ξ]
  H_positividad := fun ξ _ => M.state_nord_ge S (O ξ)

/-- QEI for N modes and ANY state, given the unsplitting identity `hE` (S1, proved for the box in
M2): `0 ≤ E + 2∫₀^∞ Σ_k |y_k(ξ)|²`. -/
theorem qei_finite_modes_of_unsplit (M : CCRModes ι A) (S : State A) (O : ℝ → LinForm ι)
    (hO : ∀ ξ, O (-ξ) = (O ξ).star)
    (hint : Integrable fun ξ => S.ω (M.nord (O ξ).star (O ξ)))
    (hc : IntegrableOn (fun ξ => ∑ k, ‖(O ξ).y k‖ ^ 2) (Ioi 0))
    {E : ℂ} (hE : E = ∫ ξ, S.ω (M.nord (O ξ).star (O ξ))) :
    -(2 * ∫ ξ in Ioi 0, ∑ k, ‖(O ξ).y k‖ ^ 2) ≤ E.re ∧ E.im = 0 := by
  subst hE
  exact qei_of_hyp_real (QEIHyp.ofModes M S O hO hint) hc

/-! ## 4. Why an abstract *-algebra (Wielandt–Wintner) and the zero-mode witness -/

/-- `a b^{n+1} − b^{n+1} a = (n+1) b^n` when `ab − ba = 1`. -/
theorem comm_pow_of_ccr {R : Type*} [Ring R] [Algebra ℝ R] {a b : R} (h : a * b - b * a = 1)
    (n : ℕ) : a * b ^ (n + 1) - b ^ (n + 1) * a = ((n : ℝ) + 1) • b ^ n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have e : a * b ^ (n + 1 + 1) - b ^ (n + 1 + 1) * a
        = (a * b ^ (n + 1) - b ^ (n + 1) * a) * b + b ^ (n + 1) * (a * b - b * a) := by
      rw [pow_succ b (n + 1)]
      simp only [mul_sub, sub_mul, mul_assoc]
      abel
    rw [e, ih, h, smul_mul_assoc, ← pow_succ, mul_one]
    push_cast
    rw [add_smul ((n : ℝ) + 1) 1, one_smul]

/-- **Wielandt–Wintner**: in a normed ℝ-algebra with `‖1‖ = 1`, no `a, b` satisfy `ab − ba = 1`.
So the CCR have no bounded (`H →L[ℂ] H`) and no finite-dimensional realisation. -/
theorem no_bounded_ccr {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormOneClass R]
    (a b : R) : a * b - b * a ≠ 1 := by
  intro h
  have : Nontrivial R := NormOneClass.nontrivial
  have hne : ∀ n : ℕ, b ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro h0
      have e := comm_pow_of_ccr h n
      rw [h0, mul_zero, zero_mul, sub_zero] at e
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      have h2 : b ^ n = ((n : ℝ) + 1)⁻¹ • (((n : ℝ) + 1) • b ^ n) := by
        rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
      rw [← e, smul_zero] at h2
      exact ih h2
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖a‖ * ‖b‖)
  have hpos : 0 < ‖b ^ n‖ := norm_pos_iff.mpr (hne n)
  have h1 : ‖a * b ^ (n + 1)‖ ≤ ‖a‖ * (‖b ^ n‖ * ‖b‖) := by
    rw [pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
  have h2 : ‖b ^ (n + 1) * a‖ ≤ (‖b ^ n‖ * ‖b‖) * ‖a‖ := by
    rw [pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have key : ((n : ℝ) + 1) * ‖b ^ n‖ ≤ 2 * ‖a‖ * ‖b‖ * ‖b ^ n‖ := by
    have e := congrArg norm (comm_pow_of_ccr h n)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at e
    rw [← e]
    calc ‖a * b ^ (n + 1) - b ^ (n + 1) * a‖
        ≤ ‖a * b ^ (n + 1)‖ + ‖b ^ (n + 1) * a‖ := norm_sub_le _ _
      _ ≤ ‖a‖ * (‖b ^ n‖ * ‖b‖) + (‖b ^ n‖ * ‖b‖) * ‖a‖ := add_le_add h1 h2
      _ = 2 * ‖a‖ * ‖b‖ * ‖b ^ n‖ := by ring
  have : (n : ℝ) + 1 ≤ 2 * ‖a‖ * ‖b‖ := le_of_mul_le_mul_right key hpos
  linarith

omit [Fintype ι] in
/-- No `CCRModes` with at least one mode lives in a normed algebra (e.g. bounded operators). -/
theorem CCRModes.isEmpty_of_normed {B : Type*} [NormedRing B] [StarRing B] [NormedAlgebra ℝ B]
    [NormOneClass B] (M : CCRModes ι B) : IsEmpty ι :=
  ⟨fun j => no_bounded_ccr (M.a j) (star (M.a j)) (by simpa using M.ccr j j)⟩

/-- Zero-mode witness: `CCRModes Empty ℂ` (vacuous CCR). -/
def zeroModes : CCRModes Empty ℂ where
  a := fun e => e.elim
  ccr := fun j => j.elim
  comm := fun j => j.elim

/-- Witness that `State` is satisfiable: the identity functional on `ℂ`. -/
def scalarState : State ℂ where
  ω := LinearMap.id
  pos := fun x => by simpa using star_mul_self_nonneg x
  norm := rfl

/-! ## 5. Fock witness: `CCRModes` + `State` are satisfiable for ANY set of modes

The algebra: linear maps on finite combinations of occupation-number states `|n⟩`
(`n : κ → ℕ`) that have an adjoint for the form in which `|n⟩` is orthonormal.
Modes: `a_k|n⟩ = √(n_k) |n − δ_k⟩`, `a_k†|n⟩ = √(n_k + 1) |n + δ_k⟩`.  State: the vacuum
`ω(x) = ⟨0|x|0⟩`.  So `state_nord_ge` and `QEIHyp.ofModes` are not vacuous for N ≥ 1. -/

namespace Fock

variable {κ : Type*}

/-- Finite linear combinations of occupation-number states `|n⟩`, `n : κ → ℕ`. -/
abbrev V (κ : Type*) := (κ → ℕ) →₀ ℂ

/-- `g` is the adjoint of `f` for the form making `|n⟩` orthonormal: `⟨m|g|n⟩ = conj ⟨n|f|m⟩`. -/
def IsAdj (f g : Module.End ℂ (V κ)) : Prop :=
  ∀ m n, g (Finsupp.single n 1) m = conj (f (Finsupp.single m 1) n)

theorem apply_eq_sum (f : Module.End ℂ (V κ)) (v : V κ) (m : κ → ℕ) :
    f v m = v.sum fun n c => c * f (Finsupp.single n 1) m := by
  conv_lhs => rw [← v.sum_single]
  rw [map_finsuppSum, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun n _ => ?_
  rw [← Finsupp.smul_single_one n (v n), map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem IsAdj.symm {f g : Module.End ℂ (V κ)} (h : IsAdj f g) : IsAdj g f := fun m n => by
  rw [h n m, Complex.conj_conj]

theorem IsAdj.unique {f g₁ g₂ : Module.End ℂ (V κ)} (h₁ : IsAdj f g₁) (h₂ : IsAdj f g₂) :
    g₁ = g₂ := by
  refine Finsupp.lhom_ext fun n c => ?_
  rw [← Finsupp.smul_single_one n c, map_smul, map_smul]
  congr 1
  ext m
  rw [h₁ m n, h₂ m n]

theorem IsAdj.add {f₁ g₁ f₂ g₂ : Module.End ℂ (V κ)} (h₁ : IsAdj f₁ g₁) (h₂ : IsAdj f₂ g₂) :
    IsAdj (f₁ + f₂) (g₁ + g₂) := fun m n => by
  simp only [LinearMap.add_apply, Finsupp.add_apply, h₁ m n, h₂ m n, map_add]

theorem IsAdj.smul {f g : Module.End ℂ (V κ)} (h : IsAdj f g) (c : ℂ) :
    IsAdj (c • f) (conj c • g) := fun m n => by
  simp only [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul, h m n, map_mul]

theorem IsAdj.mul {f₁ g₁ f₂ g₂ : Module.End ℂ (V κ)} (h₁ : IsAdj f₁ g₁) (h₂ : IsAdj f₂ g₂) :
    IsAdj (f₁ * f₂) (g₂ * g₁) := by
  classical
  intro m n
  simp only [mul_apply_eq_comp]
  set u := g₁ (Finsupp.single n 1)
  set w := f₂ (Finsupp.single m 1)
  rw [apply_eq_sum g₂ u m, apply_eq_sum f₁ w n, map_finsuppSum,
    Finsupp.sum_of_support_subset u (Finset.subset_union_left (s₂ := w.support))
      (fun l c => c * g₂ (Finsupp.single l 1) m) (fun _ _ => zero_mul _),
    Finsupp.sum_of_support_subset w (Finset.subset_union_right (s₁ := u.support))
      (fun l c => conj (c * f₁ (Finsupp.single l 1) n)) (fun _ _ => by simp)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [u, w]
  rw [h₁ l n, h₂ m l, map_mul, mul_comm]

theorem isAdj_one : IsAdj (1 : Module.End ℂ (V κ)) 1 := fun m n => by
  classical
  simp only [one_apply_eq_self, Finsupp.single_apply]
  by_cases h : n = m
  · subst h; simp
  · simp [h, Ne.symm h]

theorem isAdj_algebraMap (c : ℂ) :
    IsAdj (algebraMap ℂ (Module.End ℂ (V κ)) c) (algebraMap ℂ _ (conj c)) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact isAdj_one.smul c

variable (κ) in
/-- The *-algebra of adjointable operators on the finite-particle space. -/
def adjSubalg : Subalgebra ℂ (Module.End ℂ (V κ)) where
  carrier := {f | ∃ g, IsAdj f g}
  mul_mem' := fun ⟨_, h₁⟩ ⟨_, h₂⟩ => ⟨_, h₁.mul h₂⟩
  add_mem' := fun ⟨_, h₁⟩ ⟨_, h₂⟩ => ⟨_, h₁.add h₂⟩
  algebraMap_mem' := fun c => ⟨_, isAdj_algebraMap c⟩

theorem mem_adjSubalg {f : Module.End ℂ (V κ)} : f ∈ adjSubalg κ ↔ ∃ g, IsAdj f g := Iff.rfl

variable (κ) in
/-- Carrier of the Fock witness (a type synonym, so that only the instances below apply). -/
def FockAlg := ↥(adjSubalg κ)

namespace FockAlg

/-- Ring structure, inherited from the subalgebra (elaborated on the subtype itself). -/
@[instance_reducible]
noncomputable def ringAux : Ring ↥(adjSubalg κ) :=
  @Subalgebra.toRing ℂ (Module.End ℂ (V κ)) _ _ _ (adjSubalg κ)

noncomputable instance instRing : Ring (FockAlg κ) := ringAux

/-- Underlying operator. -/
def val (x : FockAlg κ) : Module.End ℂ (V κ) := Subtype.val (p := (· ∈ adjSubalg κ)) x

/-- Build an element from an adjointable operator. -/
def mk (f : Module.End ℂ (V κ)) (h : ∃ g, IsAdj f g) : FockAlg κ :=
  (⟨f, mem_adjSubalg.mpr h⟩ : ↥(adjSubalg κ))

theorem val_mem (x : FockAlg κ) : ∃ g, IsAdj x.val g :=
  mem_adjSubalg.mp (Subtype.property (p := (· ∈ adjSubalg κ)) x)

theorem ext {x y : FockAlg κ} (h : x.val = y.val) : x = y :=
  Subtype.ext (p := (· ∈ adjSubalg κ)) h

theorem val_mk (f : Module.End ℂ (V κ)) (h) : (mk f h).val = f := rfl
theorem val_mul (x y : FockAlg κ) : (x * y).val = x.val * y.val := rfl
theorem val_add (x y : FockAlg κ) : (x + y).val = x.val + y.val := rfl
theorem val_sub (x y : FockAlg κ) : (x - y).val = x.val - y.val := rfl
theorem val_one : (1 : FockAlg κ).val = 1 := rfl
theorem val_zero : (0 : FockAlg κ).val = 0 := rfl
theorem isAdj_val_algebraMap (c : ℂ) :
    ∃ g, IsAdj (algebraMap ℂ (Module.End ℂ (V κ)) c) g := ⟨_, isAdj_algebraMap c⟩

/-- Scalars `c ↦ c · 1`. -/
noncomputable def algMap : ℂ →+* FockAlg κ where
  toFun c := mk (algebraMap ℂ (Module.End ℂ (V κ)) c) (isAdj_val_algebraMap c)
  map_one' := FockAlg.ext (map_one (algebraMap ℂ (Module.End ℂ (V κ))))
  map_mul' a b := FockAlg.ext (map_mul (algebraMap ℂ (Module.End ℂ (V κ))) a b)
  map_zero' := FockAlg.ext (map_zero (algebraMap ℂ (Module.End ℂ (V κ))))
  map_add' a b := FockAlg.ext (map_add (algebraMap ℂ (Module.End ℂ (V κ))) a b)

noncomputable instance instAlgebra : Algebra ℂ (FockAlg κ) :=
  algMap.toAlgebra' fun c x => FockAlg.ext (Algebra.commutes c x.val)

theorem val_smul (c : ℂ) (x : FockAlg κ) : (c • x).val = c • x.val := by
  rw [Algebra.smul_def, val_mul, Algebra.smul_def c x.val]
  rfl

end FockAlg

open FockAlg

/-- The (unique) adjoint. -/
def adj (x : FockAlg κ) : Module.End ℂ (V κ) := (val_mem x).choose

theorem isAdj_adj (x : FockAlg κ) : IsAdj x.val (adj x) := (val_mem x).choose_spec

theorem adj_eq {x : FockAlg κ} {g : Module.End ℂ (V κ)} (h : IsAdj x.val g) : adj x = g :=
  (isAdj_adj x).unique h

instance : Star (FockAlg κ) := ⟨fun x => mk (adj x) ⟨x.val, (isAdj_adj x).symm⟩⟩

theorem val_star (x : FockAlg κ) : (star x).val = adj x := rfl

instance : StarRing (FockAlg κ) where
  star := star
  star_involutive x := FockAlg.ext (adj_eq (x := star x) (isAdj_adj x).symm)
  star_mul x y := FockAlg.ext (by
    rw [val_star, val_mul, val_star, val_star]
    exact adj_eq (by rw [val_mul]; exact (isAdj_adj x).mul (isAdj_adj y)))
  star_add x y := FockAlg.ext (by
    rw [val_star, val_add, val_star, val_star]
    exact adj_eq (by rw [val_add]; exact (isAdj_adj x).add (isAdj_adj y)))

instance : StarModule ℂ (FockAlg κ) where
  star_smul c x := FockAlg.ext (by
    rw [val_star, val_smul, val_star]
    exact adj_eq (by rw [val_smul]; exact (isAdj_adj x).smul c))

/-- `√m` as a complex number. -/
def rt (m : ℕ) : ℂ := ((Real.sqrt (m : ℝ) : ℝ) : ℂ)

theorem rt_mul_rt (m : ℕ) : rt m * rt m = m := by
  rw [rt, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg m)]
  simp

@[simp] theorem rt_zero : rt 0 = 0 := by simp [rt]

@[simp] theorem rt_one : rt 1 = 1 := by simp [rt]

@[simp] theorem conj_rt (m : ℕ) : conj (rt m) = rt m := Complex.conj_ofReal _

variable [DecidableEq κ]

/-- Annihilation operator `a_k|n⟩ = √(n_k) |n − δ_k⟩`. -/
def annih (k : κ) : Module.End ℂ (V κ) :=
  Finsupp.linearCombination ℂ fun n => Finsupp.single (Function.update n k (n k - 1)) (rt (n k))

/-- Creation operator `a_k†|n⟩ = √(n_k + 1) |n + δ_k⟩`. -/
def creat (k : κ) : Module.End ℂ (V κ) :=
  Finsupp.linearCombination ℂ fun n =>
    Finsupp.single (Function.update n k (n k + 1)) (rt (n k + 1))

theorem annih_single (k : κ) (n : κ → ℕ) (c : ℂ) :
    annih k (Finsupp.single n c) = Finsupp.single (Function.update n k (n k - 1)) (c * rt (n k)) := by
  simp [annih, Finsupp.linearCombination_single, Finsupp.smul_single]

theorem creat_single (k : κ) (n : κ → ℕ) (c : ℂ) :
    creat k (Finsupp.single n c)
      = Finsupp.single (Function.update n k (n k + 1)) (c * rt (n k + 1)) := by
  simp [creat, Finsupp.linearCombination_single, Finsupp.smul_single]

theorem isAdj_annih (k : κ) : IsAdj (annih k) (creat k) := by
  classical
  intro m n
  rw [creat_single, annih_single, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h1 : Function.update n k (n k + 1) = m
  · subst h1
    simp
  · simp only [h1, ↓reduceIte]
    split_ifs with h2
    · rcases Nat.eq_zero_or_pos (m k) with h0 | h0
      · simp [h0]
      · exfalso
        apply h1
        rw [← h2]
        ext i
        by_cases hi : i = k
        · subst hi
          simp only [Function.update_self]
          omega
        · simp [Function.update_of_ne hi]
    · simp

/-- `[a_j, a_k†] = δ_jk` on the finite-particle space. -/
theorem annih_creat_comm (j k : κ) :
    annih j * creat k - creat k * annih j = if j = k then 1 else 0 := by
  refine Finsupp.lhom_ext fun n c => ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, creat_single, annih_single]
  split_ifs with hjk
  · subst hjk
    simp only [Function.update_self, Function.update_idem, Nat.add_sub_cancel,
      Function.update_eq_self, one_apply_eq_self]
    rcases Nat.eq_zero_or_pos (n j) with h0 | h0
    · simp [h0]
    · rw [Nat.sub_add_cancel h0, Function.update_eq_self, ← Finsupp.single_sub]
      congr 1
      rw [mul_assoc, mul_assoc, rt_mul_rt, rt_mul_rt]
      push_cast
      ring
  · simp only [Function.update_of_ne hjk, Function.update_of_ne (Ne.symm hjk),
      LinearMap.zero_apply]
    rw [Function.update_comm hjk, mul_right_comm c, sub_self]

/-- `[a_j, a_k] = 0` on the finite-particle space. -/
theorem annih_comm (j k : κ) : annih j * annih k = annih k * annih j := by
  refine Finsupp.lhom_ext fun n c => ?_
  simp only [mul_apply_eq_comp, annih_single]
  by_cases hjk : j = k
  · subst hjk; rfl
  · rw [Function.update_of_ne hjk, Function.update_of_ne (Ne.symm hjk), Function.update_comm hjk,
      mul_right_comm c]

/-- The mode `a_k` as an element of the witness algebra. -/
def fockA (k : κ) : FockAlg κ := mk (annih k) ⟨creat k, isAdj_annih k⟩

theorem val_fockA (k : κ) : (fockA k).val = annih k := rfl

theorem val_star_fockA (k : κ) : (star (fockA k)).val = creat k :=
  adj_eq (isAdj_annih k)

variable (κ) in
/-- **Fock witness of `CCRModes`**, for any (finite or infinite) set of modes. -/
def fockModes : CCRModes κ (FockAlg κ) where
  a := fockA
  ccr j k := by
    apply FockAlg.ext
    rw [val_sub, val_mul, val_mul, val_star_fockA]
    split_ifs with hjk
    · rw [val_one, val_fockA, annih_creat_comm]; simp [hjk]
    · rw [val_zero, val_fockA, annih_creat_comm]; simp [hjk]
  comm j k := FockAlg.ext (annih_comm j k)

end Fock

namespace Fock

open FockAlg

variable {κ : Type*}

variable (κ) in
/-- **Fock witness of `State`**: the vacuum expectation `ω(x) = ⟨0|x|0⟩`. -/
def vacuum : State (FockAlg κ) where
  ω :=
    { toFun := fun x => x.val (Finsupp.single 0 1) 0
      map_add' := fun x y => by simp [val_add]
      map_smul' := fun c x => by simp [val_smul] }
  pos x := by
    show 0 ≤ (adj x) (x.val (Finsupp.single 0 1)) 0
    rw [apply_eq_sum, Finsupp.sum]
    refine Finset.sum_nonneg fun l _ => ?_
    rw [isAdj_adj x 0 l, Complex.mul_conj', ← Complex.ofReal_pow]
    exact Complex.zero_le_real.mpr (sq_nonneg _)
  norm := by
    show (1 : FockAlg κ).val (Finsupp.single 0 1) 0 = 1
    rw [val_one]
    simp

/-- The witness is not degenerate: `⟨0|a_k a_k†|0⟩ = 1`. -/
theorem vacuum_a_astar [DecidableEq κ] (k : κ) :
    (vacuum κ).ω ((fockModes κ).a k * star ((fockModes κ).a k)) = 1 := by
  show (annih k * (star (fockA k)).val) (Finsupp.single 0 1) 0 = 1
  rw [val_star_fockA, mul_apply_eq_comp, creat_single, annih_single]
  simp

/-- `state_nord_ge` instantiated on the Fock witness (non-vacuity for every number of modes). -/
theorem state_nord_ge_fock [Fintype κ] [DecidableEq κ] (u : LinForm κ) :
    0 ≤ (vacuum κ).ω ((fockModes κ).nord u.star u) + ((∑ k, ‖u.y k‖ ^ 2 : ℝ) : ℂ) :=
  (fockModes κ).state_nord_ge (vacuum κ) u

end Fock

end QEI
