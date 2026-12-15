/-
Line 17 — Quantum energy inequalities (QEI), milestone M2: the explicit bounds.
Design: DISENO.md (§Hitos, M2).  Builds on QEI_M1 (quantum positivity, folding, interface) and
QEI_Fourier (pure analysis).  Compile ALONE, after those two:  ./compila.sh QEI_M2.lean

What is PROVED here (no `sorry`, no new `axiom`/`opaque`):
* A finite set of bosonic modes with ANY frequencies `ν_k` and amplitudes `p_{q,k}` (field
  components `q`) — the free field at x = 0 truncated to finitely many modes:
  - `smearForm_x/y_eq_integral`: the smeared operator O_q(ξ) is literally ∫ g(t)e^{2πiξt}X_q(t)dt;
  - `unsplit` (S1 of Fewster 2012, AEI2012:1239-1252, PROVED for finitely many modes, any linear ω):
        ∫ g(t)² ω(Σ_q :X_q(t)²:) dt = ∫ Σ_q ω(:O_q(ξ)* O_q(ξ):) dξ;
  - `smearForm_neg`: O_q(−ξ) = O_q(ξ)* for real windows (discharges `hO` of M1);
  - `qei_modes`: for EVERY state, E ≥ −2∫₀^∞ Σ_{q,k} |p_{q,k}|² |𝓕g(ν_k+ξ)|² dξ, E real.
* The massless scalar field in a periodic box of length L, at x = 0, TRUNCATED to the modes
  n = ±1, …, ±N (`boxP`, `boxNu`; `boxMode_hasDerivAt_t/x` show X_t = ∂_tφ/√2, X_x = ∂_xφ/√2):
  **`qei_box_1p1`**: for every N, every CCR realisation and every state,
        ∫ g² ⟨:T₀₀:⟩ dt ≥ −(1/4π)∫|g′|² − (2π/L)∫₀^∞ u|𝓕g(u)|² du,
  with NO physical hypothesis (only `CCRModes`, `State`, L > 0, g real Schwartz).  This is a
  QEI of Fewster–Eveson TYPE with an explicit O(1/L) correction, uniform in the cut-off N.  It is
  WEAKER than the Fewster–Eveson bound by that correction, and it is about the truncated field:
  the limit N → ∞ (field with ALL modes) is in QEI_M3 §3 (audit r2: `qei_box_1p1_all_modes`,
  `_liminf`, `_of_tendsto`); the limit L → ∞ of the ENERGY is not in Lean.  `qei_box_bound_tendsto` only says that the CONSTANT of the bound tends
  to (1/4π)∫|g′|² (trivial: a/L → 0); the two-sided limit of the box c-number is in QEI_M3.
  `qei_box_1p1_fock` uses the Fock vacuum, where E = 0: it shows non-vacuity, not content
  (a state with E < 0 is in QEI_M3, `box_energy_neg`).
* Continuum: an ANALYSIS-ONLY implication.  `qei_flat_1p1_of_interface` and
  `qei_flat_3p1_of_interface` say: IF a complex number E and an even integrable h satisfy the
  named interface `QEIHyp` of M1 (Fewster 2012 steps S1–S3, E = ∫h, h + c ≥ 0 on (0,∞)) with
  the c-number c = `vacC` (resp. `vacC3`), THEN E ≥ −(1/4π)∫|g′|² (resp. −(1/16π²)∫|g″|²),
  the Fewster–Eveson constants (bound.tex:447-456, 487-492).  `QEIHyp` does NOT relate E to any
  field or state: the whole quantum content of the continuum statement (that the Minkowski
  free field, with F smooth and restricted to the worldline, satisfies S1–S3 for Hadamard
  states) is a hypothesis, and `vacC`, `vacC3` are DEFINITIONS (S4), not derived in Lean from the
  Minkowski two-point function.  Proving S1–S3 needs the continuum free field (Fock space with
  unbounded operators, Hadamard states), which Mathlib does not have (DISENO.md §Rutas;
  fuentes/MATHLIB-CAPACIDAD.md §9).  The only witness of `QEIHyp` with c = vacC is the trivial
  one (h = 0, E = 0, `QEIHyp.vac1p1`): it shows consistency, not that the interface describes the
  Minkowski vacuum.
-/
import QEI_M1
import QEI_Fourier

open MeasureTheory Set ComplexConjugate FourierTransform SchwartzMap Filter Topology
open scoped Real ComplexOrder

noncomputable section

namespace QEI

/-! ## 1. Several field components: the interface with a finite sum -/

section Interface

variable {ι A Q : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [StarRing A] [Algebra ℂ A]
  [StarModule ℂ A] [Fintype Q]

/-- Several field components `q` (here `∂_t` and `∂_x`): the finite-mode model satisfies the
interface, with S2 and S3 PROVED (sum over `q` of `QEIHyp.ofModes`). -/
def QEIHyp.ofModesSum (M : CCRModes ι A) (S : State A) (O : Q → ℝ → LinForm ι)
    (hO : ∀ q ξ, O q (-ξ) = (O q ξ).star)
    (hint : Integrable fun ξ => ∑ q, S.ω (M.nord (O q ξ).star (O q ξ))) :
    QEIHyp (∫ ξ, ∑ q, S.ω (M.nord (O q ξ).star (O q ξ)))
      (fun ξ => ((∑ q, ∑ k, ‖(O q ξ).y k‖ ^ 2 : ℝ) : ℂ)) where
  h := fun ξ => ∑ q, S.ω (M.nord (O q ξ).star (O q ξ))
  H_desdoblar := rfl
  H_integrable := hint
  H_simetria := fun ξ =>
    Finset.sum_congr rfl fun q _ => by rw [M.nord_even_of_star (hO q) ξ]
  H_positividad := fun ξ _ => by
    rw [Complex.ofReal_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun q _ => M.state_nord_ge S (O q ξ)

end Interface

/-! ## 2. Finitely many modes of the free field at x = 0 -/

/-- `e^{2πis}`. -/
def cexpI (s : ℝ) : ℂ := Complex.exp (↑(2 * π * s) * Complex.I)

theorem norm_cexpI (s : ℝ) : ‖cexpI s‖ = 1 := by
  rw [cexpI, Complex.norm_exp_ofReal_mul_I]

theorem conj_cexpI (s : ℝ) : conj (cexpI s) = cexpI (-s) := by
  rw [cexpI, cexpI, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem continuous_cexpI_mul (f : ℝ) : Continuous fun t : ℝ => cexpI (f * t) := by
  unfold cexpI
  fun_prop

/-- Coefficient selector: `u.coef false = u.x` (of `a_k`), `u.coef true = u.y` (of `a_k†`). -/
def LinForm.coef {ι : Type*} (u : LinForm ι) : Bool → ι → ℂ
  | false => u.x
  | true => u.y

/-- Amplitude of the `a` (false) / `a†` (true) part of a mode with amplitude `p`. -/
def amp {ι : Type*} (p : ι → ℂ) : Bool → ι → ℂ
  | false => p
  | true => fun k => conj (p k)

/-- Frequency of the `a` (false: `e^{−2πiνt}`) / `a†` (true: `e^{+2πiνt}`) part. -/
def frq {ι : Type*} (ν : ι → ℝ) : Bool → ι → ℝ
  | false => fun k => -ν k
  | true => ν

section Modes

variable {ι A Q : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [StarRing A] [Algebra ℂ A]
  [StarModule ℂ A] [Fintype Q]

/-- Field component at x = 0: `X_q(t) = Σ_k (p_{q,k} e^{−2πiν_k t} a_k + conj p_{q,k} e^{2πiν_k t} a_k†)`
(DISENO.md, E1). -/
def fieldForm (p : Q → ι → ℂ) (ν : ι → ℝ) (q : Q) (t : ℝ) : LinForm ι :=
  ⟨fun k => p q k * cexpI (-ν k * t), fun k => conj (p q k) * cexpI (ν k * t)⟩

/-- Smeared component `O_q(ξ)`: `x_k = p_{q,k} 𝓕g(ν_k − ξ)`, `y_k = conj p_{q,k} 𝓕g(−ν_k − ξ)`
(DISENO.md, E2; Fewster's g_α, AEI2012:1245-1260). -/
def smearForm (g : 𝓢(ℝ, ℂ)) (p : Q → ι → ℂ) (ν : ι → ℝ) (q : Q) (ξ : ℝ) : LinForm ι :=
  ⟨fun k => p q k * 𝓕 (g : ℝ → ℂ) (ν k - ξ), fun k => conj (p q k) * 𝓕 (g : ℝ → ℂ) (-ν k - ξ)⟩

/-- The energy-type observable `E = ∫ g(t)² ω(Σ_q :X_q(t) X_q(t):) dt`. -/
def energy (M : CCRModes ι A) (S : State A) (g : 𝓢(ℝ, ℂ)) (p : Q → ι → ℂ) (ν : ι → ℝ) : ℂ :=
  ∫ t, g t ^ 2 * S.ω (∑ q, M.nord (fieldForm p ν q t) (fieldForm p ν q t))

omit [Fintype ι] [DecidableEq ι] [Fintype Q] in
/-- The field is Hermitian: `X_q(t)* = X_q(t)`. -/
theorem fieldForm_star (p : Q → ι → ℂ) (ν : ι → ℝ) (q : Q) (t : ℝ) :
    (fieldForm p ν q t).star = fieldForm p ν q t := by
  ext k
  · simp only [LinForm.star_x, fieldForm, map_mul, Complex.conj_conj, conj_cexpI]
    congr 2
    ring
  · simp only [LinForm.star_y, fieldForm, map_mul, conj_cexpI]
    congr 2
    ring

omit [Fintype ι] [DecidableEq ι] [Fintype Q] in
theorem fieldForm_coef (p : Q → ι → ℂ) (ν : ι → ℝ) (q : Q) (t : ℝ) (s : Bool) (k : ι) :
    (fieldForm p ν q t).coef s k = amp (p q) s k * cexpI (frq ν s k * t) := by
  cases s <;> rfl

omit [Fintype ι] [DecidableEq ι] [Fintype Q] in
theorem smearForm_coef (g : 𝓢(ℝ, ℂ)) (p : Q → ι → ℂ) (ν : ι → ℝ) (q : Q) (ξ : ℝ) (s : Bool)
    (k : ι) : (smearForm g p ν q ξ).coef s k = amp (p q) s k * 𝓕 (g : ℝ → ℂ) (-frq ν s k - ξ) := by
  cases s
  · simp only [LinForm.coef, smearForm, amp, frq, neg_neg]
  · rfl

omit [Fintype ι] [DecidableEq ι] [Fintype Q] in
theorem smearForm_star_coef (g : 𝓢(ℝ, ℂ)) (p : Q → ι → ℂ) (ν : ι → ℝ) (q : Q) (ξ : ℝ) (s : Bool)
    (k : ι) : (smearForm g p ν q ξ).star.coef s k
      = amp (p q) s k * conj (𝓕 (g : ℝ → ℂ) (frq ν s k - ξ)) := by
  cases s
  · simp only [LinForm.coef, LinForm.star_x, smearForm, amp, frq, map_mul, Complex.conj_conj]
  · simp only [LinForm.coef, LinForm.star_y, smearForm, amp, frq, map_mul]

omit [Fintype ι] [DecidableEq ι] [Fintype Q] in
/-- `O_q(ξ)` is literally the smeared field: `x_k(ξ) = ∫ g(t) e^{2πiξt} x_k(t) dt`. -/
theorem smearForm_x_eq_integral (g : 𝓢(ℝ, ℂ)) (p : Q → ι → ℂ) (ν : ι → ℝ) (q : Q) (ξ : ℝ)
    (k : ι) : (smearForm g p ν q ξ).x k = ∫ t, g t * cexpI (ξ * t) * (fieldForm p ν q t).x k := by
  simp only [smearForm, fieldForm]
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  congr 1
  ext t
  simp only [cexpI, smul_eq_mul]
  have e : Complex.exp (↑(-2 * π * t * (ν k - ξ)) * Complex.I)
      = Complex.exp (↑(2 * π * (ξ * t)) * Complex.I) * Complex.exp (↑(2 * π * (-ν k * t)) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e]
  ring

omit [Fintype ι] [DecidableEq ι] [Fintype Q] in
/-- Same for the creation part: `y_k(ξ) = ∫ g(t) e^{2πiξt} y_k(t) dt`. -/
theorem smearForm_y_eq_integral (g : 𝓢(ℝ, ℂ)) (p : Q → ι → ℂ) (ν : ι → ℝ) (q : Q) (ξ : ℝ)
    (k : ι) : (smearForm g p ν q ξ).y k = ∫ t, g t * cexpI (ξ * t) * (fieldForm p ν q t).y k := by
  simp only [smearForm, fieldForm]
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  congr 1
  ext t
  simp only [cexpI, smul_eq_mul]
  have e : Complex.exp (↑(-2 * π * t * (-ν k - ξ)) * Complex.I)
      = Complex.exp (↑(2 * π * (ξ * t)) * Complex.I) * Complex.exp (↑(2 * π * (ν k * t)) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e]
  ring

omit [Fintype ι] [DecidableEq ι] [Fintype Q] in
/-- For a real window, `O_q(−ξ) = O_q(ξ)*` (DISENO.md, E5; this discharges `hO` of M1). -/
theorem smearForm_neg (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) (p : Q → ι → ℂ) (ν : ι → ℝ)
    (q : Q) (ξ : ℝ) : smearForm g p ν q (-ξ) = (smearForm g p ν q ξ).star := by
  have hneg : ∀ u, conj (𝓕 (g : ℝ → ℂ) u) = 𝓕 (g : ℝ → ℂ) (-u) := fun u =>
    (fourier_neg_of_real hg u).symm
  ext k
  · show p q k * 𝓕 (g : ℝ → ℂ) (ν k - -ξ) = conj (conj (p q k) * 𝓕 (g : ℝ → ℂ) (-ν k - ξ))
    rw [map_mul, Complex.conj_conj, hneg, show -(-ν k - ξ) = ν k - -ξ by ring]
  · show conj (p q k) * 𝓕 (g : ℝ → ℂ) (-ν k - -ξ) = conj (p q k * 𝓕 (g : ℝ → ℂ) (ν k - ξ))
    rw [map_mul, hneg, show -(ν k - ξ) = -ν k - -ξ by ring]

/-! ### Expanding `ω(:uv:)` in the coefficients -/

omit [StarModule ℂ A] in
/-- `ω(:u v:)` is a bilinear expression in the coefficients, with the four two-point numbers
`ω(a_j a_k)`, `ω(a_k† a_j)`, `ω(a_j† a_k)`, `ω(a_j† a_k†)`. -/
theorem omega_nord_eq (M : CCRModes ι A) (S : State A) (u v : LinForm ι) :
    S.ω (M.nord u v) = ∑ j, ∑ k, ∑ s₁ : Bool, ∑ s₂ : Bool,
      u.coef s₁ j * v.coef s₂ k *
        S.ω (match s₁, s₂ with
          | false, false => M.a j * M.a k
          | false, true => star (M.a k) * M.a j
          | true, false => star (M.a j) * M.a k
          | true, true => star (M.a j) * star (M.a k)) := by
  unfold CCRModes.nord
  simp only [map_sum, map_add, map_smul, smul_eq_mul, Fintype.sum_bool, LinForm.coef]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ### The two pairings: time side and frequency side -/

/-- Time side: `∫ g² (a₁e^{2πif₁t})(a₂e^{2πif₂t}) dt = a₁a₂ 𝓕(g²)(−(f₁+f₂))`. -/
theorem pair_time (g : 𝓢(ℝ, ℂ)) (a₁ a₂ : ℂ) (f₁ f₂ : ℝ) :
    ∫ t, g t ^ 2 * ((a₁ * cexpI (f₁ * t)) * (a₂ * cexpI (f₂ * t)))
      = a₁ * a₂ * 𝓕 (fun t => g t ^ 2) (-(f₁ + f₂)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  congr 1
  ext t
  simp only [cexpI, smul_eq_mul]
  have e : Complex.exp (↑(2 * π * (f₁ * t)) * Complex.I) * Complex.exp (↑(2 * π * (f₂ * t)) * Complex.I)
      = Complex.exp (↑(-2 * π * t * -(f₁ + f₂)) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc g t ^ 2 * (a₁ * Complex.exp (↑(2 * π * (f₁ * t)) * Complex.I)
        * (a₂ * Complex.exp (↑(2 * π * (f₂ * t)) * Complex.I)))
      = a₁ * a₂ * ((Complex.exp (↑(2 * π * (f₁ * t)) * Complex.I)
          * Complex.exp (↑(2 * π * (f₂ * t)) * Complex.I)) * g t ^ 2) := by ring
    _ = _ := by rw [e]

theorem integrable_pair_time (g : 𝓢(ℝ, ℂ)) (a₁ a₂ : ℂ) (f₁ f₂ : ℝ) :
    Integrable fun t => g t ^ 2 * ((a₁ * cexpI (f₁ * t)) * (a₂ * cexpI (f₂ * t))) := by
  set C := SchwartzMap.seminorm ℝ 0 0 g
  have h1 := (g.integrable (μ := volume)).norm.const_mul (C * ‖a₁‖ * ‖a₂‖)
  refine h1.mono' ?_ (Eventually.of_forall fun t => ?_)
  · have := continuous_cexpI_mul f₁
    have := continuous_cexpI_mul f₂
    have := g.continuous
    fun_prop
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_cexpI, norm_cexpI]
    have hb : ‖g t‖ ≤ C := SchwartzMap.norm_le_seminorm ℝ g t
    have h0 : 0 ≤ ‖g t‖ := norm_nonneg _
    calc ‖g t‖ ^ 2 * (‖a₁‖ * 1 * (‖a₂‖ * 1)) = (‖g t‖ * ‖g t‖) * (‖a₁‖ * ‖a₂‖) := by ring
      _ ≤ (C * ‖g t‖) * (‖a₁‖ * ‖a₂‖) := by gcongr
      _ = C * ‖a₁‖ * ‖a₂‖ * ‖g t‖ := by ring

/-- Frequency side: `∫ a₁ conj 𝓕g(f₁−ξ) · a₂ 𝓕g(−f₂−ξ) dξ = a₁a₂ 𝓕(g²)(−(f₁+f₂))` (real `g`). -/
theorem pair_freq (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) (a₁ a₂ : ℂ) (f₁ f₂ : ℝ) :
    ∫ ξ, (a₁ * conj (𝓕 (g : ℝ → ℂ) (f₁ - ξ))) * (a₂ * 𝓕 (g : ℝ → ℂ) (-f₂ - ξ))
      = a₁ * a₂ * 𝓕 (fun t => g t ^ 2) (-(f₁ + f₂)) := by
  have e : (fun ξ => (a₁ * conj (𝓕 (g : ℝ → ℂ) (f₁ - ξ))) * (a₂ * 𝓕 (g : ℝ → ℂ) (-f₂ - ξ)))
      = fun ξ => (a₁ * a₂) * (conj (𝓕 (g : ℝ → ℂ) (f₁ - ξ)) * 𝓕 (g : ℝ → ℂ) (-f₂ - ξ)) :=
    funext fun ξ => by ring
  rw [e, integral_const_mul, integral_conj_fourier_shift g hg, show -f₂ - f₁ = -(f₁ + f₂) by ring]

theorem integrable_pair_freq (g : 𝓢(ℝ, ℂ)) (a₁ a₂ : ℂ) (f₁ f₂ : ℝ) :
    Integrable fun ξ => (a₁ * conj (𝓕 (g : ℝ → ℂ) (f₁ - ξ))) * (a₂ * 𝓕 (g : ℝ → ℂ) (-f₂ - ξ)) := by
  set G : 𝓢(ℝ, ℂ) := 𝓕 g
  have hG : ∀ ξ, (G : ℝ → ℂ) ξ = 𝓕 (g : ℝ → ℂ) ξ := fun ξ => by
    rw [SchwartzMap.fourier_coe]
  set C := SchwartzMap.seminorm ℝ 0 0 G
  have hi : Integrable fun ξ => ‖(G : ℝ → ℂ) (-f₂ - ξ)‖ :=
    (G.integrable (μ := volume)).norm.comp_sub_left (-f₂)
  have h1 := hi.const_mul (C * ‖a₁‖ * ‖a₂‖)
  refine h1.mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · have hc : Continuous (G : ℝ → ℂ) := G.continuous
    simp only [← hG]
    fun_prop
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, ← hG, ← hG]
    have hb : ‖(G : ℝ → ℂ) (f₁ - ξ)‖ ≤ C := SchwartzMap.norm_le_seminorm ℝ G _
    have h0 : 0 ≤ ‖(G : ℝ → ℂ) (-f₂ - ξ)‖ := norm_nonneg _
    calc ‖a₁‖ * ‖(G : ℝ → ℂ) (f₁ - ξ)‖ * (‖a₂‖ * ‖(G : ℝ → ℂ) (-f₂ - ξ)‖)
        = ‖(G : ℝ → ℂ) (f₁ - ξ)‖ * (‖a₁‖ * ‖a₂‖ * ‖(G : ℝ → ℂ) (-f₂ - ξ)‖) := by ring
      _ ≤ C * (‖a₁‖ * ‖a₂‖ * ‖(G : ℝ → ℂ) (-f₂ - ξ)‖) := by gcongr
      _ = C * ‖a₁‖ * ‖a₂‖ * ‖(G : ℝ → ℂ) (-f₂ - ξ)‖ := by ring

/-! ### S1 for finitely many modes: the unsplitting identity, proved -/

/-- The four two-point numbers of the state, indexed by `(j, k, s₁, s₂)`. -/
def twoPt (M : CCRModes ι A) (S : State A) (j k : ι) (s₁ s₂ : Bool) : ℂ :=
  S.ω (match s₁, s₂ with
    | false, false => M.a j * M.a k
    | false, true => star (M.a k) * M.a j
    | true, false => star (M.a j) * M.a k
    | true, true => star (M.a j) * star (M.a k))

omit [StarModule ℂ A] in
/-- **Unsplitting, PROVED for finitely many modes** (Fewster 2012 step S1,
fuentes/fewster-2012/AEI2012_arXiv.tex:1239-1252; DISENO.md E4), for ANY state:
`∫ g(t)² ω(Σ_q :X_q(t)²:) dt = ∫ Σ_q ω(:O_q(ξ)* O_q(ξ):) dξ`, and the right integrand is
integrable, and so is the left integrand (`energy` is a genuine Lebesgue integral). -/
theorem unsplit (M : CCRModes ι A) (S : State A) (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t)
    (p : Q → ι → ℂ) (ν : ι → ℝ) :
    Integrable (fun t => g t ^ 2 * S.ω (∑ q, M.nord (fieldForm p ν q t) (fieldForm p ν q t))) ∧
    Integrable (fun ξ => ∑ q, S.ω (M.nord (smearForm g p ν q ξ).star (smearForm g p ν q ξ))) ∧
      energy M S g p ν
        = ∫ ξ, ∑ q, S.ω (M.nord (smearForm g p ν q ξ).star (smearForm g p ν q ξ)) := by
  -- canonical forms of both integrands
  set T : Q → ι → ι → Bool → Bool → ℝ → ℂ := fun q j k s₁ s₂ t =>
    g t ^ 2 * ((amp (p q) s₁ j * cexpI (frq ν s₁ j * t)) * (amp (p q) s₂ k * cexpI (frq ν s₂ k * t)))
      * twoPt M S j k s₁ s₂ with hT
  set F : Q → ι → ι → Bool → Bool → ℝ → ℂ := fun q j k s₁ s₂ ξ =>
    (amp (p q) s₁ j * conj (𝓕 (g : ℝ → ℂ) (frq ν s₁ j - ξ)))
      * (amp (p q) s₂ k * 𝓕 (g : ℝ → ℂ) (-frq ν s₂ k - ξ)) * twoPt M S j k s₁ s₂ with hF
  have hTi : ∀ q j k s₁ s₂, Integrable (T q j k s₁ s₂) := fun q j k s₁ s₂ =>
    (integrable_pair_time g _ _ _ _).mul_const _
  have hFi : ∀ q j k s₁ s₂, Integrable (F q j k s₁ s₂) := fun q j k s₁ s₂ =>
    (integrable_pair_freq g _ _ _ _).mul_const _
  have hTF : ∀ q j k s₁ s₂, ∫ t, T q j k s₁ s₂ t = ∫ ξ, F q j k s₁ s₂ ξ := by
    intro q j k s₁ s₂
    simp only [hT, hF]
    rw [integral_mul_const, integral_mul_const, pair_time, pair_freq g hg]
  have hlhs : (fun t => g t ^ 2 * S.ω (∑ q, M.nord (fieldForm p ν q t) (fieldForm p ν q t)))
      = fun t => ∑ q, ∑ j, ∑ k, ∑ s₁ : Bool, ∑ s₂ : Bool, T q j k s₁ s₂ t := by
    funext t
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [omega_nord_eq]
    simp only [Finset.mul_sum, hT, fieldForm_coef, twoPt]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
    ring
  have hrhs : (fun ξ => ∑ q, S.ω (M.nord (smearForm g p ν q ξ).star (smearForm g p ν q ξ)))
      = fun ξ => ∑ q, ∑ j, ∑ k, ∑ s₁ : Bool, ∑ s₂ : Bool, F q j k s₁ s₂ ξ := by
    funext ξ
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [omega_nord_eq]
    simp only [hF, smearForm_coef, smearForm_star_coef, twoPt]
  -- integrability of nested finite sums
  have hint5 : ∀ (G : Q → ι → ι → Bool → Bool → ℝ → ℂ), (∀ q j k s₁ s₂, Integrable (G q j k s₁ s₂)) →
      Integrable (fun x => ∑ q, ∑ j, ∑ k, ∑ s₁ : Bool, ∑ s₂ : Bool, G q j k s₁ s₂ x) := by
    intro G hG
    refine integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun s₁ _ =>
        integrable_finsetSum _ fun s₂ _ => hG q j k s₁ s₂
  have hsum5 : ∀ (G : Q → ι → ι → Bool → Bool → ℝ → ℂ), (∀ q j k s₁ s₂, Integrable (G q j k s₁ s₂)) →
      ∫ x, ∑ q, ∑ j, ∑ k, ∑ s₁ : Bool, ∑ s₂ : Bool, G q j k s₁ s₂ x
        = ∑ q, ∑ j, ∑ k, ∑ s₁ : Bool, ∑ s₂ : Bool, ∫ x, G q j k s₁ s₂ x := by
    intro G hG
    rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun s₁ _ =>
        integrable_finsetSum _ fun s₂ _ => hG q j k s₁ s₂]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun s₁ _ => integrable_finsetSum _ fun s₂ _ => hG q j k s₁ s₂]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun s₁ _ =>
      integrable_finsetSum _ fun s₂ _ => hG q j k s₁ s₂]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun s₁ _ => integrable_finsetSum _ fun s₂ _ => hG q j k s₁ s₂]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [integral_finsetSum _ fun s₂ _ => hG q j k s₁ s₂]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlhs]
    exact hint5 T hTi
  · rw [hrhs]
    exact hint5 F hFi
  · unfold energy
    rw [hlhs, hrhs, hsum5 T hTi, hsum5 F hFi]
    simp only [hTF]

/-- **QEI for finitely many modes and ANY state** (no physical hypothesis): with
`P_k = Σ_q |p_{q,k}|²`, `E` is real and `E ≥ −2∫₀^∞ Σ_{q,k} |y_{q,k}(ξ)|² dξ`, where
`|y_{q,k}(ξ)| = |p_{q,k}| |𝓕g(ν_k + ξ)|`. -/
theorem qei_modes (M : CCRModes ι A) (S : State A) (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t)
    (p : Q → ι → ℂ) (ν : ι → ℝ) :
    -(2 * ∫ ξ in Ioi 0, ∑ q, ∑ k, ‖(smearForm g p ν q ξ).y k‖ ^ 2) ≤ (energy M S g p ν).re ∧
      (energy M S g p ν).im = 0 := by
  obtain ⟨-, hint, hE⟩ := unsplit M S g hg p ν
  have H := QEIHyp.ofModesSum M S (smearForm g p ν) (fun q ξ => smearForm_neg g hg p ν q ξ) hint
  rw [← hE] at H
  refine qei_of_hyp_real H ?_
  refine (integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun k _ => ?_).integrableOn
  have h := ((integrable_norm_sq_fourier g).comp_sub_left (-ν k)).const_mul (‖p q k‖ ^ 2)
  refine h.congr (Eventually.of_forall fun ξ => ?_)
  simp only [smearForm, norm_mul, Complex.norm_conj, mul_pow]

omit [DecidableEq ι] in
/-- The c-number of `qei_modes` in closed form: `Σ_{q,k} |y_{q,k}(ξ)|² = Σ_k P_k |𝓕g(ν_k+ξ)|²`. -/
theorem smearForm_cnumber (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) (p : Q → ι → ℂ)
    (ν : ι → ℝ) (ξ : ℝ) :
    ∑ q, ∑ k, ‖(smearForm g p ν q ξ).y k‖ ^ 2
      = ∑ k, (∑ q, ‖p q k‖ ^ 2) * ‖𝓕 (g : ℝ → ℂ) (ν k + ξ)‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [smearForm, norm_mul, Complex.norm_conj, mul_pow]
  rw [show -ν k - ξ = -(ν k + ξ) by ring, norm_fourier_neg_of_real hg]

end Modes

/-! ## 3. The massless scalar field in a periodic box, 1+1 -/

/-- Box modes: `(m, s)` stands for `n = ±(m+1)` (`s = false`: +, `s = true`: −), `m < N`. -/
abbrev BoxMode (N : ℕ) := Fin N × Bool

/-- `ω_n = 2π|n|/L`. -/
def boxOmega (L : ℝ) {N : ℕ} (i : BoxMode N) : ℝ := 2 * π * ((i.1 : ℝ) + 1) / L

/-- `k_n = 2πn/L`. -/
def boxK (L : ℝ) {N : ℕ} (i : BoxMode N) : ℝ := (if i.2 then -1 else 1) * boxOmega L i

/-- Frequency in cycles, `ν_n = ω_n/2π = |n|/L`. -/
def boxNu (L : ℝ) {N : ℕ} (i : BoxMode N) : ℝ := ((i.1 : ℝ) + 1) / L

/-- Mode function of the field, `u_n(t,x) = (2Lω_n)^{−1/2} e^{−iω_n t + i k_n x}`, so that
`φ(t,x) = Σ_n (u_n(t,x) a_n + conj u_n(t,x) a_n†)` (DISENO.md, E1). -/
def boxMode (L : ℝ) {N : ℕ} (i : BoxMode N) (t x : ℝ) : ℂ :=
  ((Real.sqrt (2 * L * boxOmega L i))⁻¹ : ℝ) *
    Complex.exp (↑(-(boxOmega L i * t) + boxK L i * x) * Complex.I)

/-- Amplitudes of `X_t = ∂_tφ/√2` (`q = false`) and `X_x = ∂_xφ/√2` (`q = true`) at `x = 0`. -/
def boxP (L : ℝ) {N : ℕ} (q : Bool) (i : BoxMode N) : ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ) * (if q then Complex.I * boxK L i else -Complex.I * boxOmega L i) *
    ((Real.sqrt (2 * L * boxOmega L i))⁻¹ : ℝ)

theorem boxOmega_pos {L : ℝ} (hL : 0 < L) {N : ℕ} (i : BoxMode N) : 0 < boxOmega L i := by
  unfold boxOmega; positivity

theorem boxNu_eq (L : ℝ) (hL : L ≠ 0) {N : ℕ} (i : BoxMode N) :
    boxNu L i = boxOmega L i / (2 * π) := by
  unfold boxNu boxOmega
  field_simp

/-- `X_t(t) = ∂_tφ(t,0)/√2`: the `a`-coefficient of `fieldForm (boxP L) (boxNu L) false t` is
`(1/√2) ∂_t u_n(t, 0)`. -/
theorem boxMode_hasDerivAt_t {L : ℝ} (hL : 0 < L) {N : ℕ} (i : BoxMode N) (t : ℝ) :
    HasDerivAt (fun t => boxMode L i t 0)
      (((Real.sqrt 2 : ℝ) : ℂ) * (boxP L false i * cexpI (-boxNu L i * t))) t := by
  have hr : HasDerivAt (fun t : ℝ => -(boxOmega L i * t) + boxK L i * 0) (-boxOmega L i) t := by
    have := ((hasDerivAt_id t).const_mul (boxOmega L i)).neg.add_const (boxK L i * 0)
    simpa using this
  have hd : HasDerivAt (fun t : ℝ => (↑(-(boxOmega L i * t) + boxK L i * 0) * Complex.I : ℂ))
      (((-boxOmega L i : ℝ) : ℂ) * Complex.I) t := hr.ofReal_comp.mul_const Complex.I
  have h := (hd.cexp).const_mul (((Real.sqrt (2 * L * boxOmega L i))⁻¹ : ℝ) : ℂ)
  unfold boxMode
  convert h using 1
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  have hc : cexpI (-boxNu L i * t)
      = Complex.exp (↑(-(boxOmega L i * t) + boxK L i * 0) * Complex.I) := by
    unfold cexpI
    congr 1
    rw [boxNu_eq L hL.ne']
    push_cast
    field_simp
    ring
  rw [hc]
  simp only [boxP, Bool.false_eq_true, ↓reduceIte]
  rw [Complex.ofReal_neg]
  linear_combination (-(boxOmega L i : ℂ) * Complex.I *
    (((Real.sqrt (2 * L * boxOmega L i))⁻¹ : ℝ) : ℂ) *
    Complex.exp (↑(-(boxOmega L i * t) + boxK L i * 0) * Complex.I)) * hs

/-- `X_x(t) = ∂_xφ(t,0)/√2`: the `a`-coefficient of `fieldForm (boxP L) (boxNu L) true t` is
`(1/√2) ∂_x u_n(t, x)|_{x=0}`. -/
theorem boxMode_hasDerivAt_x {L : ℝ} (hL : 0 < L) {N : ℕ} (i : BoxMode N) (t : ℝ) :
    HasDerivAt (fun x => boxMode L i t x)
      (((Real.sqrt 2 : ℝ) : ℂ) * (boxP L true i * cexpI (-boxNu L i * t))) 0 := by
  have hr : HasDerivAt (fun x : ℝ => -(boxOmega L i * t) + boxK L i * x) (boxK L i) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (boxK L i)).const_add (-(boxOmega L i * t))
    simpa using this
  have hd : HasDerivAt (fun x : ℝ => (↑(-(boxOmega L i * t) + boxK L i * x) * Complex.I : ℂ))
      (((boxK L i : ℝ) : ℂ) * Complex.I) 0 := hr.ofReal_comp.mul_const Complex.I
  have h := (hd.cexp).const_mul (((Real.sqrt (2 * L * boxOmega L i))⁻¹ : ℝ) : ℂ)
  unfold boxMode
  convert h using 1
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  have hc : cexpI (-boxNu L i * t)
      = Complex.exp (↑(-(boxOmega L i * t) + boxK L i * 0) * Complex.I) := by
    unfold cexpI
    congr 1
    rw [boxNu_eq L hL.ne']
    push_cast
    field_simp
    ring
  rw [hc]
  simp only [boxP, ↓reduceIte]
  linear_combination ((boxK L i : ℂ) * Complex.I *
    (((Real.sqrt (2 * L * boxOmega L i))⁻¹ : ℝ) : ℂ) *
    Complex.exp (↑(-(boxOmega L i * t) + boxK L i * 0) * Complex.I)) * hs

/-- Mode weight: `|p_t|² + |p_x|² = ω_n/(2L) = π|n|/L²` (DISENO.md, E1). -/
theorem box_weight {L : ℝ} (hL : 0 < L) {N : ℕ} (i : BoxMode N) :
    ∑ q, ‖boxP L q i‖ ^ 2 = π * ((i.1 : ℝ) + 1) / L ^ 2 := by
  have hω := boxOmega_pos hL i
  have hk2 : boxK L i ^ 2 = boxOmega L i ^ 2 := by
    unfold boxK; split_ifs <;> ring
  rw [Fintype.sum_bool]
  simp only [boxP, ↓reduceIte, Bool.false_eq_true, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, one_mul, norm_neg, mul_pow, sq_abs]
  rw [inv_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity), hk2]
  unfold boxOmega
  field_simp
  ring

/-- `∫ g(t)² ⟨:T₀₀(t, 0):⟩ dt` for the box field with modes `n = ±1, …, ±N`, any CCR realisation
`M` and any state `S`: `T₀₀ = :X_t²: + :X_x²:`. -/
def boxEnergy {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (L : ℝ) (N : ℕ)
    (M : CCRModes (BoxMode N) A) (S : State A) (g : 𝓢(ℝ, ℂ)) : ℂ :=
  energy M S g (boxP L) (boxNu L)

theorem box_cnumber_eq {L : ℝ} (hL : 0 < L) (N : ℕ) (g : 𝓢(ℝ, ℂ))
    (hg : ∀ t, conj (g t) = g t) (ξ : ℝ) :
    ∑ q, ∑ k, ‖(smearForm g (boxP L : Bool → BoxMode N → ℂ) (boxNu L) q ξ).y k‖ ^ 2
      = boxC g L N ξ := by
  rw [smearForm_cnumber g hg, Fintype.sum_prod_type]
  simp only [box_weight hL, Fintype.sum_bool, boxNu]
  rw [boxC, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- **QEI in the box, 1+1, massless, field truncated to N modes per sign — no physical
hypothesis** (DISENO.md, E6): for every `N`, every realisation `M` of the CCR and every state
`S`, `∫ g² ⟨:T₀₀:⟩ dt` is real and `≥ −(1/4π)∫|g′|² − (2π/L)∫₀^∞ u|𝓕g(u)|² du`.
Fewster–Eveson type, weaker than FE by the explicit O(1/L) term; uniform in `N`.  The limit
N → ∞ is in QEI_M3 §3 (`qei_box_1p1_all_modes`); L → ∞ of the energy is not in Lean.
Hypotheses: only `CCRModes`, `State` (definitions), `0 < L`, `g` real Schwartz. -/
theorem qei_box_1p1 {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L) (N : ℕ)
    (M : CCRModes (BoxMode N) A) (S : State A) :
    -((1 / (4 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (2 * π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
      ≤ (boxEnergy L N M S g).re ∧ (boxEnergy L N M S g).im = 0 := by
  obtain ⟨h1, h2⟩ := qei_modes M S g hg (boxP L) (boxNu L)
  simp only [box_cnumber_eq hL N g hg] at h1
  refine ⟨le_trans ?_ h1, h2⟩
  linarith [(box_cnumber_le g hg hL N).2]

/-- Non-vacuity only: `qei_box_1p1` applies to the Fock vacuum of M1 for every `N`.  In the
vacuum E = 0, so this example has no content; a state with E < 0 is `box_energy_neg` (QEI_M3). -/
theorem qei_box_1p1_fock (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L)
    (N : ℕ) :
    -((1 / (4 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (2 * π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
      ≤ (boxEnergy L N (Fock.fockModes (BoxMode N)) (Fock.vacuum (BoxMode N)) g).re :=
  (qei_box_1p1 g hg hL N _ _).1

/-- As `L → ∞` the CONSTANT of the box bound tends to the Fewster–Eveson constant
`(1/4π)∫|g′|²`.  Trivial (`a/L → 0`): it does not relate the box to the continuum.  The
two-sided statement for the box c-number itself is `two_integral_boxC_tendsto` (QEI_M3). -/
theorem qei_box_bound_tendsto (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun L : ℝ => (1 / (4 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (2 * π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
      atTop (𝓝 ((1 / (4 * π)) * ∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)) := by
  have h : Tendsto (fun L : ℝ => (2 * π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
      atTop (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul
      (2 * π * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
    rw [mul_zero] at h0
    refine h0.congr fun L => ?_
    ring
  simpa using (tendsto_const_nhds (x := (1 / (4 * π)) * ∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)).add h

/-! ## 4. The continuum: Fewster–Eveson from the named interface -/

/-- **Fewster–Eveson constant, 1+1, massless, FROM THE INTERFACE**
(fuentes/fewster-eveson-1998/bound.tex:447-456).  Analysis only: if `E` and `h` satisfy the named
interface `QEIHyp` (Fewster 2012, S1–S3, all HYPOTHESES) with the c-number `vacC g` (a
DEFINITION, S4), then `E` is real and `E ≥ −(1/4π)∫|g′|²`.  `QEIHyp` does not mention any field
or state: that the continuum free field satisfies it is Fewster 2012's theorem
(AEI2012:1281-1288), cited, not proved. -/
theorem qei_flat_1p1_of_interface (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {E : ℂ}
    (H : QEIHyp E fun ξ => (vacC g ξ : ℂ)) :
    -((1 / (4 * π)) * ∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2) ≤ E.re ∧ E.im = 0 := by
  obtain ⟨hi, he⟩ := two_integral_vacC g hg
  have h := qei_of_hyp_real H hi
  rwa [he] at h

/-- **Fewster–Eveson constant, 3+1, massless, FROM THE INTERFACE**
(fuentes/fewster-eveson-1998/bound.tex:487-492).  Same caveats as `qei_flat_1p1_of_interface`,
with the c-number `vacC3 g` (a definition): `E ≥ −(1/16π²)∫|g″|²`. -/
theorem qei_flat_3p1_of_interface (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {E : ℂ}
    (H : QEIHyp E fun ξ => (vacC3 g ξ : ℂ)) :
    -((1 / (16 * π ^ 2)) * ∫ t, ‖deriv (deriv (g : ℝ → ℂ)) t‖ ^ 2) ≤ E.re ∧ E.im = 0 := by
  obtain ⟨hi, he⟩ := two_integral_vacC3 g hg
  have h := qei_of_hyp_real H hi
  rwa [he] at h

/-- Consistency of the continuum interfaces: the TRIVIAL witness `h = 0`, `E = 0` (uses only
`vacC`, `vacC3 ≥ 0`).  It shows the hypotheses are not contradictory; it does NOT show that the
interface with `vacC` describes the Minkowski vacuum (that is the cited part). -/
def QEIHyp.vac1p1 (g : 𝓢(ℝ, ℂ)) : QEIHyp 0 fun ξ => (vacC g ξ : ℂ) :=
  QEIHyp.trivial fun ξ _ => Complex.zero_le_real.mpr (vacC_nonneg g ξ)

def QEIHyp.vac3p1 (g : 𝓢(ℝ, ℂ)) : QEIHyp 0 fun ξ => (vacC3 g ξ : ℂ) :=
  QEIHyp.trivial fun ξ _ => Complex.zero_le_real.mpr (vacC3_nonneg g ξ)

end QEI
