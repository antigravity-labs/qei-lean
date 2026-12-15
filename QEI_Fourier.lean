/-
Line 17 — Quantum energy inequalities (QEI), milestone M2, analytic half:
Fourier/Plancherel, derivatives and the integrals that turn the quantum positivity of M1 into
explicit constants.  Design: DISENO.md (§Convención y ecuaciones, E4–E6; §Hitos, M2).
Pure analysis: this file does NOT import QEI_M1 and contains no physics hypothesis.

Convention (Mathlib): `𝓕 h ξ = ∫ exp(−2πitξ) h(t) dt`, ξ in cycles (DISENO.md §Convención).
Windows `g : 𝓢(ℝ, ℂ)` are real-valued (`∀ t, conj (g t) = g t`); the sampling function is `g²`.

What is PROVED here (no `sorry`, no new `axiom`/`opaque`):
* `fourier_neg_of_real`:  𝓕g(−ξ) = conj 𝓕g(ξ) for real g.
* `fourier_modulate`:  𝓕(e^{2πict} g)(ξ) = 𝓕g(ξ − c).
* `integral_conj_fourier_shift` (modulated Parseval, DISENO E4):
      ∫ conj 𝓕g(a−ξ) · 𝓕g(b−ξ) dξ = 𝓕(g²)(b − a).
* `integral_norm_sq_deriv`, `integral_norm_sq_deriv2` (Plancherel with derivatives):
      ∫|g′|² = ∫(2πξ)²|𝓕g|²,   ∫|g″|² = ∫(2πξ)⁴|𝓕g|².
* `integral_Ioi_Ioi_pow` (Tonelli/Fubini for the c-number, DISENO E6):
      ∫₀^∞∫₀^∞ κⁿ φ(κ+ξ) dκ dξ = (1/(n+1)) ∫₀^∞ u^{n+1} φ(u) du.
* `two_integral_vacC` (1+1, massless):  2∫₀^∞ vacC = (1/4π)∫|g′|²   (Fewster–Eveson constant).
* `two_integral_vacC3` (3+1, massless): 2∫₀^∞ vacC3 = (1/16π²)∫|g″|²  (Fewster–Eveson 4D).
* `vacC_eq_integral_R1`, `vacC3_eq_integral_R3`: REWRITINGS of the definitions of `vacC`,
  `vacC3` as `∫_{ℝ^d} π|κ| |𝓕g(|κ|+ξ)|² dᵈκ` (d = 1, 3; radial integral with Mathlib's
  `integral_fun_norm_addHaar` and `volume_ball_fin_three`), i.e. the integral whose Riemann sums
  are the box weights `π|n|/L^{d+1}`.  They do not prove any limit; `vacC`, `vacC3` are
  DEFINITIONS (Fewster 2012 step S4), not derived from the Minkowski two-point function.
* `flanagan_integrand`: only the pointwise identity (f′)²/f = 4(g′)² for f = g², g ≠ 0
  (it rewrites FE's bound in Flanagan's variables; it is NOT Flanagan's optimal bound).
* `box_cnumber_le` (box of length L, N modes per sign, DISENO E6):
      2∫₀^∞ c_box ≤ (1/4π)∫|g′|² + (2π/L)∫₀^∞ u|𝓕g(u)|² du.

Compile ALONE, with nice (the machine is loaded):  ./compila.sh QEI_Fourier.lean
-/
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open MeasureTheory Set ComplexConjugate FourierTransform SchwartzMap
open scoped Real

noncomputable section

namespace QEI

/-! ## 1. Real windows: reflection and modulation -/

/-- For a real function, `𝓕g(−ξ) = conj 𝓕g(ξ)` (Hermitian symmetry). -/
theorem fourier_neg_of_real {g : ℝ → ℂ} (hg : ∀ t, conj (g t) = g t) (ξ : ℝ) :
    𝓕 g (-ξ) = conj (𝓕 g ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  congr 1
  ext t
  rw [smul_eq_mul, smul_eq_mul, map_mul, hg, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  congr 2
  push_cast
  ring

theorem norm_fourier_neg_of_real {g : ℝ → ℂ} (hg : ∀ t, conj (g t) = g t) (ξ : ℝ) :
    ‖𝓕 g (-ξ)‖ = ‖𝓕 g ξ‖ := by
  rw [fourier_neg_of_real hg, Complex.norm_conj]

/-- Modulation shifts the Fourier transform: `𝓕(e^{2πict} g)(ξ) = 𝓕g(ξ − c)`. -/
theorem fourier_modulate (g : ℝ → ℂ) (c ξ : ℝ) :
    𝓕 (fun t : ℝ => Complex.exp (↑(2 * π * c * t) * Complex.I) * g t) ξ = 𝓕 g (ξ - c) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  ext t
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem hasTemperateGrowth_modulation (c : ℝ) :
    (fun t : ℝ => Complex.exp (↑(2 * π * c * t) * Complex.I)).HasTemperateGrowth := by
  have h : (fun t : ℝ => (2 * π * c * t : ℝ)).HasTemperateGrowth := by fun_prop
  exact Complex.hasTemperateGrowth_exp_mul_I.comp h

/-- The modulated window `t ↦ e^{2πict} g(t)` as a Schwartz function. -/
def modulate (g : 𝓢(ℝ, ℂ)) (c : ℝ) : 𝓢(ℝ, ℂ) :=
  smulLeftCLM ℂ (fun t : ℝ => Complex.exp (↑(2 * π * c * t) * Complex.I)) g

theorem modulate_apply (g : 𝓢(ℝ, ℂ)) (c t : ℝ) :
    modulate g c t = Complex.exp (↑(2 * π * c * t) * Complex.I) * g t := by
  rw [modulate, smulLeftCLM_apply_apply (hasTemperateGrowth_modulation c), smul_eq_mul]

/-- **Modulated Parseval** (DISENO.md, E4; checked in `comprobaciones/diseno_m1m2.json`, M2b):
for a real Schwartz window, `∫ conj 𝓕g(a−ξ) · 𝓕g(b−ξ) dξ = 𝓕(g²)(b − a)`. -/
theorem integral_conj_fourier_shift (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) (a b : ℝ) :
    ∫ ξ, conj (𝓕 (g : ℝ → ℂ) (a - ξ)) * 𝓕 (g : ℝ → ℂ) (b - ξ)
      = 𝓕 (fun t => g t ^ 2) (b - a) := by
  have hF : ∀ c ξ, 𝓕 (modulate g c : ℝ → ℂ) ξ = 𝓕 (g : ℝ → ℂ) (ξ - c) := by
    intro c ξ
    rw [show (modulate g c : ℝ → ℂ) = fun t => Complex.exp (↑(2 * π * c * t) * Complex.I) * g t
      from funext (modulate_apply g c)]
    exact fourier_modulate _ _ _
  have h1 : ∫ ξ, conj (𝓕 (g : ℝ → ℂ) (a - ξ)) * 𝓕 (g : ℝ → ℂ) (b - ξ)
      = ∫ ξ, conj (𝓕 (modulate g (-a) : ℝ → ℂ) ξ) * 𝓕 (modulate g (-b) : ℝ → ℂ) ξ := by
    have e : (fun ξ => conj (𝓕 (g : ℝ → ℂ) (a - ξ)) * 𝓕 (g : ℝ → ℂ) (b - ξ))
        = fun ξ => (fun ξ => conj (𝓕 (modulate g (-a) : ℝ → ℂ) ξ)
            * 𝓕 (modulate g (-b) : ℝ → ℂ) ξ) (-ξ) := funext fun ξ => by
      simp only [hF]
      ring_nf
    rw [e]
    exact integral_neg_eq_self (fun ξ => conj (𝓕 (modulate g (-a) : ℝ → ℂ) ξ)
      * 𝓕 (modulate g (-b) : ℝ → ℂ) ξ) volume
  have h2 := SchwartzMap.integral_inner_fourier_fourier (modulate g (-a)) (modulate g (-b))
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe] at h2
  have e1 : ∀ z w : ℂ, inner ℂ z w = conj z * w := fun z w => RCLike.inner_apply' z w
  simp only [e1] at h2
  rw [h1]
  rw [h2, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  ext t
  rw [modulate_apply, modulate_apply, map_mul, hg, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, smul_eq_mul]
  have e : Complex.exp (↑(2 * π * -a * t) * -Complex.I) * g t
        * (Complex.exp (↑(2 * π * -b * t) * Complex.I) * g t)
      = (Complex.exp (↑(2 * π * -a * t) * -Complex.I)
          * Complex.exp (↑(2 * π * -b * t) * Complex.I)) * g t ^ 2 := by ring
  rw [e, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-! ## 2. Plancherel with derivatives -/

/-- `∫ |g′|² = ∫ (2πξ)² |𝓕g(ξ)|²` (Plancherel + `𝓕(g′) = 2πiξ 𝓕g`). -/
theorem integral_norm_sq_deriv (f : 𝓢(ℝ, ℂ)) :
    ∫ x, ‖deriv (f : ℝ → ℂ) x‖ ^ 2 = ∫ ξ : ℝ, (2 * π * ξ) ^ 2 * ‖𝓕 (f : ℝ → ℂ) ξ‖ ^ 2 := by
  have hP := SchwartzMap.integral_norm_sq_fourier (derivCLM ℂ ℂ f)
  have hD : 𝓕 ((derivCLM ℂ ℂ f : 𝓢(ℝ, ℂ)) : ℝ → ℂ)
      = fun ξ : ℝ ↦ (2 * π * Complex.I * ξ) • 𝓕 (f : ℝ → ℂ) ξ :=
    Real.fourier_deriv f.integrable f.differentiable (derivCLM ℂ ℂ f).integrable
  rw [SchwartzMap.fourier_coe, hD] at hP
  simp only [derivCLM_apply] at hP
  rw [← hP]
  congr 1
  ext ξ
  rw [norm_smul, mul_pow]
  congr 1
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [mul_pow, mul_pow, sq_abs]
  ring

/-- `𝓕(g′)(ξ) = 2πiξ 𝓕g(ξ)` pointwise, for Schwartz `g`. -/
theorem fourier_deriv_apply (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (deriv (f : ℝ → ℂ)) ξ = (2 * π * Complex.I * ξ) * 𝓕 (f : ℝ → ℂ) ξ := by
  have hD := Real.fourier_deriv f.integrable f.differentiable (derivCLM ℂ ℂ f).integrable
  rw [hD]
  rfl

/-- `∫ |g″|² = ∫ (2πξ)⁴ |𝓕g(ξ)|²` (used for 3+1). -/
theorem integral_norm_sq_deriv2 (f : 𝓢(ℝ, ℂ)) :
    ∫ x, ‖deriv (deriv (f : ℝ → ℂ)) x‖ ^ 2 = ∫ ξ : ℝ, (2 * π * ξ) ^ 4 * ‖𝓕 (f : ℝ → ℂ) ξ‖ ^ 2 := by
  have h := integral_norm_sq_deriv (derivCLM ℂ ℂ f)
  rw [show ((derivCLM ℂ ℂ f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = deriv (f : ℝ → ℂ) from
    funext fun x => derivCLM_apply ℂ f x] at h
  rw [h]
  congr 1
  ext ξ
  rw [fourier_deriv_apply, norm_mul, mul_pow]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  simp only [mul_pow, sq_abs]
  ring

/-! ## 3. Integrability of moments of `|𝓕g|²` -/

/-- `ξ ↦ ξⁿ ‖f ξ‖²` is integrable for Schwartz `f`. -/
theorem integrable_pow_mul_norm_sq (f : 𝓢(ℝ, ℂ)) (n : ℕ) :
    Integrable (fun ξ : ℝ => ξ ^ n * ‖f ξ‖ ^ 2) := by
  set C := SchwartzMap.seminorm ℝ 0 0 f
  have h1 := (f.integrable_pow_mul volume n).const_mul C
  refine h1.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, norm_pow, norm_norm]
  have hb : ‖f ξ‖ ≤ C := SchwartzMap.norm_le_seminorm ℝ f ξ
  calc |ξ| ^ n * ‖f ξ‖ ^ 2 = (|ξ| ^ n * ‖f ξ‖) * ‖f ξ‖ := by ring
    _ ≤ (|ξ| ^ n * ‖f ξ‖) * C := by gcongr
    _ = C * (‖ξ‖ ^ n * ‖f ξ‖) := by rw [Real.norm_eq_abs]; ring

/-- `‖𝓕g‖²` and its moments are integrable (the Fourier transform of a Schwartz function is
Schwartz). -/
theorem integrable_pow_mul_norm_sq_fourier (g : 𝓢(ℝ, ℂ)) (n : ℕ) :
    Integrable (fun ξ : ℝ => ξ ^ n * ‖𝓕 (g : ℝ → ℂ) ξ‖ ^ 2) := by
  have h := integrable_pow_mul_norm_sq (𝓕 g) n
  rwa [SchwartzMap.fourier_coe] at h

theorem integrable_norm_sq_fourier (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun ξ : ℝ => ‖𝓕 (g : ℝ → ℂ) ξ‖ ^ 2) := by
  simpa using integrable_pow_mul_norm_sq_fourier g 0

theorem continuous_norm_sq_fourier (g : 𝓢(ℝ, ℂ)) :
    Continuous (fun ξ : ℝ => ‖𝓕 (g : ℝ → ℂ) ξ‖ ^ 2) := by
  have h : Continuous ((𝓕 g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := (𝓕 g).continuous
  rw [SchwartzMap.fourier_coe] at h
  fun_prop

/-! ## 4. Even functions, translations on the half line, and the Tonelli step -/

/-- For an even function, `∫_ℝ ψ = 2 ∫₀^∞ ψ`. -/
theorem integral_of_even {ψ : ℝ → ℝ} (hψ : ∀ u, ψ (-u) = ψ u) :
    ∫ u, ψ u = 2 * ∫ u in Ioi 0, ψ u := by
  have h : (fun u => ψ |u|) = ψ := funext fun u => by
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_neg hu, hψ]
  rw [← integral_comp_abs (f := ψ), h]

/-- Translation on the half line: `∫₀^∞ G(κ + c) dκ = ∫_c^∞ G(u) du`. -/
theorem setIntegral_Ioi_comp_add (G : ℝ → ℝ) (c : ℝ) :
    ∫ κ in Ioi 0, G (κ + c) = ∫ u in Ioi c, G u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) (fun u => (Ioi c).indicator G u) c]
  congr 1
  ext κ
  simp only [indicator, mem_Ioi, lt_add_iff_pos_left]

/-- **Tonelli step of the c-number** (DISENO.md, E6; checked in `diseno_m1m2.json`):
for continuous `φ ≥ 0` with `u^{n+1} φ(u)` integrable on `(0, ∞)`,
`∫₀^∞ (∫₀^∞ κⁿ φ(κ+ξ) dκ) dξ = (1/(n+1)) ∫₀^∞ u^{n+1} φ(u) du`, and the inner integral is
integrable in `ξ` on `(0, ∞)`. -/
theorem integral_Ioi_Ioi_pow {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ0 : ∀ u, 0 ≤ φ u) (n : ℕ)
    (hint : IntegrableOn (fun u => u ^ (n + 1) * φ u) (Ioi 0)) :
    IntegrableOn (fun ξ => ∫ κ in Ioi 0, κ ^ n * φ (κ + ξ)) (Ioi 0) ∧
      ∫ ξ in Ioi 0, ∫ κ in Ioi 0, κ ^ n * φ (κ + ξ)
        = (1 / ((n : ℝ) + 1)) * ∫ u in Ioi 0, u ^ (n + 1) * φ u := by
  -- the integrand on the triangle `0 < ξ < u`
  set S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2} with hSdef
  have hS : MeasurableSet S := by
    have h := (measurableSet_lt (f := fun _ : ℝ × ℝ => (0 : ℝ)) measurable_const
      measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)
    exact h
  set F : ℝ × ℝ → ℝ := S.indicator (fun p => (p.2 - p.1) ^ n * φ p.2) with hFdef
  have hF0 : ∀ p, 0 ≤ F p := fun p => by
    simp only [hFdef, indicator]
    split_ifs with h
    · exact mul_nonneg (pow_nonneg (by linarith [h.2]) n) (hφ0 _)
    · exact le_refl 0
  -- slices in `ξ` (fixed `u`)
  have hslice_ξ : ∀ u, (fun ξ => F (ξ, u)) = (Ioo 0 u).indicator (fun ξ => (u - ξ) ^ n * φ u) :=
    fun u => funext fun ξ => by
      simp only [hFdef, indicator, hSdef, mem_ofPred_eq, mem_Ioo]
  have hint_ξ : ∀ u, Integrable (fun ξ => F (ξ, u)) := fun u => by
    rw [hslice_ξ]
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioo
    exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have hval_ξ : ∀ u, ∫ ξ, F (ξ, u) = (Ioi 0).indicator (fun u => u ^ (n + 1) / ((n : ℝ) + 1) * φ u) u := by
    intro u
    rw [hslice_ξ, integral_indicator measurableSet_Ioo]
    simp only [indicator, mem_Ioi]
    split_ifs with hu
    · rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le,
        intervalIntegral.integral_comp_sub_left (fun x => x ^ n) u, sub_self, sub_zero, integral_pow]
      simp
    · rw [Ioo_eq_empty (by linarith), Measure.restrict_empty, integral_zero_measure]
  -- slices in `u` (fixed `ξ`)
  have hval_u : ∀ ξ, ∫ u, F (ξ, u) = (Ioi 0).indicator (fun ξ => ∫ κ in Ioi 0, κ ^ n * φ (κ + ξ)) ξ := by
    intro ξ
    simp only [indicator, mem_Ioi]
    split_ifs with hξ
    · have e : (fun u => F (ξ, u)) = (Ioi ξ).indicator (fun u => (u - ξ) ^ n * φ u) :=
        funext fun u => by simp only [hFdef, indicator, hSdef, mem_ofPred_eq, mem_Ioi, hξ, true_and]
      rw [e, integral_indicator measurableSet_Ioi, ← setIntegral_Ioi_comp_add]
      simp only [add_sub_cancel_right]
    · have e : (fun u => F (ξ, u)) = fun _ => 0 :=
        funext fun u => by simp only [hFdef, indicator, hSdef, mem_ofPred_eq, hξ, false_and, ↓reduceIte]
      rw [e, integral_zero]
  -- integrability on the product
  have hmeas : AEStronglyMeasurable F (volume.prod volume) :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ => (p.2 - p.1) ^ n * φ p.2).aestronglyMeasurable).indicator hS
  have hFint : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨Filter.Eventually.of_forall hint_ξ, ?_⟩
    have e : (fun u => ∫ ξ, ‖F (ξ, u)‖) = (Ioi 0).indicator (fun u => u ^ (n + 1) / ((n : ℝ) + 1) * φ u) := by
      funext u
      rw [← hval_ξ]
      congr 1
      ext ξ
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 _)]
    rw [e]
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioi
    have : (fun u : ℝ => u ^ (n + 1) / ((n : ℝ) + 1) * φ u)
        = fun u => (1 / ((n : ℝ) + 1)) * (u ^ (n + 1) * φ u) := funext fun u => by ring
    rw [this]
    exact hint.const_mul _
  -- Fubini both ways
  have h1 := integral_prod F hFint
  have h2 := integral_prod_symm F hFint
  simp only [hval_u, hval_ξ] at h1 h2
  rw [integral_indicator measurableSet_Ioi] at h1 h2
  refine ⟨?_, ?_⟩
  · have hl := hFint.integral_prod_left
    simp only [hval_u] at hl
    exact (integrable_indicator_iff measurableSet_Ioi).mp hl
  · rw [← h1, h2, ← integral_const_mul]
    congr 1
    ext u
    ring

/-! ## 5. The vacuum c-numbers and the Fewster–Eveson constants -/

/-- `π ∫_ℝ ξ² |𝓕g|² = 2π ∫₀^∞ ξ² |𝓕g|² = (1/4π) ∫ |g′|²` for a real Schwartz window. -/
theorem two_pi_integral_Ioi_sq (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) :
    2 * π * ∫ u in Ioi 0, u ^ 2 * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2
      = (1 / (4 * π)) * ∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2 := by
  rw [integral_norm_sq_deriv]
  have hev := integral_of_even (ψ := fun u => u ^ 2 * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
    (fun u => by simp only [norm_fourier_neg_of_real hg, even_two.neg_pow])
  have e : (fun ξ : ℝ => (2 * π * ξ) ^ 2 * ‖𝓕 (g : ℝ → ℂ) ξ‖ ^ 2)
      = fun ξ => (4 * π ^ 2) * (ξ ^ 2 * ‖𝓕 (g : ℝ → ℂ) ξ‖ ^ 2) := funext fun ξ => by ring
  rw [e, integral_const_mul, hev]
  field_simp

/-- Same with the fourth moment: `2π² ∫₀^∞ ξ⁴ |𝓕g|² = (1/16π²) ∫ |g″|²`. -/
theorem two_pi_sq_integral_Ioi_pow4 (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) :
    2 * π ^ 2 * ∫ u in Ioi 0, u ^ 4 * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2
      = (1 / (16 * π ^ 2)) * ∫ t, ‖deriv (deriv (g : ℝ → ℂ)) t‖ ^ 2 := by
  rw [integral_norm_sq_deriv2]
  have hev := integral_of_even (ψ := fun u => u ^ 4 * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
    (fun u => by simp only [norm_fourier_neg_of_real hg, (by decide : Even 4).neg_pow])
  have e : (fun ξ : ℝ => (2 * π * ξ) ^ 4 * ‖𝓕 (g : ℝ → ℂ) ξ‖ ^ 2)
      = fun ξ => (16 * π ^ 4) * (ξ ^ 4 * ‖𝓕 (g : ℝ → ℂ) ξ‖ ^ 2) := funext fun ξ => by ring
  rw [e, integral_const_mul, hev]
  field_simp

/-- **Minkowski vacuum c-number, 1+1, massless** (Fewster 2012 step S4,
fuentes/fewster-2012/AEI2012_arXiv.tex:1373-1389, in Mathlib's convention; DISENO.md E6):
`vacC g ξ = 2π ∫₀^∞ κ |𝓕g(κ+ξ)|² dκ`.  A DEFINITION (not derived in Lean from the two-point
function).  Its pointwise relation to the box c-number `boxC` (Riemann sum with κ = m/L) is only
numerical (`qei_checks.py`, D5); the integrated two-sided limit `2∫boxC → 2∫vacC` is proved in
QEI_M3 (`two_integral_boxC_tendsto`). -/
def vacC (g : 𝓢(ℝ, ℂ)) (ξ : ℝ) : ℝ :=
  2 * π * ∫ κ in Ioi 0, κ * ‖𝓕 (g : ℝ → ℂ) (κ + ξ)‖ ^ 2

/-- **Minkowski vacuum c-number, 3+1, massless**, radial form (angular integral done:
`∫_{ℝ³} π|κ| φ(|κ|+ξ) d³κ = 4π² ∫₀^∞ κ³ φ(κ+ξ) dκ`, proved below as `vacC3_eq_integral_R3`):
`vacC3 g ξ = 4π² ∫₀^∞ κ³ |𝓕g(κ+ξ)|² dκ`. -/
def vacC3 (g : 𝓢(ℝ, ℂ)) (ξ : ℝ) : ℝ :=
  4 * π ^ 2 * ∫ κ in Ioi 0, κ ^ 3 * ‖𝓕 (g : ℝ → ℂ) (κ + ξ)‖ ^ 2

theorem vacC_nonneg (g : 𝓢(ℝ, ℂ)) (ξ : ℝ) : 0 ≤ vacC g ξ := by
  unfold vacC
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun κ hκ => ?_)
  exact mul_nonneg (le_of_lt hκ) (sq_nonneg _)

theorem vacC3_nonneg (g : 𝓢(ℝ, ℂ)) (ξ : ℝ) : 0 ≤ vacC3 g ξ := by
  unfold vacC3
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun κ hκ => ?_)
  exact mul_nonneg (pow_nonneg (le_of_lt hκ) 3) (sq_nonneg _)

/-- **The Fewster–Eveson constant in 1+1** (DISENO.md, E6):
`vacC` is integrable on `(0,∞)` and `2 ∫₀^∞ vacC = (1/4π) ∫ |g′|²`. -/
theorem two_integral_vacC (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) :
    IntegrableOn (vacC g) (Ioi 0) ∧
      2 * ∫ ξ in Ioi 0, vacC g ξ = (1 / (4 * π)) * ∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2 := by
  have hT := integral_Ioi_Ioi_pow (continuous_norm_sq_fourier g)
    (fun u => sq_nonneg _) 1 (integrable_pow_mul_norm_sq_fourier g 2).integrableOn
  simp only [pow_one] at hT
  refine ⟨hT.1.const_mul (2 * π), ?_⟩
  unfold vacC
  rw [integral_const_mul, hT.2, ← two_pi_integral_Ioi_sq g hg]
  norm_num
  ring

/-- **The Fewster–Eveson constant in 3+1** (fuentes/fewster-eveson-1998/bound.tex:487-492):
`vacC3` is integrable on `(0,∞)` and `2 ∫₀^∞ vacC3 = (1/16π²) ∫ |g″|²`. -/
theorem two_integral_vacC3 (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) :
    IntegrableOn (vacC3 g) (Ioi 0) ∧
      2 * ∫ ξ in Ioi 0, vacC3 g ξ
        = (1 / (16 * π ^ 2)) * ∫ t, ‖deriv (deriv (g : ℝ → ℂ)) t‖ ^ 2 := by
  have hT := integral_Ioi_Ioi_pow (continuous_norm_sq_fourier g)
    (fun u => sq_nonneg _) 3 (integrable_pow_mul_norm_sq_fourier g 4).integrableOn
  refine ⟨hT.1.const_mul (4 * π ^ 2), ?_⟩
  unfold vacC3
  rw [integral_const_mul, hT.2, ← two_pi_sq_integral_Ioi_pow4 g hg]
  norm_num
  ring

/-! ## 6. The box c-number and its explicit bound -/

theorem sum_range_add_one (K : ℕ) : ∑ m ∈ Finset.range K, ((m : ℝ) + 1) = K * (K + 1) / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Counting modes below a frequency: `Σ_{m<N, m+1<x} (m+1) ≤ x(x+1)/2` for `x ≥ 0`. -/
theorem sum_range_ite_le (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ m ∈ Finset.range N, (if (m : ℝ) + 1 < x then (m : ℝ) + 1 else 0) ≤ x * (x + 1) / 2 := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ N ih =>
    by_cases h : (N : ℝ) + 1 < x
    · have e : ∑ m ∈ Finset.range (N + 1), (if (m : ℝ) + 1 < x then (m : ℝ) + 1 else 0)
          = ∑ m ∈ Finset.range (N + 1), ((m : ℝ) + 1) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : (m : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hmx : (m : ℝ) + 1 < x := by linarith
        simp only [hmx, ↓reduceIte]
      rw [e, sum_range_add_one]
      push_cast
      have h0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
      nlinarith
    · rw [Finset.sum_range_succ]
      simp only [h, ↓reduceIte, add_zero]
      exact ih

/-- **Box c-number** (DISENO.md, E6): periodic box of length `L`, modes `n = ±(m+1)`,
`m < N`, frequency `ν = (m+1)/L` (cycles), weight `Σ_Q |p_Q|² = π(m+1)/L²` for each sign:
`boxC g L N ξ = Σ_{m<N} 2π(m+1)/L² · |𝓕g((m+1)/L + ξ)|²`. -/
def boxC (g : 𝓢(ℝ, ℂ)) (L : ℝ) (N : ℕ) (ξ : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, 2 * π * ((m : ℝ) + 1) / L ^ 2 * ‖𝓕 (g : ℝ → ℂ) (((m : ℝ) + 1) / L + ξ)‖ ^ 2

/-- **Explicit bound for the box c-number**, uniform in the number of modes `N`
(DISENO.md, E6):  `2∫₀^∞ c_box ≤ (1/4π)∫|g′|² + (2π/L)∫₀^∞ u|𝓕g(u)|² du`. -/
theorem box_cnumber_le (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L)
    (N : ℕ) :
    IntegrableOn (boxC g L N) (Ioi 0) ∧
      2 * ∫ ξ in Ioi 0, boxC g L N ξ
        ≤ (1 / (4 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
          + (2 * π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2 := by
  set φ : ℝ → ℝ := fun u => ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2 with hφdef
  have hφi : Integrable φ := integrable_norm_sq_fourier g
  set a : ℕ → ℝ := fun m => ((m : ℝ) + 1) / L with hadef
  set c : ℕ → ℝ := fun m => 2 * π * ((m : ℝ) + 1) / L ^ 2 with hcdef
  have ha : ∀ m, 0 < a m := fun m => div_pos (by positivity) hL
  have hterm : ∀ m ∈ Finset.range N, Integrable (fun ξ => c m * φ (a m + ξ)) :=
    fun m _ => (hφi.comp_add_left (a m)).const_mul (c m)
  have hboxC : boxC g L N = fun ξ => ∑ m ∈ Finset.range N, c m * φ (a m + ξ) := rfl
  have hint : IntegrableOn (boxC g L N) (Ioi 0) := by
    rw [hboxC]
    exact (integrable_finsetSum _ hterm).integrableOn
  refine ⟨hint, ?_⟩
  -- the integral as a single integral over u > 0
  have hind : ∀ m ∈ Finset.range N, IntegrableOn (fun u => c m * (Ioi (a m)).indicator φ u) (Ioi 0) :=
    fun m _ => ((hφi.indicator measurableSet_Ioi).const_mul (c m)).integrableOn
  have hstep : ∫ ξ in Ioi 0, boxC g L N ξ
      = ∫ u in Ioi 0, ∑ m ∈ Finset.range N, c m * (Ioi (a m)).indicator φ u := by
    rw [hboxC, integral_finsetSum _ fun m hm => (hterm m hm).integrableOn,
      integral_finsetSum _ hind]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, integral_const_mul, setIntegral_indicator measurableSet_Ioi,
      Ioi_inter_Ioi, max_eq_right (ha m).le, ← setIntegral_Ioi_comp_add φ (a m)]
    simp only [add_comm (a m)]
  -- pointwise counting bound
  have hpt : ∀ u ∈ Ioi (0 : ℝ), ∑ m ∈ Finset.range N, c m * (Ioi (a m)).indicator φ u
      ≤ (π * u ^ 2 + π / L * u) * φ u := by
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    have e : ∀ m, c m * (Ioi (a m)).indicator φ u
        = (2 * π / L ^ 2 * φ u) * (if (m : ℝ) + 1 < u * L then (m : ℝ) + 1 else 0) := by
      intro m
      simp only [indicator, mem_Ioi, hadef, hcdef]
      by_cases h : ((m : ℝ) + 1) / L < u
      · have h' : (m : ℝ) + 1 < u * L := (div_lt_iff₀ hL).mp h
        simp only [h, h', ↓reduceIte]
        ring
      · have h' : ¬ ((m : ℝ) + 1 < u * L) := fun h' => h ((div_lt_iff₀ hL).mpr h')
        simp only [h, h', ↓reduceIte]
        ring
    simp only [e]
    rw [← Finset.mul_sum]
    have hc : 0 ≤ 2 * π / L ^ 2 * φ u := by positivity
    calc 2 * π / L ^ 2 * φ u * ∑ m ∈ Finset.range N, (if (m : ℝ) + 1 < u * L then (m : ℝ) + 1 else 0)
        ≤ 2 * π / L ^ 2 * φ u * (u * L * (u * L + 1) / 2) :=
          mul_le_mul_of_nonneg_left (sum_range_ite_le N (by positivity)) hc
      _ = (π * u ^ 2 + π / L * u) * φ u := by
          field_simp
  have hrhs : IntegrableOn (fun u => (π * u ^ 2 + π / L * u) * φ u) (Ioi 0) := by
    have h2 := (integrable_pow_mul_norm_sq_fourier g 2).const_mul π
    have h1 := (integrable_pow_mul_norm_sq_fourier g 1).const_mul (π / L)
    refine (h2.add h1).integrableOn.congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, hφdef, pow_one]
    ring
  have hmono := setIntegral_mono_on (integrable_finsetSum _ hind) hrhs measurableSet_Ioi hpt
  have hA : Integrable (fun u => π * (u ^ 2 * φ u)) :=
    (integrable_pow_mul_norm_sq_fourier g 2).const_mul π
  have hB : Integrable (fun u => π / L * (u * φ u)) :=
    ((by simpa using integrable_pow_mul_norm_sq_fourier g 1 :
        Integrable fun u => u * φ u).const_mul (π / L))
  have hsplit : ∫ u in Ioi 0, (π * u ^ 2 + π / L * u) * φ u
      = (π * ∫ u in Ioi 0, u ^ 2 * φ u) + π / L * ∫ u in Ioi 0, u * φ u := by
    calc ∫ u in Ioi 0, (π * u ^ 2 + π / L * u) * φ u
        = ∫ u in Ioi 0, (π * (u ^ 2 * φ u) + π / L * (u * φ u)) := by
          congr 1; ext u; ring
      _ = (∫ u in Ioi 0, π * (u ^ 2 * φ u)) + ∫ u in Ioi 0, π / L * (u * φ u) :=
          integral_add hA.integrableOn hB.integrableOn
      _ = _ := by rw [integral_const_mul, integral_const_mul]
  rw [hstep]
  rw [hsplit] at hmono
  have hFE := two_pi_integral_Ioi_sq g hg
  simp only [hφdef] at hmono ⊢
  have e2 : 2 * π / L * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2
      = 2 * (π / L * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2) := by ring
  rw [← hFE, e2]
  linarith

/-! ## 7. The vacuum c-numbers as d-dimensional integrals, and the Flanagan form -/

/-- 1+1: `vacC g ξ = ∫_ℝ π|κ| |𝓕g(|κ|+ξ)|² dκ` (a rewriting of the definition; its Riemann sums
are the box weights `π|n|/L²`, but no limit is proved here). -/
theorem vacC_eq_integral_R1 (g : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    vacC g ξ = ∫ κ : ℝ, π * |κ| * ‖𝓕 (g : ℝ → ℂ) (|κ| + ξ)‖ ^ 2 := by
  rw [integral_comp_abs (f := fun y => π * y * ‖𝓕 (g : ℝ → ℂ) (y + ξ)‖ ^ 2), vacC,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun κ _ => ?_
  ring

/-- 3+1: `vacC3 g ξ = ∫_{ℝ³} π|κ| |𝓕g(|κ|+ξ)|² d³κ` (a rewriting of the definition; the angular
integral is done by Mathlib's polar coordinates; its Riemann sums are the box weights `π|n|/L⁴`,
checked only numerically, D5). -/
theorem vacC3_eq_integral_R3 (g : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    vacC3 g ξ = ∫ κ : EuclideanSpace ℝ (Fin 3), π * ‖κ‖ * ‖𝓕 (g : ℝ → ℂ) (‖κ‖ + ξ)‖ ^ 2 := by
  rw [integral_fun_norm_addHaar volume (fun y => π * y * ‖𝓕 (g : ℝ → ℂ) (y + ξ)‖ ^ 2),
    finrank_euclideanSpace_fin, Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, smul_eq_mul, Nat.add_one_sub_one]
  rw [ENNReal.toReal_ofReal (by positivity), vacC3, nsmul_eq_mul]
  simp only [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun κ _ => ?_
  push_cast
  ring

/-- Change of variables only (NOT Flanagan's bound): for `f = g²`, `(f′)²/f = 4(g′)²` wherever
`g ≠ 0`; hence FE's `(1/4π)∫(g′)²` reads `(1/16π)∫(f′)²/f` on the support
(Fewster–Eveson bound.tex:454-456).  Flanagan's optimal constant 1/24π is not proved in Lean. -/
theorem flanagan_integrand {g : ℝ → ℝ} {t : ℝ} (hd : DifferentiableAt ℝ g t) (h0 : g t ≠ 0) :
    deriv (fun s => g s ^ 2) t ^ 2 / g t ^ 2 = 4 * deriv g t ^ 2 := by
  have h2 : HasDerivAt (fun s => g s ^ 2) (deriv g t * g t + g t * deriv g t) t := by
    have := hd.hasDerivAt.mul hd.hasDerivAt
    rw [show (fun s => g s ^ 2) = g * g from funext fun s => by rw [Pi.mul_apply, sq]]
    exact this
  rw [h2.deriv]
  field_simp
  ring

end QEI
