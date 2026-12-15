/-
Line 17 — Quantum energy inequalities (QEI), milestone M3 (audit r1: findings 3, 6, 7, 8;
audit r2: R2-3, R2-4).
Design: DISENO.md (§Estado r1).  Builds on QEI_M2.  Compile ALONE:  ./compila.sh QEI_M3.lean

What is PROVED here (no `sorry`, no new `axiom`/`opaque`):
* `box_cnumber_ge` (the missing side of E6, finding 7): for every box length L > 0 and cut-off N,
      2∫₀^∞ c_box ≥ (1/4π)∫|g′|² − (2π/L)∫₀^∞ u|𝓕g|² − 2π∫_{(N+1)/L}^∞ u²|𝓕g|².
  With `box_cnumber_le` (QEI_Fourier) the box c-number is now bounded on BOTH sides in Lean.
* `two_integral_boxC_tendsto` (finding 3a, integrated form): if N(L)/L → ∞ (e.g. N = ⌊L²⌋),
      2∫₀^∞ c_box(L, N(L)) → 2∫₀^∞ vacC = (1/4π)∫|g′|²   as L → ∞.
  So the continuum vacuum constant is the LIMIT of the box c-numbers, proved in Lean (this is the
  integrated statement used by the QEI; the pointwise Riemann-sum limit c_box(ξ) → vacC(ξ) is
  still only numerical, D5).  It is a statement about the c-numbers, NOT about states: the
  limit L → ∞ of the energy of a state is still not in Lean.
* A state with NEGATIVE energy (finding 6): `State.conjBy` (ω_B(x) = ω(B*xB)/ω(B*B), a state for
  every state ω and every B with ω(B*B) > 0), the squeezed Fock state B|0⟩ with
  B = 1 + c (a_{k₀}†)², and
  **`box_energy_neg`**: for every real Schwartz window g, box length L > 0 and N ≥ 1 with
  𝓕(g²)(2/L) ≠ 0, there is a state of the Fock model whose `boxEnergy` has real part < 0.
  **`box_energy_neg_eventually`**: for every real Schwartz g ≢ 0 that holds for all large L
  (so the hypothesis 𝓕(g²)(2/L) ≠ 0 is not vacuous), and together with `qei_box_1p1`,
      −(1/4π)∫|g′|² − (2π/L)∫₀^∞ u|𝓕g|² ≤ Re E < 0:
  the box QEI is about states that really have negative smeared energy.
  **`exists_box_state_neg`**: a fully instantiated case — for every N ≥ 1 there are a real
  Schwartz window (a smooth bump, `exists_real_window`), a box length L > 0 and a Fock state with
  −(FE + box correction) ≤ Re E < 0.
  Size (audit r2, R2-4): |E| = O(1/L²) while the bound is O(1); for gA, L = 10 (D17) E is 10 % of
  the Lean bound.  This shows that the bound has CONTENT, not that it is nearly attained (the
  exact infimum over all states, 34 % of the Lean bound, is only numerical: D14 / diseno_m1m2).
* §3, N → ∞ for STATES (audit r2, R2-3): the box field with ALL modes is a `CCRModes (ℕ × Bool)`;
  cutting it at |n| ≤ N is restriction along an injective map (`CCRModes.restrict`,
  `boxTrunc`), so `qei_box_1p1_all_modes` gives the SAME bound for every cut-off N,
  `qei_box_1p1_liminf` gives it for liminf_N Re E_N (in EReal) and `qei_box_1p1_of_tendsto` for
  lim_N E_N whenever it exists.  `box_all_modes_sqz` / `exists_all_modes_state_neg`: the squeezed
  state of the all-modes Fock model has E_N constant for N ≥ 1, so the limit exists, satisfies the
  QEI and is < 0 (the convergence hypothesis is not vacuous).
What this file does NOT do: it does not take L → ∞ for STATES, it does not prove that E_N
converges for every state (e.g. Hadamard states of the box), and it does not construct the
continuum field; `qei_flat_*_of_interface` (QEI_M2) remain conditional.
-/
import QEI_M2

open MeasureTheory Set ComplexConjugate FourierTransform SchwartzMap Filter Topology
open scoped Real ComplexOrder

noncomputable section

namespace QEI

/-! ## 1. The box c-number from below, and its limit -/

/-- Counting modes below a frequency, lower bound: if `0 ≤ x ≤ N + 1` then
`Σ_{m<N, m+1<x} (m+1) ≥ x(x−1)/2`. -/
theorem sum_range_ite_ge_aux (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (hxN : x ≤ (N : ℝ) + 1) :
    x * (x - 1) / 2
      ≤ ∑ m ∈ Finset.range N, (if (m : ℝ) + 1 < x then (m : ℝ) + 1 else 0) := by
  induction N generalizing x with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    push_cast at hxN
    nlinarith
  | succ N ih =>
    by_cases h : (N : ℝ) + 1 < x
    · have e : ∑ m ∈ Finset.range (N + 1), (if (m : ℝ) + 1 < x then (m : ℝ) + 1 else 0)
          = ∑ m ∈ Finset.range (N + 1), ((m : ℝ) + 1) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : (m : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hmx : (m : ℝ) + 1 < x := by linarith
        simp only [hmx, ↓reduceIte]
      rw [e, sum_range_add_one]
      push_cast at hxN ⊢
      nlinarith
    · rw [Finset.sum_range_succ]
      simp only [h, ↓reduceIte, add_zero]
      exact ih hx (by linarith)

/-- Lower counting bound for all `x ≥ 0`, with the cut-off correction:
`Σ_{m<N, m+1<x} (m+1) ≥ x(x−1)/2 − [N+1 < x]·x²/2`. -/
theorem sum_range_ite_ge (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x * (x - 1) / 2 - (if (N : ℝ) + 1 < x then x ^ 2 / 2 else 0)
      ≤ ∑ m ∈ Finset.range N, (if (m : ℝ) + 1 < x then (m : ℝ) + 1 else 0) := by
  split_ifs with h
  · have h0 : 0 ≤ ∑ m ∈ Finset.range N, (if (m : ℝ) + 1 < x then (m : ℝ) + 1 else 0) :=
      Finset.sum_nonneg fun m _ => by split_ifs <;> positivity
    nlinarith
  · simpa using sum_range_ite_ge_aux N hx (not_lt.mp h)

/-- **Box c-number from below** (finding 7; DISENO.md E6): for `L > 0` and every cut-off `N`,
`2∫₀^∞ c_box ≥ (1/4π)∫|g′|² − (2π/L)∫₀^∞ u|𝓕g|² − 2π∫_{(N+1)/L}^∞ u²|𝓕g|²`. -/
theorem box_cnumber_ge (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L)
    (N : ℕ) :
    (1 / (4 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        - (2 * π / L) * (∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
        - 2 * π * ∫ u in Ioi (((N : ℝ) + 1) / L), u ^ 2 * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2
      ≤ 2 * ∫ ξ in Ioi 0, boxC g L N ξ := by
  set φ : ℝ → ℝ := fun u => ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2 with hφdef
  have hφi : Integrable φ := integrable_norm_sq_fourier g
  set R : ℝ := ((N : ℝ) + 1) / L with hRdef
  have hR : 0 < R := div_pos (by positivity) hL
  set a : ℕ → ℝ := fun m => ((m : ℝ) + 1) / L with hadef
  set c : ℕ → ℝ := fun m => 2 * π * ((m : ℝ) + 1) / L ^ 2 with hcdef
  have ha : ∀ m, 0 < a m := fun m => div_pos (by positivity) hL
  have hterm : ∀ m ∈ Finset.range N, Integrable (fun ξ => c m * φ (a m + ξ)) :=
    fun m _ => (hφi.comp_add_left (a m)).const_mul (c m)
  have hboxC : boxC g L N = fun ξ => ∑ m ∈ Finset.range N, c m * φ (a m + ξ) := rfl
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
  -- pointwise counting bound from below
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      π * (u ^ 2 * φ u) - π / L * (u * φ u) - (Ioi R).indicator (fun u => π * (u ^ 2 * φ u)) u
        ≤ ∑ m ∈ Finset.range N, c m * (Ioi (a m)).indicator φ u := by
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
    have hcount := mul_le_mul_of_nonneg_left (sum_range_ite_ge N (x := u * L) (by positivity)) hc
    refine le_trans (le_of_eq ?_) hcount
    have hiff : ((N : ℝ) + 1 < u * L) ↔ u ∈ Ioi R := by
      rw [mem_Ioi, hRdef, div_lt_iff₀ hL]
    by_cases hin : u ∈ Ioi R
    · have hc' : (N : ℝ) + 1 < u * L := hiff.mpr hin
      rw [indicator_of_mem hin]
      simp only [hc', ↓reduceIte]
      field_simp
    · have hc' : ¬ ((N : ℝ) + 1 < u * L) := fun h => hin (hiff.mp h)
      rw [indicator_of_notMem hin]
      simp only [hc', ↓reduceIte]
      field_simp
      ring
  have hA : Integrable (fun u => π * (u ^ 2 * φ u)) :=
    (integrable_pow_mul_norm_sq_fourier g 2).const_mul π
  have hB : Integrable (fun u => π / L * (u * φ u)) :=
    ((by simpa using integrable_pow_mul_norm_sq_fourier g 1 :
        Integrable fun u => u * φ u).const_mul (π / L))
  have hC : Integrable ((Ioi R).indicator (fun u => π * (u ^ 2 * φ u))) :=
    hA.indicator measurableSet_Ioi
  have hlhs : IntegrableOn (fun u => π * (u ^ 2 * φ u) - π / L * (u * φ u)
      - (Ioi R).indicator (fun u => π * (u ^ 2 * φ u)) u) (Ioi 0) :=
    ((hA.sub hB).sub hC).integrableOn
  have hmono := setIntegral_mono_on hlhs (integrable_finsetSum _ hind) measurableSet_Ioi hpt
  have hsplit : ∫ u in Ioi 0, (π * (u ^ 2 * φ u) - π / L * (u * φ u)
        - (Ioi R).indicator (fun u => π * (u ^ 2 * φ u)) u)
      = π * (∫ u in Ioi 0, u ^ 2 * φ u) - π / L * (∫ u in Ioi 0, u * φ u)
          - π * ∫ u in Ioi R, u ^ 2 * φ u := by
    rw [integral_sub (f := fun u => π * (u ^ 2 * φ u) - π / L * (u * φ u))
        (g := (Ioi R).indicator (fun u => π * (u ^ 2 * φ u)))
        (show IntegrableOn (fun u => π * (u ^ 2 * φ u) - π / L * (u * φ u)) (Ioi 0) volume from
          (hA.sub hB).integrableOn)
        (hC.integrableOn : IntegrableOn ((Ioi R).indicator (fun u => π * (u ^ 2 * φ u))) (Ioi 0) volume),
      integral_sub (f := fun u => π * (u ^ 2 * φ u)) (g := fun u => π / L * (u * φ u))
        hA.integrableOn hB.integrableOn, integral_const_mul, integral_const_mul,
      setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hR.le,
      integral_const_mul]
  rw [hstep]
  rw [hsplit] at hmono
  have hFE := two_pi_integral_Ioi_sq g hg
  simp only [hφdef] at hmono ⊢
  rw [← hFE]
  linear_combination 2 * hmono

/-- **The box c-numbers converge to the continuum vacuum c-number, integrated** (finding 3a):
if the cut-off grows faster than the box, `(N(L)+1)/L → ∞`, then
`2∫₀^∞ c_box(L, N(L)) → 2∫₀^∞ vacC = (1/4π)∫|g′|²` as `L → ∞`.  Both sides proved:
`box_cnumber_le` (QEI_Fourier) and `box_cnumber_ge`. -/
theorem two_integral_boxC_tendsto (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) (Nf : ℝ → ℕ)
    (hN : Tendsto (fun L => ((Nf L : ℝ) + 1) / L) atTop atTop) :
    Tendsto (fun L => 2 * ∫ ξ in Ioi 0, boxC g L (Nf L) ξ) atTop
      (𝓝 (2 * ∫ ξ in Ioi 0, vacC g ξ)) := by
  rw [(two_integral_vacC g hg).2]
  set FE := (1 / (4 * π)) * ∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2
  set I1 := ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2
  have hinv : Tendsto (fun L : ℝ => (2 * π / L) * I1) atTop (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2 * π * I1)
    rw [mul_zero] at h0
    refine h0.congr fun L => ?_
    ring
  have htail : Tendsto (fun L => 2 * π * ∫ u in Ioi (((Nf L : ℝ) + 1) / L),
      u ^ 2 * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_integral_Ioi_zero (μ := volume)
      (f := fun u => u ^ 2 * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2) hN).const_mul (2 * π)
    rwa [mul_zero] at h
  have hup : Tendsto (fun L : ℝ => FE + (2 * π / L) * I1) atTop (𝓝 FE) := by
    simpa using (tendsto_const_nhds (x := FE)).add hinv
  have hlow : Tendsto (fun L : ℝ => FE - (2 * π / L) * I1 - 2 * π * ∫ u in Ioi (((Nf L : ℝ) + 1) / L),
      u ^ 2 * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2) atTop (𝓝 FE) := by
    simpa using ((tendsto_const_nhds (x := FE)).sub hinv).sub htail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    exact box_cnumber_ge g hg hL (Nf L)
  · filter_upwards [eventually_gt_atTop 0] with L hL
    exact (box_cnumber_le g hg hL (Nf L)).2

/-- The growth hypothesis of `two_integral_boxC_tendsto` is satisfiable: `N(L) = ⌊L²⌋`. -/
theorem cutoff_sq_tendsto :
    Tendsto (fun L : ℝ => ((⌊L ^ 2⌋₊ : ℕ) + 1 : ℝ) / L) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [id, le_div_iff₀ hL]
  have := Nat.lt_floor_add_one (L ^ 2)
  nlinarith

/-! ## 2. A state with negative smeared energy -/

section ConjState

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- **Conjugated state** `ω_B(x) = ω(B* x B)/r` with `r = ω(B*B) > 0`: a state for every state
`ω` and every `B` (the normalised vector `B|Ω⟩` in the GNS picture).  Uses only `State`. -/
def State.conjBy (S : State A) (B : A) (r : ℝ) (hr : 0 < r) (hB : S.ω (star B * B) = r) :
    State A where
  ω :=
    { toFun := fun x => ((r⁻¹ : ℝ) : ℂ) * S.ω (star B * x * B)
      map_add' := fun x y => by simp only [mul_add, add_mul, map_add]
      map_smul' := fun c x => by
        simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  pos x := by
    have e : star B * (star x * x) * B = star (x * B) * (x * B) := by
      rw [star_mul]; simp only [mul_assoc]
    show 0 ≤ ((r⁻¹ : ℝ) : ℂ) * S.ω (star B * (star x * x) * B)
    rw [e]
    exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hr.le)) (S.pos _)
  norm := by
    show ((r⁻¹ : ℝ) : ℂ) * S.ω (star B * 1 * B) = 1
    rw [mul_one, hB, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one]

theorem State.conjBy_apply (S : State A) (B : A) (r : ℝ) (hr : 0 < r)
    (hB : S.ω (star B * B) = r) (x : A) :
    (S.conjBy B r hr hB).ω x = ((r⁻¹ : ℝ) : ℂ) * S.ω (star B * x * B) := rfl

end ConjState

namespace Fock

open FockAlg

variable {κ : Type*} [DecidableEq κ]

theorem creat_apply_zero (j : κ) (w : V κ) : creat j w 0 = 0 := by
  rw [apply_eq_sum, Finsupp.sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  have hne : Function.update n j (n j + 1) ≠ 0 := fun h => by
    have := congrFun h j
    simp at this
  rw [creat_single, Finsupp.single_eq_of_ne' hne, mul_zero]

/-- `a_j|0⟩ = 0`: `⟨0| z a_j |0⟩ = 0`. -/
theorem vacuum_mul_fockA (z : FockAlg κ) (j : κ) : (vacuum κ).ω (z * fockA j) = 0 := by
  show (z * fockA j).val (Finsupp.single 0 1) 0 = 0
  rw [val_mul, mul_apply_eq_comp, val_fockA, annih_single]
  simp

/-- `⟨0|a_j† = 0`: `⟨0| a_j† z |0⟩ = 0`. -/
theorem vacuum_star_fockA_mul (z : FockAlg κ) (j : κ) :
    (vacuum κ).ω (star (fockA j) * z) = 0 := by
  show (star (fockA j) * z).val (Finsupp.single 0 1) 0 = 0
  rw [val_mul, mul_apply_eq_comp, val_star_fockA]
  exact creat_apply_zero j _

theorem fockA_comm (j l : κ) : fockA j * fockA l = fockA l * fockA j := (fockModes κ).comm j l

theorem star_fockA_comm (j l : κ) :
    star (fockA j) * star (fockA l) = star (fockA l) * star (fockA j) :=
  (fockModes κ).star_comm j l

theorem fockA_comm_star {j k : κ} (h : j ≠ k) :
    fockA j * star (fockA k) = star (fockA k) * fockA j := by
  have := (fockModes κ).ccr j k
  simp only [h, ↓reduceIte, sub_eq_zero] at this
  exact this

/-- The squeezing element `B = 1 + c (a_k†)²`, so that `B|0⟩ = |0⟩ + c√2 |2_k⟩`. -/
def sqz (k : κ) (c : ℂ) : FockAlg κ := 1 + c • (star (fockA k) * star (fockA k))

theorem fockA_mul_sqz {j k : κ} (h : j ≠ k) (c : ℂ) :
    fockA j * sqz k c = sqz k c * fockA j := by
  have hc := fockA_comm_star h
  unfold sqz
  rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
  congr 2
  rw [← mul_assoc, hc, mul_assoc, hc, mul_assoc]

theorem star_sqz_mul_star_fockA {j k : κ} (h : j ≠ k) (c : ℂ) :
    star (sqz k c) * star (fockA j) = star (fockA j) * star (sqz k c) := by
  rw [← star_mul, ← star_mul, fockA_mul_sqz h]

theorem kill_right {j k : κ} (h : j ≠ k) (c : ℂ) (y : FockAlg κ) :
    (vacuum κ).ω (star (sqz k c) * (y * fockA j) * sqz k c) = 0 := by
  rw [show star (sqz k c) * (y * fockA j) * sqz k c
      = star (sqz k c) * y * (fockA j * sqz k c) by simp only [mul_assoc],
    fockA_mul_sqz h c, ← mul_assoc]
  exact vacuum_mul_fockA _ j

theorem kill_left {j k : κ} (h : j ≠ k) (c : ℂ) (y : FockAlg κ) :
    (vacuum κ).ω (star (sqz k c) * (star (fockA j) * y) * sqz k c) = 0 := by
  rw [show star (sqz k c) * (star (fockA j) * y) * sqz k c
      = (star (sqz k c) * star (fockA j)) * (y * sqz k c) by simp only [mul_assoc],
    star_sqz_mul_star_fockA h c,
    show star (fockA j) * star (sqz k c) * (y * sqz k c)
      = star (fockA j) * (star (sqz k c) * y * sqz k c) by simp only [mul_assoc]]
  exact vacuum_star_fockA_mul _ j

/-- The four two-point operators, as in `twoPt` (with the Fock modes). -/
def pairOp (j l : κ) : Bool → Bool → FockAlg κ
  | false, false => fockA j * fockA l
  | false, true => star (fockA l) * fockA j
  | true, false => star (fockA j) * fockA l
  | true, true => star (fockA j) * star (fockA l)

/-- Off the squeezed mode, all two-point numbers of `B|0⟩` vanish. -/
theorem sqz_pair_offdiag (k : κ) (c : ℂ) {j l : κ} (hjl : ¬ (j = k ∧ l = k)) (s₁ s₂ : Bool) :
    (vacuum κ).ω (star (sqz k c) * pairOp j l s₁ s₂ * sqz k c) = 0 := by
  by_cases hj : j = k
  · have hl : l ≠ k := fun hl => hjl ⟨hj, hl⟩
    cases s₁ <;> cases s₂
    · exact kill_right hl c _
    · exact kill_left hl c _
    · exact kill_right hl c _
    · rw [pairOp, star_fockA_comm]; exact kill_left hl c _
  · cases s₁ <;> cases s₂
    · rw [pairOp, fockA_comm]; exact kill_right hj c _
    · exact kill_right hj c _
    · exact kill_left hj c _
    · exact kill_left hj c _

@[simp] theorem update_zero_eq_zero_iff (k : κ) (n : ℕ) :
    Function.update (0 : κ → ℕ) k n = 0 ↔ n = 0 := by
  constructor
  · intro h; simpa using congrFun h k
  · rintro rfl; simp

theorem val_sqz_vac (k : κ) (c : ℂ) :
    (sqz k c).val (Finsupp.single 0 1)
      = Finsupp.single 0 1 + Finsupp.single (Function.update (0 : κ → ℕ) k 2) (c * rt 2) := by
  unfold sqz
  rw [val_add, val_one, val_smul, val_mul, val_star_fockA]
  simp [mul_apply_eq_comp, creat_single, Finsupp.smul_single]

theorem star_sqz (k : κ) (c : ℂ) : star (sqz k c) = 1 + conj c • (fockA k * fockA k) := by
  unfold sqz
  rw [star_add, star_one, star_smul, star_mul, star_star, Complex.star_def]

theorem sqz_norm (k : κ) (c : ℂ) :
    (vacuum κ).ω (star (sqz k c) * sqz k c) = 1 + 2 * (conj c * c) := by
  show (star (sqz k c) * sqz k c).val (Finsupp.single 0 1) 0 = _
  rw [val_mul, mul_apply_eq_comp, val_sqz_vac, star_sqz, val_add, val_one, val_smul, val_mul,
    val_fockA]
  simp [mul_apply_eq_comp, annih_single, Finsupp.smul_single]
  rw [mul_assoc c, rt_mul_rt]
  push_cast
  ring

/-- The two-point numbers of `B|0⟩` on the squeezed mode (unnormalised). -/
def sqzDiag (c : ℂ) : Bool → Bool → ℂ
  | false, false => 2 * c
  | false, true => 4 * (conj c * c)
  | true, false => 4 * (conj c * c)
  | true, true => 2 * conj c

theorem sqz_pair_diag (k : κ) (c : ℂ) (s₁ s₂ : Bool) :
    (vacuum κ).ω (star (sqz k c) * pairOp k k s₁ s₂ * sqz k c) = sqzDiag c s₁ s₂ := by
  show (star (sqz k c) * pairOp k k s₁ s₂ * sqz k c).val (Finsupp.single 0 1) 0 = _
  rw [val_mul, val_mul, mul_apply_eq_comp, mul_apply_eq_comp, val_sqz_vac, star_sqz, val_add,
    val_one, val_smul, val_mul, val_fockA]
  cases s₁ <;> cases s₂ <;>
    simp [pairOp, sqzDiag, val_mul, val_fockA, val_star_fockA, mul_apply_eq_comp, annih_single,
      creat_single, Finsupp.smul_single] <;>
    · have h2 : rt 2 * rt 2 = 2 := by rw [rt_mul_rt]; norm_num
      first
        | linear_combination c * h2
        | linear_combination (starRingEnd ℂ c * c * (rt 2 * rt 2 + 2)) * h2
        | linear_combination (starRingEnd ℂ c) * h2

theorem twoPt_conjBy_sqz (k : κ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hB : (vacuum κ).ω (star (sqz k c) * sqz k c) = r) (j l : κ) (s₁ s₂ : Bool) :
    twoPt (fockModes κ) ((vacuum κ).conjBy (sqz k c) r hr hB) j l s₁ s₂
      = ((r⁻¹ : ℝ) : ℂ) * (vacuum κ).ω (star (sqz k c) * pairOp j l s₁ s₂ * sqz k c) := by
  cases s₁ <;> cases s₂ <;> rfl

end Fock

/-! ### The smeared energy as a finite sum of two-point numbers (time side) -/

section Expand

variable {ι A Q : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [StarRing A] [Algebra ℂ A]
  [Fintype Q]

/-- `E = Σ_{q,j,k,s₁,s₂} amp·amp·𝓕(g²)(−(f₁+f₂))·ω(two-point)`: the time-side half of `unsplit`,
for any linear state. -/
theorem energy_eq_sum (M : CCRModes ι A) (S : State A) (g : 𝓢(ℝ, ℂ)) (p : Q → ι → ℂ)
    (ν : ι → ℝ) :
    energy M S g p ν = ∑ q, ∑ j, ∑ k, ∑ s₁ : Bool, ∑ s₂ : Bool,
      amp (p q) s₁ j * amp (p q) s₂ k * 𝓕 (fun t => g t ^ 2) (-(frq ν s₁ j + frq ν s₂ k))
        * twoPt M S j k s₁ s₂ := by
  set T : Q → ι → ι → Bool → Bool → ℝ → ℂ := fun q j k s₁ s₂ t =>
    g t ^ 2 * ((amp (p q) s₁ j * cexpI (frq ν s₁ j * t)) * (amp (p q) s₂ k * cexpI (frq ν s₂ k * t)))
      * twoPt M S j k s₁ s₂ with hT
  have hTi : ∀ q j k s₁ s₂, Integrable (T q j k s₁ s₂) := fun q j k s₁ s₂ =>
    (integrable_pair_time g _ _ _ _).mul_const _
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
  unfold energy
  rw [hlhs, integral_finsetSum _ fun q _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun s₁ _ =>
        integrable_finsetSum _ fun s₂ _ => hTi q j k s₁ s₂]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun s₁ _ => integrable_finsetSum _ fun s₂ _ => hTi q j k s₁ s₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun s₁ _ =>
    integrable_finsetSum _ fun s₂ _ => hTi q j k s₁ s₂]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun s₁ _ => integrable_finsetSum _ fun s₂ _ => hTi q j k s₁ s₂]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [integral_finsetSum _ fun s₂ _ => hTi q j k s₁ s₂]
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  simp only [hT]
  rw [integral_mul_const, pair_time]

end Expand

/-! ### The window `g²` and its Fourier transform at small frequencies -/

/-- `g²` as a Schwartz function. -/
def sqWin (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := smulLeftCLM ℂ (g : ℝ → ℂ) g

theorem sqWin_apply (g : 𝓢(ℝ, ℂ)) (t : ℝ) : sqWin g t = g t ^ 2 := by
  rw [sqWin, smulLeftCLM_apply_apply g.hasTemperateGrowth, smul_eq_mul, sq]

theorem continuous_fourier_sq (g : 𝓢(ℝ, ℂ)) : Continuous (𝓕 (fun t => g t ^ 2)) := by
  have h : Continuous ((𝓕 (sqWin g) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := (𝓕 (sqWin g)).continuous
  rw [SchwartzMap.fourier_coe] at h
  have e : (sqWin g : ℝ → ℂ) = fun t => g t ^ 2 := funext (sqWin_apply g)
  rwa [e] at h

/-- For a real window that is not identically zero, `𝓕(g²)(0) = ∫ g² ≠ 0`. -/
theorem fourier_sq_zero_ne (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) (hne : ∃ t, g t ≠ 0) :
    𝓕 (fun t => g t ^ 2) 0 ≠ 0 := by
  obtain ⟨t₀, ht₀⟩ := hne
  have hint : Integrable (fun t => g t ^ 2) := by
    rw [← funext (sqWin_apply g)]; exact (sqWin g).integrable
  have e0 : 𝓕 (fun t => g t ^ 2) 0 = ∫ t, g t ^ 2 := by
    rw [Real.fourier_real_eq_integral_exp_smul]; simp
  have hre : ∀ t, g t = ((g t).re : ℂ) := fun t => (Complex.conj_eq_iff_re.mp (hg t)).symm
  have hpos : 0 < ∫ t, (g t).re ^ 2 := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := t₀) (by fun_prop) ?_
      (fun t => sq_nonneg _) ?_
    · have := hint.re
      refine this.congr (Eventually.of_forall fun t => ?_)
      simp only
      rw [hre t]
      norm_cast
    · intro h
      apply ht₀
      rw [hre t₀, pow_eq_zero_iff two_ne_zero |>.mp h, Complex.ofReal_zero]
  intro h
  rw [e0] at h
  have h2 := congrArg Complex.re h
  have h3 : ∫ t, (g t ^ 2).re = (∫ t, g t ^ 2).re := by
    have := integral_re hint
    simpa using this
  have e2 : (fun t => (g t ^ 2).re) = fun t => (g t).re ^ 2 := funext fun t => by
    rw [hre t]; norm_cast
  rw [e2] at h3
  rw [← h3, Complex.zero_re] at h2
  linarith

/-- For every real window `g ≢ 0`, `𝓕(g²)(2/L) ≠ 0` for all large `L`. -/
theorem eventually_fourier_sq_ne (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t)
    (hne : ∃ t, g t ≠ 0) : ∀ᶠ L in atTop, 𝓕 (fun t => g t ^ 2) (2 / L) ≠ 0 := by
  have hc := ((continuous_fourier_sq g).continuousAt (x := 0)).eventually_ne
    (fourier_sq_zero_ne g hg hne)
  have ht : Tendsto (fun L : ℝ => 2 / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact ht.eventually hc

/-! ### Restricting a CCR family to some of its modes (audit r2, R2-3) -/

/-- Restriction of a CCR family along an INJECTIVE relabelling `f` of the modes is again a CCR
family (`δ_{f j, f k} = δ_{j k}`).  Used to cut the box field with ALL modes (`ℕ × Bool`) down to
its first `N` modes per sign (`boxTrunc`, §3). -/
def CCRModes.restrict {A : Type*} [Ring A] [StarRing A] {ι κ : Type*} [DecidableEq ι]
    [DecidableEq κ] (M : CCRModes κ A) (f : ι → κ) (hf : Function.Injective f) :
    CCRModes ι A where
  a i := M.a (f i)
  ccr j k := by
    have h := M.ccr (f j) (f k)
    by_cases hjk : j = k
    · subst hjk; simpa using h
    · simpa [hjk, hf.ne hjk] using h
  comm j k := M.comm (f j) (f k)

theorem CCRModes.restrict_id {A : Type*} [Ring A] [StarRing A] {ι : Type*} [DecidableEq ι]
    (M : CCRModes ι A) : M.restrict id Function.injective_id = M := rfl

theorem twoPt_restrict {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {ι κ : Type*}
    [DecidableEq ι] [DecidableEq κ] (M : CCRModes κ A) (f : ι → κ) (hf : Function.Injective f)
    (S : State A) (j k : ι) (s₁ s₂ : Bool) :
    twoPt (M.restrict f hf) S j k s₁ s₂ = twoPt M S (f j) (f k) s₁ s₂ := by
  cases s₁ <;> cases s₂ <;> rfl

/-! ### The squeezed state in the box -/

namespace Fock

variable {κ : Type*} [DecidableEq κ]

/-- The normalised squeezed state `(1 + c (a_k†)²)|0⟩ / √(1 + 2|c|²)` of the Fock model. -/
def sqzState (k : κ) (c : ℂ) : State (FockAlg κ) :=
  (vacuum κ).conjBy (sqz k c) (1 + 2 * ‖c‖ ^ 2) (by positivity)
    (by rw [sqz_norm, Complex.conj_mul']; push_cast; ring)

theorem twoPt_sqzState (k : κ) (c : ℂ) (j l : κ) (s₁ s₂ : Bool) :
    twoPt (fockModes κ) (sqzState k c) j l s₁ s₂
      = (((1 + 2 * ‖c‖ ^ 2)⁻¹ : ℝ) : ℂ) *
          (vacuum κ).ω (star (sqz k c) * pairOp j l s₁ s₂ * sqz k c) :=
  twoPt_conjBy_sqz k c _ _ _ j l s₁ s₂

end Fock

/-- Squeeze parameter used for the window `g` and box length `L`:
`c = s · conj 𝓕(g²)(2/L)` with `s = 1/(4|𝓕(g²)(0)| + 1)`. -/
def sqzCoef (g : 𝓢(ℝ, ℂ)) (L : ℝ) : ℂ :=
  ((1 / (4 * ‖𝓕 (fun t => g t ^ 2) 0‖ + 1) : ℝ) : ℂ) * conj (𝓕 (fun t => g t ^ 2) (2 / L))

/-- Amplitude `P = (√2)⁻¹ ω₁ (2Lω₁)^{-1/2}` of the box mode `n = +1`, `ω₁ = 2π/L`
(so `boxP = ∓iP` on that mode); it does not depend on the cut-off `N`. -/
def sqzAmp (L : ℝ) : ℝ := (Real.sqrt 2)⁻¹ * (2 * π / L) * (Real.sqrt (2 * L * (2 * π / L)))⁻¹

/-- Closed form of the smeared energy of the squeezed state in the mode `n = +1`
(`F = 𝓕(g²)(2/L)`, `F' = 𝓕(g²)(−2/L)`, `G = 𝓕(g²)(0)`):
`E = (1+2|c|²)⁻¹ · 2P² · (−2cF − 2c̄F' + 8|c|²G)`.  Independent of the cut-off `N ≥ 1`. -/
def sqzEnergy (g : 𝓢(ℝ, ℂ)) (L : ℝ) (c : ℂ) : ℂ :=
  (((1 + 2 * ‖c‖ ^ 2)⁻¹ : ℝ) : ℂ) * 2 * (sqzAmp L : ℂ) ^ 2 *
    (-2 * c * 𝓕 (fun t => g t ^ 2) (2 / L) - 2 * conj c * 𝓕 (fun t => g t ^ 2) (-(2 / L))
      + 8 * (conj c * c) * 𝓕 (fun t => g t ^ 2) 0)

/-- **The smeared energy of the squeezed state, in closed form.**  For any embedding `e` of the
`N ≥ 1` box modes into the modes `κ` of a Fock model (`e = id`: the `N`-mode model;
`e = boxTrunc N`: the model with ALL box modes, cut at `N`), the squeezed state of the mode
`e(n = +1)` has `boxEnergy = sqzEnergy g L c`, for every squeeze parameter `c`. -/
theorem box_energy_sqz_eq (g : 𝓢(ℝ, ℂ)) {L : ℝ} {N : ℕ} (hN : 0 < N) {κ : Type*}
    [DecidableEq κ] (e : BoxMode N → κ) (he : Function.Injective e) (c : ℂ) :
    boxEnergy L N ((Fock.fockModes κ).restrict e he) (Fock.sqzState (e (⟨0, hN⟩, false)) c) g
      = sqzEnergy g L c := by
  classical
  set k₀ : BoxMode N := (⟨0, hN⟩, false) with hk₀
  set S := Fock.sqzState (e k₀) c with hSdef
  -- collapse the mode sums onto the squeezed mode k₀
  have hoff : ∀ j l, ¬ (j = k₀ ∧ l = k₀) → ∀ s₁ s₂,
      twoPt ((Fock.fockModes κ).restrict e he) S j l s₁ s₂ = 0 := by
    intro j l hjl s₁ s₂
    have hjl' : ¬ (e j = e k₀ ∧ e l = e k₀) := fun h => hjl ⟨he h.1, he h.2⟩
    rw [twoPt_restrict, hSdef, Fock.twoPt_sqzState, Fock.sqz_pair_offdiag (e k₀) c hjl',
      mul_zero]
  have hE : boxEnergy L N ((Fock.fockModes κ).restrict e he) S g
      = ∑ q : Bool, ∑ s₁ : Bool, ∑ s₂ : Bool, amp (boxP L q) s₁ k₀ * amp (boxP L q) s₂ k₀ *
          𝓕 (fun t => g t ^ 2) (-(frq (boxNu L) s₁ k₀ + frq (boxNu L) s₂ k₀)) *
          ((((1 + 2 * ‖c‖ ^ 2)⁻¹ : ℝ) : ℂ) * Fock.sqzDiag c s₁ s₂) := by
    unfold boxEnergy
    rw [energy_eq_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single k₀ (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)]
    · rw [Finset.sum_eq_single k₀ (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ _) h)]
      · refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
        rw [twoPt_restrict, hSdef, Fock.twoPt_sqzState, Fock.sqz_pair_diag]
      · exact Finset.sum_eq_zero fun s₁ _ => Finset.sum_eq_zero fun s₂ _ => by
          rw [hoff k₀ l (fun h => hl h.2), mul_zero]
    · exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun s₁ _ =>
        Finset.sum_eq_zero fun s₂ _ => by rw [hoff j l (fun h => hj h.1), mul_zero]
  -- the mode: frequency 1/L, amplitudes ∓iP
  have hν : boxNu L k₀ = 1 / L := by simp [hk₀, boxNu]
  set P : ℝ := (Real.sqrt 2)⁻¹ * boxOmega L k₀ * (Real.sqrt (2 * L * boxOmega L k₀))⁻¹
    with hPdef
  have hω : boxOmega L k₀ = 2 * π / L := by simp [hk₀, boxOmega]
  have hPeq : P = sqzAmp L := by rw [hPdef, hω, sqzAmp]
  have hp0 : boxP L false k₀ = -(Complex.I * (P : ℂ)) := by
    simp only [boxP, Bool.false_eq_true, ↓reduceIte, hPdef]
    push_cast
    ring
  have hp1 : boxP L true k₀ = Complex.I * (P : ℂ) := by
    simp only [boxP, ↓reduceIte, hPdef, boxK, hk₀, Bool.false_eq_true]
    push_cast
    ring
  have a1 : -(-(1 / L) + -(1 / L)) = 2 / L := by ring
  have a2 : -(-(1 / L) + 1 / L) = (0 : ℝ) := by ring
  have a3 : -(1 / L + -(1 / L)) = (0 : ℝ) := by ring
  have a4 : -(1 / L + 1 / L) = -(2 / L) := by ring
  rw [hE, sqzEnergy, ← hPeq]
  simp only [Fintype.sum_bool, amp, frq, Fock.sqzDiag, hν, a1, a2, a3, a4, hp0, hp1, map_neg,
    map_mul, Complex.conj_I, Complex.conj_ofReal]
  linear_combination (((((1 + 2 * ‖c‖ ^ 2)⁻¹ : ℝ) : ℂ)) * (P : ℂ) ^ 2 *
    (4 * c * 𝓕 (fun t => g t ^ 2) (2 / L) - 16 * (conj c * c) * 𝓕 (fun t => g t ^ 2) 0
      + 4 * conj c * 𝓕 (fun t => g t ^ 2) (-(2 / L)))) * Complex.I_sq

/-- With the squeeze parameter `sqzCoef g L`, the closed-form energy is NEGATIVE whenever
`𝓕(g²)(2/L) ≠ 0` (real window, `L > 0`). -/
theorem sqzEnergy_re_neg (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L)
    (hF : 𝓕 (fun t => g t ^ 2) (2 / L) ≠ 0) : (sqzEnergy g L (sqzCoef g L)).re < 0 := by
  unfold sqzEnergy sqzCoef
  set F := 𝓕 (fun t => g t ^ 2) (2 / L) with hFdef
  set F' := 𝓕 (fun t => g t ^ 2) (-(2 / L)) with hF'def
  set G := 𝓕 (fun t => g t ^ 2) 0 with hGdef
  set s : ℝ := 1 / (4 * ‖G‖ + 1) with hsdef
  have hs : 0 < s := by positivity
  set c : ℂ := (s : ℂ) * conj F with hcdef
  set r : ℝ := 1 + 2 * ‖c‖ ^ 2 with hrdef
  have hr : 0 < r := by positivity
  set P : ℝ := sqzAmp L with hPdef
  have hP : 0 < P := by
    rw [hPdef, sqzAmp]
    have : 0 < 2 * π / L := by positivity
    positivity
  -- real window: F' = conj F
  have hg2 : ∀ t, conj (g t ^ 2) = g t ^ 2 := fun t => by rw [map_pow, hg]
  have hF' : F' = conj F := fourier_neg_of_real hg2 (2 / L)
  set K : ℝ := r⁻¹ * 2 * P ^ 2 * ‖F‖ ^ 2 * s with hKdef
  have hE3 : ((r⁻¹ : ℝ) : ℂ) * 2 * (P : ℂ) ^ 2 * (-2 * c * F - 2 * conj c * F' + 8 * (conj c * c) * G)
      = (K : ℂ) * (-4 + 8 * (s : ℂ) * G) := by
    rw [hF', hcdef, hKdef]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    push_cast
    linear_combination ((r : ℂ)⁻¹ * 2 * (P : ℂ) ^ 2 * (s : ℂ) * (-4 + 8 * (s : ℂ) * G)) *
      Complex.mul_conj' F
  have hK : 0 < K := by
    have : 0 < ‖F‖ := norm_pos_iff.mpr hF
    positivity
  rw [hE3, Complex.re_ofReal_mul]
  have hGre : G.re ≤ ‖G‖ := Complex.re_le_norm G
  have hsG : s * (4 * ‖G‖ + 1) = 1 := by
    rw [hsdef]; field_simp
  have hre : (-4 + 8 * (s : ℂ) * G).re = -4 + 8 * s * G.re := by
    simp [Complex.mul_re]
  rw [hre]
  have h1 : 8 * s * G.re ≤ 8 * s * ‖G‖ := by nlinarith
  have h2 : 8 * s * ‖G‖ < 4 := by nlinarith [norm_nonneg G]
  exact mul_neg_of_pos_of_neg hK (by linarith)

/-- **A state of the box field with negative smeared energy** (finding 6).  For a real Schwartz
window `g`, a box of length `L > 0` and `N ≥ 1` modes per sign, if `𝓕(g²)(2/L) ≠ 0` there is a
state of the Fock model (the normalised squeezed vector `(1 + c (a_{+1}†)²)|0⟩`) with
`Re ∫ g² ⟨:T₀₀:⟩ dt < 0`.  Size (audit r2, R2-4): `|E| = O(1/L²)` (`P² = 1/(4L²)`), while the bound
is `O(1)`; for gA and L = 10 (D17) E = −0,0153 against the Lean bound −0,1595, i.e. 10 %.  It shows
that the bound has content, NOT that it is nearly attained (the exact infimum is D14, 34 %). -/
theorem box_energy_neg (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L) {N : ℕ}
    (hN : 0 < N) (hF : 𝓕 (fun t => g t ^ 2) (2 / L) ≠ 0) :
    ∃ S : State (Fock.FockAlg (BoxMode N)),
      (boxEnergy L N (Fock.fockModes (BoxMode N)) S g).re < 0 := by
  refine ⟨Fock.sqzState (⟨0, hN⟩, false) (sqzCoef g L), ?_⟩
  have h : boxEnergy L N (Fock.fockModes (BoxMode N))
      (Fock.sqzState (⟨0, hN⟩, false) (sqzCoef g L)) g = sqzEnergy g L (sqzCoef g L) :=
    box_energy_sqz_eq g hN id Function.injective_id (sqzCoef g L)
  rw [h]
  exact sqzEnergy_re_neg g hg hL hF

/-- **The box QEI has content** (finding 6): for every real Schwartz window `g ≢ 0` and `N ≥ 1`,
for all large `L` there is a state of the Fock model with
`−(1/4π)∫|g′|² − (2π/L)∫₀^∞ u|𝓕g|² ≤ Re E < 0`. -/
theorem box_energy_neg_eventually (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t)
    (hne : ∃ t, g t ≠ 0) {N : ℕ} (hN : 0 < N) :
    ∀ᶠ L in atTop, ∃ S : State (Fock.FockAlg (BoxMode N)),
      -((1 / (4 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
          + (2 * π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
        ≤ (boxEnergy L N (Fock.fockModes (BoxMode N)) S g).re ∧
      (boxEnergy L N (Fock.fockModes (BoxMode N)) S g).re < 0 := by
  filter_upwards [eventually_fourier_sq_ne g hg hne, eventually_gt_atTop 0] with L hF hL
  obtain ⟨S, hS⟩ := box_energy_neg g hg hL hN hF
  exact ⟨S, (qei_box_1p1 g hg hL N _ S).1, hS⟩

/-- Real Schwartz windows that are not identically zero exist (a smooth bump, Mathlib's
`exists_contDiff_tsupport_subset`), so `box_energy_neg_eventually` is not vacuous. -/
theorem exists_real_window : ∃ g : 𝓢(ℝ, ℂ), (∀ t, conj (g t) = g t) ∧ ∃ t, g t ≠ 0 := by
  obtain ⟨u, -, h₂, h₃, -, h₄⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (s := univ) (x := (0 : ℝ)) univ_mem
  have h₂' : HasCompactSupport (Complex.ofRealCLM ∘ u) := h₂.comp_left rfl
  refine ⟨h₂'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp h₃), fun t => ?_, ⟨0, ?_⟩⟩
  · show conj (Complex.ofRealCLM (u t)) = Complex.ofRealCLM (u t)
    simp
  · show Complex.ofRealCLM (u 0) ≠ 0
    simp [h₄]

/-- **A concrete instance with E < 0**: for every `N ≥ 1` there are a real window, a box length
and a state of the Fock model with `−(FE + box correction) ≤ Re E < 0`. -/
theorem exists_box_state_neg {N : ℕ} (hN : 0 < N) :
    ∃ (g : 𝓢(ℝ, ℂ)) (L : ℝ) (S : State (Fock.FockAlg (BoxMode N))), (∀ t, conj (g t) = g t) ∧
      0 < L ∧
      -((1 / (4 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
          + (2 * π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
        ≤ (boxEnergy L N (Fock.fockModes (BoxMode N)) S g).re ∧
      (boxEnergy L N (Fock.fockModes (BoxMode N)) S g).re < 0 := by
  obtain ⟨g, hg, hne⟩ := exists_real_window
  obtain ⟨L, hF, hL⟩ := ((box_energy_neg_eventually g hg hne hN).and
    (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨S, h1, h2⟩ := hF
  exact ⟨g, L, S, hg, hL, h1, h2⟩


/-! ## 3. All modes of the box at once: the QEI uniformly in the cut-off (audit r2, R2-3)

The box field with ALL modes is a CCR family indexed by `ℕ × Bool` (`(m, s) ↦ n = ±(m+1)`).
Cutting the mode sum of `:T₀₀:` at `|n| ≤ N` is restriction along the injective `boxTrunc N`, so
`qei_box_1p1` applies to every cut-off with the SAME bound.  Hence the bound holds for
`liminf_N E_N` (in `EReal`, no boundedness assumption) and for `lim_N E_N` whenever it exists.
This is the only sense in which "N → ∞ for states" makes sense without constructing more (the
limit need not exist for an arbitrary algebraic state; for Hadamard states of the box it does —
that is NOT proved here).  `box_all_modes_sqz` shows that the convergence hypothesis is met by a
state with E < 0. -/

/-- The first `N` box modes per sign inside ALL box modes: `(m, s) ↦ (m, s)`, `m < N`. -/
def boxTrunc (N : ℕ) : BoxMode N → ℕ × Bool := fun i => ((i.1 : ℕ), i.2)

theorem boxTrunc_injective (N : ℕ) : Function.Injective (boxTrunc N) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  simp only [boxTrunc, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) h.2

/-- `E_N`: the smeared energy `∫ g² ⟨:T₀₀:⟩ dt` of the box field with ALL modes `M`, mode sum cut
at `|n| ≤ N`. -/
def boxEnergyAll {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (L : ℝ)
    (M : CCRModes (ℕ × Bool) A) (S : State A) (g : 𝓢(ℝ, ℂ)) (N : ℕ) : ℂ :=
  boxEnergy L N (M.restrict (boxTrunc N) (boxTrunc_injective N)) S g

/-- **The box QEI for the field with all modes, uniformly in the cut-off**: for every realisation
of the CCR with infinitely many modes, every state and EVERY cut-off `N`, the same bound. -/
theorem qei_box_1p1_all_modes {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L)
    (M : CCRModes (ℕ × Bool) A) (S : State A) (N : ℕ) :
    -((1 / (4 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (2 * π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
      ≤ (boxEnergyAll L M S g N).re ∧ (boxEnergyAll L M S g N).im = 0 :=
  qei_box_1p1 g hg hL N _ S

/-- **liminf over the cut-off** (in `EReal`, so no boundedness assumption is hidden):
`liminf_{N→∞} Re E_N ≥ −(FE + box correction)`. -/
theorem qei_box_1p1_liminf {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L)
    (M : CCRModes (ℕ × Bool) A) (S : State A) :
    ((-((1 / (4 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (2 * π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2) : ℝ) : EReal)
      ≤ liminf (fun N => ((boxEnergyAll L M S g N).re : EReal)) atTop :=
  le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun N =>
    EReal.coe_le_coe_iff.2 (qei_box_1p1_all_modes g hg hL M S N).1)

/-- **Limit over the cut-off**: if `E_N → E` as `N → ∞`, then `E` is real and satisfies the
same bound. -/
theorem qei_box_1p1_of_tendsto {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L)
    (M : CCRModes (ℕ × Bool) A) (S : State A) {E : ℂ}
    (hE : Tendsto (boxEnergyAll L M S g) atTop (𝓝 E)) :
    -((1 / (4 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (2 * π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
      ≤ E.re ∧ E.im = 0 := by
  have h := qei_box_1p1_all_modes g hg hL M S
  refine ⟨ge_of_tendsto' ((Complex.continuous_re.tendsto E).comp hE) fun N => (h N).1, ?_⟩
  have h0 : (Complex.im ∘ boxEnergyAll L M S g) = fun _ => (0 : ℝ) := funext fun N => (h N).2
  have hlim := (Complex.continuous_im.tendsto E).comp hE
  rw [h0] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **N → ∞ with negative energy, fully in Lean.**  In the Fock model with ALL box modes, the
squeezed state of the mode `n = +1` has `E_N = sqzEnergy` for every cut-off `N ≥ 1` (the other
modes do not contribute), so `E_N` converges; the limit satisfies the QEI and is `< 0`.  So the
hypothesis of `qei_box_1p1_of_tendsto` is met by a state with negative energy. -/
theorem box_all_modes_sqz (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) {L : ℝ} (hL : 0 < L)
    (hF : 𝓕 (fun t => g t ^ 2) (2 / L) ≠ 0) :
    (∀ N, 0 < N → boxEnergyAll L (Fock.fockModes (ℕ × Bool))
        (Fock.sqzState ((0 : ℕ), false) (sqzCoef g L)) g N = sqzEnergy g L (sqzCoef g L)) ∧
    Tendsto (boxEnergyAll L (Fock.fockModes (ℕ × Bool))
        (Fock.sqzState ((0 : ℕ), false) (sqzCoef g L)) g) atTop
        (𝓝 (sqzEnergy g L (sqzCoef g L))) ∧
    -((1 / (4 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
        + (2 * π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2)
      ≤ (sqzEnergy g L (sqzCoef g L)).re ∧
    (sqzEnergy g L (sqzCoef g L)).re < 0 := by
  have h1 : ∀ N, 0 < N → boxEnergyAll L (Fock.fockModes (ℕ × Bool))
      (Fock.sqzState ((0 : ℕ), false) (sqzCoef g L)) g N = sqzEnergy g L (sqzCoef g L) :=
    fun N hN => box_energy_sqz_eq g hN (boxTrunc N) (boxTrunc_injective N) (sqzCoef g L)
  have h2 : Tendsto (boxEnergyAll L (Fock.fockModes (ℕ × Bool))
      (Fock.sqzState ((0 : ℕ), false) (sqzCoef g L)) g) atTop
      (𝓝 (sqzEnergy g L (sqzCoef g L))) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun N hN => (h1 N hN).symm)
  exact ⟨h1, h2, (qei_box_1p1_of_tendsto g hg hL _ _ h2).1, sqzEnergy_re_neg g hg hL hF⟩

/-- **A concrete instance of `N → ∞` with E < 0**: a real window (smooth bump), a box length and
a state of the all-modes Fock model whose `E_N` converges to a real limit `E` with
`−(FE + box correction) ≤ E < 0`. -/
theorem exists_all_modes_state_neg :
    ∃ (g : 𝓢(ℝ, ℂ)) (L : ℝ) (S : State (Fock.FockAlg (ℕ × Bool))) (E : ℂ),
      (∀ t, conj (g t) = g t) ∧ 0 < L ∧
      Tendsto (boxEnergyAll L (Fock.fockModes (ℕ × Bool)) S g) atTop (𝓝 E) ∧
      -((1 / (4 * π)) * (∫ t, ‖deriv (g : ℝ → ℂ) t‖ ^ 2)
          + (2 * π / L) * ∫ u in Ioi 0, u * ‖𝓕 (g : ℝ → ℂ) u‖ ^ 2) ≤ E.re ∧
      E.re < 0 := by
  obtain ⟨g, hg, hne⟩ := exists_real_window
  obtain ⟨L, hF, hL⟩ := ((eventually_fourier_sq_ne g hg hne).and
    (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨-, h2, h3, h4⟩ := box_all_modes_sqz g hg hL hF
  exact ⟨g, L, _, _, hg, hL, h2, h3, h4⟩

end QEI
