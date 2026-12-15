#!/bin/zsh
# Quantum energy inequalities (QEI). Compiles each Lean file ALONE, with nice (the Mac is loaded), appending
# `#check` (signature) and `#print axioms` for every public statement; output in axioms.log.
# QEI_M2 imports QEI_M1 and QEI_Fourier: their .olean files are first written to .olean/ by
# compila.sh (one file at a time), and LEAN_PATH points there.
# Never lake build / update / cache get.
D="$(cd "$(dirname "$0")" && pwd)"
# Lake project that provides Mathlib: $LAKE_DIR if set (relative paths are taken from the caller's directory);
# otherwise ./lean if Mathlib has been fetched there (`cd lean && lake exe cache get`); otherwise a sibling project
# used during development (path below).  Every Lake project used must pin Mathlib fc4f59e5 (v4.36.0).
if [[ -n "$LAKE_DIR" ]]; then LD="${LAKE_DIR:A}"
elif [[ -d "$D/lean/.lake/packages/mathlib" ]]; then LD="$D/lean"
else LD="$D/../../JobchainMath"; fi
[[ -d "$LD" ]] || { echo "no Lake project at $LD (set LAKE_DIR)" >&2; exit 2; }
export LAKE_DIR="$LD"   # compila.sh, called below, uses the same project
LOG="$D/axioms.log"; : > "$LOG"
echo "check_axioms.sh  $(date '+%Y-%m-%d %H:%M:%S %Z')" >> "$LOG"
# Provenance: hashes of the scripts that produced this log, and the Lean and Mathlib
# actually used (the toolchain reported by `lake env lean`, the revision pinned by the Lake project's manifest and
# the revision checked out in its .lake/packages/mathlib).  Only the directory name of the Lake project is logged.
for s in check_axioms.sh compila.sh coverage_decls.pl; do
  echo "SCRIPT_SHA256 $s $(shasum -a 256 "$D/$s" | cut -d' ' -f1)" >> "$LOG"
done
echo "LAKE_PROJECT $(basename "$LD")" >> "$LOG"
echo "LEAN_VERSION $(cd "$LD" && lake env lean --version 2>&1 | head -1)" >> "$LOG"
echo "MATHLIB_MANIFEST_REV $(perl -0ne 'print $1 if /"rev":\s*"([0-9a-f]+)",\s*"name":\s*"mathlib"/' "$LD/lake-manifest.json")" >> "$LOG"
echo "MATHLIB_CHECKOUT_REV $(git -C "$LD/.lake/packages/mathlib" rev-parse HEAD 2>/dev/null || echo unknown)" >> "$LOG"

check_file () {  # $1 = file name, rest = fully-qualified declaration names
  local F="$1"; shift
  local S="$D/.axioms_check_${F%.lean}.lean"
  cp "$D/$F" "$S"
  local H=$(shasum -a 256 "$D/$F" | cut -d" " -f1)
  for th in "$@"; do echo "#check @$th" >> "$S"; echo "#print axioms $th" >> "$S"; done
  echo "===== $F  (${#@} declarations)" >> "$LOG"
  (cd "$LD" && nice -n 10 lake env sh -c 'LEAN_PATH="$LEAN_PATH:$0/.olean" exec lean "$1"' "$D" "$S") >> "$LOG" 2>&1
  echo "EXIT $?" >> "$LOG"
  echo "SHA256 $F $H" >> "$LOG"
  rm -f "$S"
  local OK=$(awk -v f="===== $F " 'index($0,f)==1{p=1;next} /^===== /{p=0} p' "$LOG" | awk '/does not depend on any axioms/{n++} /depends on axioms: \[/{l=$0; sub(/.*\[/,"",l); sub(/\].*/,"",l); k=split(l,a,", "); ok=1; for(i=1;i<=k;i++) if(a[i]!="propext" && a[i]!="Classical.choice" && a[i]!="Quot.sound") ok=0; if(ok) n++} END{print n+0}')
  echo "$F: declarations ${#@}; using only (a subset of) propext/Classical.choice/Quot.sound: $OK"
  echo "STANDARD_ONLY $F $OK/${#@}" >> "$LOG"
}

M1=(
  QEI.CCRModes QEI.State QEI.LinForm QEI.LinForm.star QEI.LinForm.star_x QEI.LinForm.star_y
  QEI.LinForm.star_star QEI.CCRModes.toAlg QEI.CCRModes.nord
  "QEI.CCRModes.ccr'" QEI.CCRModes.star_comm QEI.CCRModes.toAlg_star QEI.CCRModes.mul_eq_nord_add
  QEI.CCRModes.nord_comm QEI.CCRModes.state_nord_ge QEI.CCRModes.nord_even_of_star
  QEI.fold_half_line QEI.QEIHyp
  QEI.qei_of_hyp QEI.qei_of_hyp_real QEI.QEIHyp.trivial QEI.QEIHyp.ofModes
  QEI.qei_finite_modes_of_unsplit
  QEI.comm_pow_of_ccr QEI.no_bounded_ccr QEI.CCRModes.isEmpty_of_normed
  QEI.zeroModes QEI.scalarState
  QEI.Fock.V QEI.Fock.IsAdj QEI.Fock.apply_eq_sum QEI.Fock.IsAdj.symm QEI.Fock.IsAdj.unique
  QEI.Fock.IsAdj.add QEI.Fock.IsAdj.smul
  QEI.Fock.IsAdj.mul QEI.Fock.isAdj_one QEI.Fock.isAdj_algebraMap QEI.Fock.adjSubalg
  QEI.Fock.mem_adjSubalg QEI.Fock.FockAlg QEI.Fock.FockAlg.ringAux QEI.Fock.FockAlg.instRing
  QEI.Fock.FockAlg.val QEI.Fock.FockAlg.mk QEI.Fock.FockAlg.val_mem QEI.Fock.FockAlg.ext
  QEI.Fock.FockAlg.val_mk QEI.Fock.FockAlg.val_mul QEI.Fock.FockAlg.val_add QEI.Fock.FockAlg.val_sub
  QEI.Fock.FockAlg.val_one QEI.Fock.FockAlg.val_zero QEI.Fock.FockAlg.isAdj_val_algebraMap
  QEI.Fock.FockAlg.algMap QEI.Fock.FockAlg.instAlgebra QEI.Fock.FockAlg.val_smul
  QEI.Fock.adj QEI.Fock.isAdj_adj QEI.Fock.adj_eq QEI.Fock.val_star
  QEI.Fock.instStarFockAlg QEI.Fock.instStarRingFockAlg QEI.Fock.instStarModuleComplexFockAlg
  QEI.Fock.rt QEI.Fock.rt_mul_rt QEI.Fock.rt_zero QEI.Fock.rt_one QEI.Fock.conj_rt
  QEI.Fock.annih QEI.Fock.creat QEI.Fock.annih_single QEI.Fock.creat_single
  QEI.Fock.isAdj_annih QEI.Fock.annih_creat_comm QEI.Fock.annih_comm
  QEI.Fock.fockA QEI.Fock.val_fockA QEI.Fock.val_star_fockA
  QEI.Fock.fockModes QEI.Fock.vacuum QEI.Fock.vacuum_a_astar QEI.Fock.state_nord_ge_fock
)
check_file QEI_M1.lean $M1

# Milestones M2/M3: build the oleans the later files import (each file alone, in dependency
# order; compila.sh records the source SHA of each .olean AND the source/.olean SHAs of its imports,
# and refuses stale imports), then check.  QEI_M3 is rebuilt too, so that every
# .olean in .olean/ is consistent with the current sources after each run (later files may import M3).
for F in QEI_M1.lean QEI_Fourier.lean QEI_M2.lean QEI_M3.lean; do
  "$D/compila.sh" "$F" > /dev/null 2>&1 || { echo "olean build FAILED: $F"; echo "OLEAN_FAIL $F" >> "$LOG"; }
done

FOURIER=(
  QEI.fourier_neg_of_real QEI.norm_fourier_neg_of_real QEI.fourier_modulate
  QEI.hasTemperateGrowth_modulation QEI.modulate QEI.modulate_apply QEI.integral_conj_fourier_shift
  QEI.integral_norm_sq_deriv QEI.fourier_deriv_apply QEI.integral_norm_sq_deriv2
  QEI.integrable_pow_mul_norm_sq QEI.integrable_pow_mul_norm_sq_fourier QEI.integrable_norm_sq_fourier
  QEI.continuous_norm_sq_fourier QEI.integral_of_even QEI.setIntegral_Ioi_comp_add
  QEI.integral_Ioi_Ioi_pow QEI.two_pi_integral_Ioi_sq QEI.two_pi_sq_integral_Ioi_pow4
  QEI.vacC QEI.vacC3 QEI.vacC_nonneg QEI.vacC3_nonneg QEI.two_integral_vacC QEI.two_integral_vacC3
  QEI.sum_range_add_one QEI.sum_range_ite_le QEI.boxC QEI.box_cnumber_le
  QEI.vacC_eq_integral_R1 QEI.vacC3_eq_integral_R3 QEI.flanagan_integrand
)
check_file QEI_Fourier.lean $FOURIER

M2=(
  QEI.QEIHyp.ofModesSum QEI.cexpI QEI.norm_cexpI QEI.conj_cexpI QEI.continuous_cexpI_mul
  QEI.LinForm.coef QEI.amp QEI.frq QEI.fieldForm QEI.smearForm QEI.energy
  QEI.fieldForm_star QEI.fieldForm_coef QEI.smearForm_coef QEI.smearForm_star_coef
  QEI.smearForm_x_eq_integral QEI.smearForm_y_eq_integral QEI.smearForm_neg QEI.omega_nord_eq
  QEI.pair_time QEI.integrable_pair_time QEI.pair_freq QEI.integrable_pair_freq QEI.twoPt
  QEI.unsplit QEI.qei_modes QEI.smearForm_cnumber
  QEI.BoxMode QEI.boxOmega QEI.boxK QEI.boxNu QEI.boxMode QEI.boxP QEI.boxOmega_pos QEI.boxNu_eq
  QEI.boxMode_hasDerivAt_t QEI.boxMode_hasDerivAt_x QEI.box_weight QEI.boxEnergy QEI.box_cnumber_eq
  QEI.qei_box_1p1 QEI.qei_box_1p1_fock QEI.qei_box_bound_tendsto
  QEI.qei_flat_1p1_of_interface QEI.qei_flat_3p1_of_interface QEI.QEIHyp.vac1p1 QEI.QEIHyp.vac3p1
)
check_file QEI_M2.lean $M2

M3=(
  QEI.sum_range_ite_ge_aux QEI.sum_range_ite_ge QEI.box_cnumber_ge QEI.two_integral_boxC_tendsto
  QEI.cutoff_sq_tendsto QEI.State.conjBy QEI.State.conjBy_apply
  QEI.Fock.creat_apply_zero QEI.Fock.vacuum_mul_fockA QEI.Fock.vacuum_star_fockA_mul
  QEI.Fock.fockA_comm QEI.Fock.star_fockA_comm QEI.Fock.fockA_comm_star QEI.Fock.sqz
  QEI.Fock.fockA_mul_sqz QEI.Fock.star_sqz_mul_star_fockA QEI.Fock.kill_right QEI.Fock.kill_left
  QEI.Fock.pairOp QEI.Fock.sqz_pair_offdiag QEI.Fock.update_zero_eq_zero_iff QEI.Fock.val_sqz_vac
  QEI.Fock.star_sqz QEI.Fock.sqz_norm QEI.Fock.sqzDiag QEI.Fock.sqz_pair_diag
  QEI.Fock.twoPt_conjBy_sqz QEI.energy_eq_sum
  QEI.sqWin QEI.sqWin_apply QEI.continuous_fourier_sq QEI.fourier_sq_zero_ne
  QEI.eventually_fourier_sq_ne QEI.box_energy_neg QEI.box_energy_neg_eventually
  QEI.exists_real_window QEI.exists_box_state_neg
  QEI.CCRModes.restrict QEI.CCRModes.restrict_id QEI.twoPt_restrict
  QEI.Fock.sqzState QEI.Fock.twoPt_sqzState QEI.sqzCoef QEI.sqzAmp QEI.sqzEnergy
  QEI.box_energy_sqz_eq QEI.sqzEnergy_re_neg
  QEI.boxTrunc QEI.boxTrunc_injective QEI.boxEnergyAll QEI.qei_box_1p1_all_modes
  QEI.qei_box_1p1_liminf QEI.qei_box_1p1_of_tendsto QEI.box_all_modes_sqz
  QEI.exists_all_modes_state_neg
)
check_file QEI_M3.lean $M3


# ---- QEI_Schwarz (only Mathlib, no local import) and QEI_CFT
# (imports QEI_M3, whose .olean was rebuilt above).  The lists contain EVERY theorem/def/structure
# of the two files; `coverage` below checks it with a grep.
SCHWARZ=(
  QEI.FH.contDiff_deriv_of_smooth QEI.FH.differentiable_of_smooth QEI.FH.integral_deriv_eq_zero
  QEI.FH.integral_mul_deriv_deriv QEI.FH.schwarzian QEI.FH.reparam QEI.FH.deriv_reparam
  QEI.FH.hasDerivAt_inv_sq QEI.FH.hasDerivAt_W1 QEI.FH.schwarzian_reparam QEI.FH.Admissible
  QEI.FH.Admissible.smooth QEI.FH.Admissible.pos QEI.FH.Admissible.deriv_hasCompactSupport
  QEI.FH.Admissible.integrable_deriv_sq QEI.FH.integral_sq_mul_schwarzian QEI.FH.CFTQEIHyp
  QEI.FH.qei_fh_regularised QEI.FH.exists_bump QEI.FH.bump QEI.FH.bump_tsupport
  QEI.FH.bump_hasCompactSupport QEI.FH.bump_smooth QEI.FH.bump_mem QEI.FH.bump_nonneg
  QEI.FH.bump_zero QEI.FH.bump_eq_zero QEI.FH.deriv_bump_eq_zero QEI.FH.integral_bump_pos
  QEI.FH.plateau QEI.FH.plateau_smooth QEI.FH.plateau_nonneg QEI.FH.integral_plateau
  QEI.FH.plateau_eq_zero QEI.FH.deriv_plateau_eq_zero QEI.FH.plateau_hasCompactSupport
  QEI.FH.integrable_plateau QEI.FH.integrable_deriv_plateau_sq QEI.FH.regD QEI.FH.regW QEI.FH.regK
  QEI.FH.regEta QEI.FH.regD_nonneg QEI.FH.hasCompactSupport_ratio QEI.FH.integrable_ratio
  QEI.FH.regD_le QEI.FH.regW_pos QEI.FH.regW_smooth QEI.FH.regK_smooth QEI.FH.regK_pos
  QEI.FH.regK_inv_sq QEI.FH.regK_sq QEI.FH.regK_admissible QEI.FH.regK_deriv_sq_le
  QEI.FH.regK_sq_eq QEI.FH.regEta_continuous QEI.FH.regEta_hasCompactSupport
  QEI.FH.regEta_abs_le_one QEI.FH.qei_fh_window
  QEI.FH.qei_fh_static QEI.FH.qei_fh_gap_fe QEI.FH.CFTQEIHyp.trivial QEI.FH.coherentE
  QEI.FH.continuous_ratio
  QEI.FH.hasCompactSupport_ratio2 QEI.FH.integrable_mul_ratio QEI.FH.ground_state_nonneg
  QEI.FH.CFTQEIHyp.coherent QEI.FH.qei_fh_attained QEI.FH.exists_admissible_nonconst
  QEI.FH.exists_cft_interface_neg QEI.FH.qei_fh_const_optimal
  QEI.FH.physE QEI.FH.physE_lineal QEI.FH.physE_decay QEI.FH.CFTQEIHyp.ofDensity
  QEI.FH.physE_not_lineal_all
  QEI.FH.coherentDensity QEI.FH.coherentE_eq_physE QEI.FH.coherentDensity_continuous
  QEI.FH.coherentDensity_hasCompactSupport QEI.FH.coherentDensity_integrable
  QEI.FH.CFTQEIHyp.coherentOfDensity QEI.FH.exists_cft_density_neg
  QEI.FH.winCutoff QEI.FH.winCutoff_scaled_eq_one QEI.FH.deriv_winCutoff_scaled_eq_zero
  QEI.FH.integral_deriv_winCutoff_scaled_sq QEI.FH.exists_cft_window_below QEI.FH.qei_fh_window_optimal
)
check_file QEI_Schwarz.lean $SCHWARZ

CFT=(
  QEI.multiP QEI.multiNu QEI.amp_multiP QEI.frq_multiNu QEI.sum_multi_collapse
  QEI.energy_multi_eq_sum QEI.multi_cnumber QEI.boxEnergyK QEI.boxEnergyK_eq_sum QEI.qei_box_1p1_K
  QEI.chiralP QEI.chiralP_left QEI.chiralP_right QEI.chiralP_weight QEI.chiral_cnumber_eq
  QEI.nullEnergyK QEI.nullEnergyK_eq_sum QEI.qei_null_box_1p1_K QEI.energy_eq_zero_of_twoPt
  QEI.energy_sqz_single QEI.energy_multi_sqz QEI.boxEnergyK_sqz QEI.null_energy_sqz_single
  QEI.nullEnergyK_sqz QEI.exists_boxK_state_neg QEI.exists_nullK_state_neg QEI.fh_const_fourier
  QEI.fe_chiral_const_fourier
)
check_file QEI_CFT.lean $CFT

# ---- QEI_Null imports QEI_CFT.  Rebuild QEI_CFT's .olean first
# (compila.sh refuses it if QEI_M3's .olean, rebuilt above, changed), so that every .olean used is
# consistent with the current sources.  The list contains EVERY theorem/def of QEI_Null.lean
# (checked by `coverage` below).
"$D/compila.sh" QEI_CFT.lean > /dev/null 2>&1 || { echo "olean build FAILED: QEI_CFT.lean"; echo "OLEAN_FAIL QEI_CFT.lean" >> "$LOG"; }
NULL=(
  QEI.nullP QEI.nullPv QEI.nullP_eq_chiralP QEI.nullP_left QEI.nullP_right QEI.null_weight
  QEI.nullPv_right QEI.nullPv_left QEI.nullV_weight QEI.boxKc QEI.boxMode_right_eq
  QEI.boxMode_left_eq QEI.cexpI_boxPhase QEI.boxMode_hasDerivAt_u QEI.boxMode_hasDerivAt_v
  QEI.amp_rot QEI.energy_rotate QEI.nullEnergy QEI.nullEnergyV QEI.boxEnergy_eq_null_add
  QEI.amp_nullP_left QEI.nullEnergy_congr_right QEI.null_cnumber_eq QEI.nullV_cnumber_eq
  QEI.qei_half_box QEI.qei_null_box_1p1 QEI.qei_nullV_box_1p1 QEI.nullEnergyAll
  QEI.qei_null_box_1p1_all_modes QEI.qei_null_box_1p1_liminf QEI.qei_null_box_1p1_of_tendsto
  QEI.null_energy_sqz_eq QEI.null_energy_neg QEI.exists_null_state_neg QEI.null_all_modes_sqz
  QEI.exists_null_all_modes_state_neg QEI.null_energy_left_sqz QEI.nullV_energy_left_sqz
  QEI.box_energy_left_sqz QEI.qei_null_1p1_of_interface QEI.integrable_comp_abs_of_Ioi
  QEI.QEIHyp.nullSharp QEI.integral_norm_sq_deriv_pos QEI.exists_null_interface_neg QEI.fieldFormAt
  QEI.fieldFormAt_zero QEI.fieldFormAt_null QEI.null_coord QEI.nullRayEnergy QEI.nullRayEnergy_eq
  QEI.dsnecEnergy QEI.dsnecEnergy_eq
  QEI.integral_sq_of_real QEI.dsnec_box_1p1 QEI.integral_norm_sq_pos QEI.exists_dsnec_state_neg
  QEI.qei_nullRay_box_1p1 QEI.fieldFormAt_nullV QEI.null_coord_v QEI.nullRayEnergyV
  QEI.nullRayEnergyV_eq QEI.qei_nullRayV_box_1p1
)
check_file QEI_Null.lean $NULL

coverage () {  # $1 = file, rest = list; EVERY declaration must be listed:
  # names come from coverage_decls.pl (namespace-aware, sees @[...], private/protected/noncomputable
  # and indentation), compared EXACTLY with the fully-qualified names of the list.
  local F="$1"; shift
  local L=" $* " MISS="" ANON=0 n
  for n in $(perl "$D/coverage_decls.pl" "$D/$F"); do
    if [[ "$n" == ANON_INSTANCE ]]; then ANON=$((ANON+1)); continue; fi
    [[ "$L" == *" $n "* ]] || MISS="$MISS $n"
  done
  echo "COVERAGE $F missing:${MISS:- none}  (anonymous instances: $ANON, listed by their generated name)" | tee -a "$LOG"
}
coverage QEI_M1.lean $M1
coverage QEI_Fourier.lean $FOURIER
coverage QEI_M2.lean $M2
coverage QEI_M3.lean $M3
coverage QEI_Schwarz.lean $SCHWARZ
coverage QEI_CFT.lean $CFT
coverage QEI_Null.lean $NULL

echo "errors: $(grep -c ': error' "$LOG")   sorry warnings: $(grep -c 'declaration uses' "$LOG")"
PAT1='(^|[^a-z_])(sorry|admit|opaque|native_decide)([^a-z_]|$)|^axiom '
PAT2='^[^:]*:[0-9]+:(-- |What is PROVED)'
SCAN=`grep -HnE "$PAT1" "$D"/QEI*.lean | grep -vE "$PAT2" | wc -l | tr -d " "`
echo "source scan (sorry/admit/opaque/native_decide/axiom in code): $SCAN"
echo "SOURCE_SCAN $SCAN" >> "$LOG"
