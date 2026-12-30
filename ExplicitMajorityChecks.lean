import ExplicitMajority

/-!
# Axiom audit

The build fails if any result listed here starts to depend on an axiom other than `propext`,
`Classical.choice` and `Quot.sound` (for instance `sorryAx` or `Lean.ofReduceBool`). Every theorem
named in the results table of `README.md` has its own guard here; keep the two lists in step.
-/

/-- info: 'ExplicitMajority.Formula.charge_subst' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ExplicitMajority.Formula.charge_subst

/-- info: 'ExplicitMajority.Formula.eval_subst' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ExplicitMajority.Formula.eval_subst

/-- info: 'ExplicitMajority.Formula.eval_simplify' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ExplicitMajority.Formula.eval_simplify

/-- info: 'ExplicitMajority.Formula.charge_simplify_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExplicitMajority.Formula.charge_simplify_le

/-- info: 'ExplicitMajority.Formula.normal_simplify' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ExplicitMajority.Formula.normal_simplify

/-- info: 'ExplicitMajority.Formula.size_le_of_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExplicitMajority.Formula.size_le_of_normal

/--
info: 'ExplicitMajority.naiveBuilder_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.naiveBuilder_correct

/--
info: 'ExplicitMajority.naiveBuilder_leaves_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.naiveBuilder_leaves_lt

/--
info: 'ExplicitMajority.eval_ternaryThirdRank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.eval_ternaryThirdRank

/-- info: 'ExplicitMajority.leaves_ternaryThirdRank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExplicitMajority.leaves_ternaryThirdRank

/--
info: 'ExplicitMajority.rank3of8_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.rank3of8_correct

/-- info: 'ExplicitMajority.rank3of8_leaves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExplicitMajority.rank3of8_leaves

/-- info: 'ExplicitMajority.cap_rank_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExplicitMajority.cap_rank_iff

/-- info: 'ExplicitMajority.eval_rawCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExplicitMajority.eval_rawCap

/-! ### The conditional global theorem -/

/--
info: 'ExplicitMajority.Global.weight_eq_highCount_add_signedDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.weight_eq_highCount_add_signedDiff

/--
info: 'ExplicitMajority.Global.eval_eq_decide_of_critical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.eval_eq_decide_of_critical

/--
info: 'ExplicitMajority.Global.eval_subst_padSubst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.eval_subst_padSubst

/--
info: 'ExplicitMajority.Global.Construction.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Construction.correct

/--
info: 'ExplicitMajority.Global.Construction.leaves_build_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Construction.leaves_build_le

/--
info: 'ExplicitMajority.Global.Construction.baselines_finalLay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Construction.baselines_finalLay

/--
info: 'ExplicitMajority.Global.densityReadout_accept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.densityReadout_accept

/--
info: 'ExplicitMajority.Global.densityReadout_reject' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.densityReadout_reject

/--
info: 'ExplicitMajority.Global.densityReadout_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.densityReadout_cost

/--
info: 'ExplicitMajority.Global.isDensityReader_naive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.isDensityReader_naive

/--
info: 'ExplicitMajority.Global.Construction.leaves_build_le_of_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Construction.leaves_build_le_of_density

/--
info: 'ExplicitMajority.Global.copyConstruction_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.copyConstruction_sound

/--
info: 'ExplicitMajority.Global.copyConstruction_costBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.copyConstruction_costBound

/--
info: 'ExplicitMajority.Global.copyConstruction_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.copyConstruction_correct

/-! ### Local ranks, Lemmas 3–4 -/

/-- info: 'ExplicitMajority.amplify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExplicitMajority.amplify

/--
info: 'ExplicitMajority.exists_edgeRank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.exists_edgeRank

/--
info: 'ExplicitMajority.exists_threshold_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.exists_threshold_le_pow

/--
info: 'ExplicitMajority.exists_signedRank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.exists_signedRank

/--
info: 'ExplicitMajority.eval_smallestFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.eval_smallestFormula

/--
info: 'ExplicitMajority.leaves_smallestFormula_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.leaves_smallestFormula_le

/--
info: 'ExplicitMajority.eval_thresholdGate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.eval_thresholdGate

/--
info: 'ExplicitMajority.leaves_thresholdGate_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.leaves_thresholdGate_le

/--
info: 'ExplicitMajority.eval_edgeRankFor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.eval_edgeRankFor

/--
info: 'ExplicitMajority.charge_edgeRankFor_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.charge_edgeRankFor_le

/--
info: 'ExplicitMajority.charge_edgeRankFor_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.charge_edgeRankFor_le_pow

/--
info: 'ExplicitMajority.eval_signedRankFor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.eval_signedRankFor

/--
info: 'ExplicitMajority.charge_signedRankFor_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.charge_signedRankFor_le

/--
info: 'ExplicitMajority.capPass_eq_take' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.capPass_eq_take

/--
info: 'ExplicitMajority.count_capPass_add_capEmits' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.count_capPass_add_capEmits

/--
info: 'ExplicitMajority.eval_capGate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.eval_capGate

/--
info: 'ExplicitMajority.getD_capMerge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.getD_capMerge

/--
info: 'ExplicitMajority.eval_capGate_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.eval_capGate_dual

/--
info: 'ExplicitMajority.charge_capTreeHigh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.charge_capTreeHigh

/--
info: 'ExplicitMajority.charge_capTree_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.charge_capTree_le

/--
info: 'ExplicitMajority.height_balancedTree_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.height_balancedTree_le

/--
info: 'ExplicitMajority.charge_capTree_balanced_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.charge_capTree_balanced_le

/--
info: 'ExplicitMajority.eval_cappedComparison' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.eval_cappedComparison

/--
info: 'ExplicitMajority.charge_cappedComparison_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.charge_cappedComparison_le

/--
info: 'ExplicitMajority.count_cappedComparison' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.count_cappedComparison

/--
info: 'ExplicitMajority.count_capPass_balancedTree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.count_capPass_balancedTree

/--
info: 'ExplicitMajority.mem_capTree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.mem_capTree

/--
info: 'ExplicitMajority.isRankFam_splitSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.isRankFam_splitSum

/--
info: 'ExplicitMajority.isRankFam_symFam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.isRankFam_symFam

/--
info: 'ExplicitMajority.eval_diagram_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.eval_diagram_of_check

/--
info: 'ExplicitMajority.trifferent_sixLabels' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.trifferent_sixLabels

/--
info: 'ExplicitMajority.trifferent_kurzLabels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.trifferent_kurzLabels

/--
info: 'ExplicitMajority.eval_third5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.eval_third5

/--
info: 'ExplicitMajority.check_t84_7' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ExplicitMajority.check_t84_7

/--
info: 'ExplicitMajority.isRankFam_rank16' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.isRankFam_rank16

/--
info: 'ExplicitMajority.isRankFam_rank32' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.isRankFam_rank32

/--
info: 'ExplicitMajority.isRankFam_rank64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.isRankFam_rank64

/--
info: 'ExplicitMajority.leaves_rank8' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.leaves_rank8

/--
info: 'ExplicitMajority.leaves_rank16' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.leaves_rank16

/--
info: 'ExplicitMajority.leaves_rank32' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.leaves_rank32

/--
info: 'ExplicitMajority.leaves_rank64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.leaves_rank64

/--
info: 'ExplicitMajority.DigitOp.dual_conserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.DigitOp.dual_conserve

/--
info: 'ExplicitMajority.DigitOp.dual_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.DigitOp.dual_square

/--
info: 'ExplicitMajority.leaves_digit2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.leaves_digit2

/--
info: 'ExplicitMajority.leaves_digit4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.leaves_digit4

/--
info: 'ExplicitMajority.eval_digit64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.eval_digit64

/--
info: 'ExplicitMajority.count_digit64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.count_digit64

/--
info: 'ExplicitMajority.square_digit64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.square_digit64

/--
info: 'ExplicitMajority.leaves_digit64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.leaves_digit64

/--
info: 'ExplicitMajority.sum_leaves_digit64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.sum_leaves_digit64

/-- info: 'ExplicitMajority.bandBits_count' does not depend on any axioms -/
#guard_msgs in
#print axioms ExplicitMajority.bandBits_count

/--
info: 'ExplicitMajority.numWords_mul_prod_factorial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.numWords_mul_prod_factorial

/--
info: 'ExplicitMajority.numWords_mul_prod_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.numWords_mul_prod_pow_le

/--
info: 'ExplicitMajority.sum_wt_subWires' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.sum_wt_subWires

/--
info: 'ExplicitMajority.sum_d_sq_wt_subWires_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.sum_d_sq_wt_subWires_le

/--
info: 'ExplicitMajority.score_returnNodes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.score_returnNodes

/--
info: 'ExplicitMajority.shape_returnNodes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.shape_returnNodes

/--
info: 'ExplicitMajority.count_returnNodes_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.count_returnNodes_le

/--
info: 'ExplicitMajority.histC_le_of_sorted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.histC_le_of_sorted

/--
info: 'ExplicitMajority.histC_mul_le_of_indiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.histC_mul_le_of_indiv

/--
info: 'ExplicitMajority.error_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.error_band

/--
info: 'ExplicitMajority.error_indiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.error_indiv

/--
info: 'ExplicitMajority.eval_nodeOuts_indiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.eval_nodeOuts_indiv

/--
info: 'ExplicitMajority.eval_nodeOuts_sorted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.eval_nodeOuts_sorted

/--
info: 'ExplicitMajority.totalCost_bestRots_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.totalCost_bestRots_le

/--
info: 'ExplicitMajority.retBound_le_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.retBound_le_price

/--
info: 'ExplicitMajority.leaves_digit64Fin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.leaves_digit64Fin

/--
info: 'ExplicitMajority.error_band_digit64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.error_band_digit64

/--
info: 'ExplicitMajority.error_indiv_digit64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.error_indiv_digit64

/--
info: 'ExplicitMajority.totalCost_bestRots_le_digit64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.totalCost_bestRots_le_digit64

/--
info: 'ExplicitMajority.Mixer.rowPerm_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.rowPerm_factor

/--
info: 'ExplicitMajority.Mixer.rowPerm_symm_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.rowPerm_symm_factor

/--
info: 'ExplicitMajority.Mixer.spectral_of_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.spectral_of_le_one

/--
info: 'ExplicitMajority.Mixer.nbOp_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.nbOp_one

/--
info: 'ExplicitMajority.Mixer.nbOp_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.nbOp_two

/--
info: 'ExplicitMajority.Mixer.nbOp_rec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.nbOp_rec

/--
info: 'ExplicitMajority.Mixer.suffixOp_succ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.suffixOp_succ_eq

/--
info: 'ExplicitMajority.Mixer.energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.energy_bound

/--
info: 'ExplicitMajority.Mixer.nbOp_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.nbOp_norm_le

/--
info: 'ExplicitMajority.Mixer.suffixOp_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.suffixOp_norm_le

/--
info: 'ExplicitMajority.Mixer.suffixOp_emb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.suffixOp_emb

/--
info: 'ExplicitMajority.Mixer.walk_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.walk_block

/--
info: 'ExplicitMajority.Mixer.walk_block_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.walk_block_inv

/--
info: 'ExplicitMajority.Mixer.sum_mixCount' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.sum_mixCount

/--
info: 'ExplicitMajority.Mixer.sum_Ico_eq_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.sum_Ico_eq_cut

/--
info: 'ExplicitMajority.Mixer.card_cutBlocks_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.card_cutBlocks_le

/--
info: 'ExplicitMajority.Mixer.cutBlocks_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.cutBlocks_bounds

/--
info: 'ExplicitMajority.Mixer.interval_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.interval_bound

/--
info: 'ExplicitMajority.Mixer.mixer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.mixer

/--
info: 'ExplicitMajority.Mixer.mixer_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.mixer_inv

/--
info: 'ExplicitMajority.Mixer.mixer_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.mixer_band

/--
info: 'ExplicitMajority.Mixer.mixer_node' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.mixer_node

/--
info: 'ExplicitMajority.Mixer.mixer_nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.mixer_nodes

/--
info: 'ExplicitMajority.Mixer.mixer_node_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.mixer_node_inv

/--
info: 'ExplicitMajority.Mixer.mixer_nodes_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.mixer_nodes_inv

/--
info: 'ExplicitMajority.Mixer.mixer_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.mixer_log






/--
info: 'ExplicitMajority.Routing.pairing_survivors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.pairing_survivors

/--
info: 'ExplicitMajority.Routing.pairing_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.pairing_signed

/--
info: 'ExplicitMajority.Routing.pairing_above_cap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.pairing_above_cap

/--
info: 'ExplicitMajority.Routing.pair_conserves' does not depend on any axioms
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.pair_conserves


/--
info: 'ExplicitMajority.Routing.slice_markRun' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.slice_markRun

/--
info: 'ExplicitMajority.Routing.dealMarks_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.dealMarks_eq

/--
info: 'ExplicitMajority.Routing.sum_dealMarks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.sum_dealMarks

/--
info: 'ExplicitMajority.Routing.lt_dealMarks_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.lt_dealMarks_iff

/--
info: 'ExplicitMajority.Routing.dealMarks_spread' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.dealMarks_spread

/--
info: 'ExplicitMajority.Routing.dealMarks_extreme' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.dealMarks_extreme

/--
info: 'ExplicitMajority.Routing.dealBit_antitone' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.dealBit_antitone

/--
info: 'ExplicitMajority.Routing.lane_order' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.lane_order

/--
info: 'ExplicitMajority.Routing.corner_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.corner_bound

/--
info: 'ExplicitMajority.Routing.excess_le_of_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.excess_le_of_mono

/--
info: 'ExplicitMajority.Routing.capCount_excess_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.capCount_excess_le



/--
info: 'ExplicitMajority.Routing.count_drop_capMerge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.count_drop_capMerge

/--
info: 'ExplicitMajority.Routing.signed_tail_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.signed_tail_le

/--
info: 'ExplicitMajority.Routing.spill_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.spill_le

/--
info: 'ExplicitMajority.Routing.tail_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.tail_le_sq

/--
info: 'ExplicitMajority.Routing.pos_sub_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.pos_sub_le_sq

/--
info: 'ExplicitMajority.Routing.tail_le_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.tail_le_cube

/--
info: 'ExplicitMajority.Routing.sum_abs_cube_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.sum_abs_cube_le

/--
info: 'ExplicitMajority.Routing.clip_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.clip_lipschitz

/--
info: 'ExplicitMajority.Routing.sum_abs_le_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.sum_abs_le_sqrt

/--
info: 'ExplicitMajority.Routing.twoRes_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.twoRes_block

/--
info: 'ExplicitMajority.Routing.twoRes_intermediate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.twoRes_intermediate

/--
info: 'ExplicitMajority.Routing.laneCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.laneCount_eq

/--
info: 'ExplicitMajority.Routing.twoRes_lane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.twoRes_lane

/--
info: 'ExplicitMajority.Routing.group_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.group_sq_le

/--
info: 'ExplicitMajority.Routing.sharedPass_eq_take' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.sharedPass_eq_take

/--
info: 'ExplicitMajority.Routing.count_sharedPass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.count_sharedPass

/--
info: 'ExplicitMajority.Routing.getD_sharedMerge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.getD_sharedMerge

/--
info: 'ExplicitMajority.Routing.eval_shared_capGate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.eval_shared_capGate

/--
info: 'ExplicitMajority.Routing.count_shared_conserve' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.count_shared_conserve

/--
info: 'ExplicitMajority.Routing.pairing1_low_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.pairing1_low_iff

/--
info: 'ExplicitMajority.Routing.pairing1_high_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.pairing1_high_iff

/--
info: 'ExplicitMajority.Routing.route_append' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.route_append

/--
info: 'ExplicitMajority.Routing.count_route' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.count_route

/--
info: 'ExplicitMajority.Routing.length_route' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.length_route

/--
info: 'ExplicitMajority.Routing.route_markRun' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.route_markRun

/--
info: 'ExplicitMajority.Routing.route_intervalList' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.route_intervalList

/--
info: 'ExplicitMajority.Routing.route_pairLow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.route_pairLow

/--
info: 'ExplicitMajority.Routing.route_pairHigh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.route_pairHigh

/--
info: 'ExplicitMajority.Routing.count_capEmits_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.count_capEmits_eq_zero

/--
info: 'ExplicitMajority.Routing.transfer_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.transfer_excess

/--
info: 'ExplicitMajority.Routing.vcapPass_eq_take' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.vcapPass_eq_take

/--
info: 'ExplicitMajority.Routing.count_vcapPass_add_vcapEmits' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.count_vcapPass_add_vcapEmits

/--
info: 'ExplicitMajority.Routing.getD_vcapMerge_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.getD_vcapMerge_raw

/--
info: 'ExplicitMajority.Routing.eval_vcapGate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.eval_vcapGate

/--
info: 'ExplicitMajority.Routing.vcapPass_const' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.vcapPass_const

-- Central and side routing, part 2 (manuscript sections 5.4 and 7.3-7.5).

/--
info: 'ExplicitMajority.Routing.widths_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.widths_moment

/--
info: 'ExplicitMajority.Routing.widths_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.widths_last

/--
info: 'ExplicitMajority.Routing.schedule_numerator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.schedule_numerator

/--
info: 'ExplicitMajority.Routing.split_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.split_gap

/--
info: 'ExplicitMajority.Routing.split_main_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.split_main_gap

/--
info: 'ExplicitMajority.Routing.survAbove_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.survAbove_eq

/--
info: 'ExplicitMajority.Routing.route_survivors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.route_survivors

/--
info: 'ExplicitMajority.Routing.shared_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.shared_excess

/--
info: 'ExplicitMajority.Routing.pass_survivors_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.pass_survivors_le

/--
info: 'ExplicitMajority.Routing.pass_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.pass_tail_le

/--
info: 'ExplicitMajority.Routing.pass_excess_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.pass_excess_le

/--
info: 'ExplicitMajority.Routing.pass_signed_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.pass_signed_eq

/--
info: 'ExplicitMajority.Routing.pass_band_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.pass_band_le

/--
info: 'ExplicitMajority.Routing.sum_var_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.sum_var_le

/--
info: 'ExplicitMajority.Routing.deviation_mixer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.deviation_mixer

/--
info: 'ExplicitMajority.Routing.interval_mixer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.interval_mixer

/--
info: 'ExplicitMajority.Routing.lane_var_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.lane_var_eq

/--
info: 'ExplicitMajority.Routing.lane_between_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.lane_between_le

/--
info: 'ExplicitMajority.Routing.deviation_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.deviation_cube

/--
info: 'ExplicitMajority.Routing.arrivals_var_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.arrivals_var_le

/--
info: 'ExplicitMajority.Routing.Passes.signed_telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.Passes.signed_telescope

/--
info: 'ExplicitMajority.Routing.Passes.signed_induction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.Passes.signed_induction

/--
info: 'ExplicitMajority.Routing.Passes.permanent_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.Passes.permanent_le

/--
info: 'ExplicitMajority.Routing.Passes.band_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.Passes.band_le

/--
info: 'ExplicitMajority.Routing.relations_of_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.relations_of_exponents

/--
info: 'ExplicitMajority.Routing.schedule_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.schedule_exponents

/--
info: 'ExplicitMajority.Routing.widths_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.widths_closed

/--
info: 'ExplicitMajority.Routing.widths_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.widths_nonneg

/--
info: 'ExplicitMajority.Routing.widths_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.widths_gap

/--
info: 'ExplicitMajority.Routing.cap_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.cap_exponent

/--
info: 'ExplicitMajority.Routing.survAbove_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.survAbove_zero

/--
info: 'ExplicitMajority.Routing.mean_signed_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.mean_signed_eq

/--
info: 'ExplicitMajority.Routing.mixCount_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.mixCount_full

/--
info: 'ExplicitMajority.Routing.mixCount_le_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.mixCount_le_window

/--
info: 'ExplicitMajority.Routing.mixCount_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.mixCount_add

/--
info: 'ExplicitMajority.Routing.mixCount_sum_groups' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.mixCount_sum_groups

/--
info: 'ExplicitMajority.Routing.band_rel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.band_rel

/--
info: 'ExplicitMajority.Routing.schedule_exponents_wait' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.schedule_exponents_wait

/--
info: 'ExplicitMajority.Routing.Passes.band_le_above' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.Passes.band_le_above

/--
info: 'ExplicitMajority.Routing.Passes.special_dev_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.Passes.special_dev_le

/--
info: 'ExplicitMajority.Routing.bandDev_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.bandDev_le

/--
info: 'ExplicitMajority.Routing.family_interval' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.family_interval

/--
info: 'ExplicitMajority.Routing.familyDev_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.familyDev_le

/--
info: 'ExplicitMajority.Routing.paired_band_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.paired_band_scale

/--
info: 'ExplicitMajority.Routing.comp_cap_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.comp_cap_lt

/--
info: 'ExplicitMajority.Routing.schedule_exponents_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.schedule_exponents_gen
