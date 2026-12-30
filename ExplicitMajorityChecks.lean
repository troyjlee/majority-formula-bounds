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

/--
info: 'ExplicitMajority.Printer.readQuery_encodeQuery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.readQuery_encodeQuery

/--
info: 'ExplicitMajority.Printer.readTree_encodeTree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.readTree_encodeTree

/--
info: 'ExplicitMajority.Printer.decodeTree_encodeTree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.decodeTree_encodeTree

/--
info: 'ExplicitMajority.Printer.length_output' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.length_output

/--
info: 'ExplicitMajority.Printer.output_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.output_correct

/--
info: 'ExplicitMajority.Printer.Program.seq_computes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.Program.seq_computes

/--
info: 'ExplicitMajority.Printer.Program.polyPrinter_of_computes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.Program.polyPrinter_of_computes

/--
info: 'ExplicitMajority.Printer.Unfold.call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.Unfold.call

/--
info: 'ExplicitMajority.Printer.Unfold.Visit.computes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.Unfold.Visit.computes

/--
info: 'ExplicitMajority.Printer.Circuit.length_compile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.Circuit.length_compile

/--
info: 'ExplicitMajority.Printer.Circuit.computes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.Circuit.computes

/--
info: 'ExplicitMajority.Printer.Program.Computes.length_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.Program.Computes.length_le

/--
info: 'ExplicitMajority.Printer.polynomial_nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.polynomial_nodes

/--
info: 'ExplicitMajority.Printer.PolyCircuit.polyPrinter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.PolyCircuit.polyPrinter

/--
info: 'ExplicitMajority.gamma_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.gamma_bounds

/--
info: 'ExplicitMajority.v_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.v_bounds

/--
info: 'ExplicitMajority.alpha_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.alpha_bounds

/--
info: 'ExplicitMajority.leaves_le_decimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.leaves_le_decimal

/--
info: 'ExplicitMajority.Global.Scale.B_atTop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scale.B_atTop

/--
info: 'ExplicitMajority.Global.Scale.m_atTop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scale.m_atTop

/--
info: 'ExplicitMajority.Global.Scale.search_subpolynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scale.search_subpolynomial

/--
info: 'ExplicitMajority.Global.Scale.logD_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scale.logD_ratio

/--
info: 'ExplicitMajority.Global.Scale.mc_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scale.mc_tendsto

/--
info: 'ExplicitMajority.Global.Scale.loss_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scale.loss_le

/--
info: 'ExplicitMajority.Global.Scale.loss_subpower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scale.loss_subpower

/--
info: 'ExplicitMajority.Global.Scale.routing_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scale.routing_slack

/--
info: 'ExplicitMajority.Global.Params.pow_rounds_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Params.pow_rounds_le

/--
info: 'ExplicitMajority.Global.Construction.leaves_of_charges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Construction.leaves_of_charges

/--
info: 'ExplicitMajority.Global.Family.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Family.correct

/--
info: 'ExplicitMajority.Global.Family.leafExponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Family.leafExponent

/--
info: 'ExplicitMajority.Global.Family.explicit_of_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Family.explicit_of_local

/--
info: 'ExplicitMajority.Global.Reader.gate_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Reader.gate_quadratic

/--
info: 'ExplicitMajority.Global.Reader.sample_variance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Reader.sample_variance

/--
info: 'ExplicitMajority.Global.Reader.layer_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Reader.layer_correct

/--
info: 'ExplicitMajority.Global.Reader.Params.leaves_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Reader.Params.leaves_raw

/--
info: 'ExplicitMajority.Global.Reader.Params.isDensityReader' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Reader.Params.isDensityReader

/--
info: 'ExplicitMajority.Global.Reader.degrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Reader.degrees

/--
info: 'ExplicitMajority.Global.Reader.gate_costs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Reader.gate_costs

/--
info: 'ExplicitMajority.Global.Reader.reader' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Reader.reader

/--
info: 'ExplicitMajority.Global.Params.population_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Params.population_le

/--
info: 'ExplicitMajority.Global.Reader.price_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Reader.price_le

/--
info: 'ExplicitMajority.Global.Construction.end_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Construction.end_charge

/--
info: 'ExplicitMajority.Global.Scheme.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scheme.sound

/--
info: 'ExplicitMajority.Global.Scheme.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scheme.correct

/--
info: 'ExplicitMajority.Global.Scheme.localBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scheme.localBounds

/--
info: 'ExplicitMajority.Global.Scheme.leafExponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scheme.leafExponent

/--
info: 'ExplicitMajority.Global.Scheme.explicit_of_scheme' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scheme.explicit_of_scheme

/--
info: 'ExplicitMajority.Printer.Key.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.Key.add_spec

/--
info: 'ExplicitMajority.Printer.Key.bank_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.Key.bank_spec

/--
info: 'ExplicitMajority.Printer.Network.counts_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.Network.counts_eq

/--
info: 'ExplicitMajority.Printer.Plan.circuit_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.Plan.circuit_spec

/--
info: 'ExplicitMajority.Global.Construction.stage_prepare' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Construction.stage_prepare

/--
info: 'ExplicitMajority.Global.Construction.unroll_plan' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Construction.unroll_plan

/--
info: 'ExplicitMajority.Global.Construction.circuit_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Construction.circuit_spec

/--
info: 'ExplicitMajority.Global.Scheme.circuit_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scheme.circuit_spec

/--
info: 'ExplicitMajority.Global.Scheme.code_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scheme.code_length

/--
info: 'ExplicitMajority.Global.Scheme.print_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scheme.print_steps

/--
info: 'ExplicitMajority.Global.Scheme.explicit_of_generator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scheme.explicit_of_generator

/--
info: 'ExplicitMajority.Printer.query_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.query_injective

/--
info: 'ExplicitMajority.Printer.Program.Covers.of_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.Program.Covers.of_cutoff

/--
info: 'ExplicitMajority.Global.Scheme.generationTime_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scheme.generationTime_of_eventually

/--
info: 'ExplicitMajority.Schedule.Line.value_le_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Line.value_le_upper

/--
info: 'ExplicitMajority.Schedule.counts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.counts

/--
info: 'ExplicitMajority.Schedule.prefix_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.prefix_checked

/--
info: 'ExplicitMajority.Schedule.prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.prefix_bound

/--
info: 'ExplicitMajority.Schedule.geometry_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.geometry_checked

/--
info: 'ExplicitMajority.Schedule.geometry_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.geometry_bound

/--
info: 'ExplicitMajority.Schedule.first_arrival' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.first_arrival

/--
info: 'ExplicitMajority.Schedule.next_arrival' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.next_arrival

/--
info: 'ExplicitMajority.Schedule.parameters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.parameters

/--
info: 'ExplicitMajority.Schedule.u_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.u_scaled

/--
info: 'ExplicitMajority.Schedule.full_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.full_tail

/--
info: 'ExplicitMajority.Schedule.arrival_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.arrival_tail

/--
info: 'ExplicitMajority.Schedule.tail_amplified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.tail_amplified

/--
info: 'ExplicitMajority.Schedule.tail_slopes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.tail_slopes

/--
info: 'ExplicitMajority.Schedule.U_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.U_step

/--
info: 'ExplicitMajority.Schedule.U_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.U_last

/--
info: 'ExplicitMajority.Schedule.U_penultimate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.U_penultimate

/--
info: 'ExplicitMajority.Schedule.finite_schedule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.finite_schedule

/--
info: 'ExplicitMajority.Schedule.routing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.routing

/--
info: 'ExplicitMajority.Schedule.gain_close' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.gain_close

/--
info: 'ExplicitMajority.Schedule.arrival_close' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.arrival_close

/--
info: 'ExplicitMajority.Schedule.full_close' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.full_close

/--
info: 'ExplicitMajority.Schedule.BinaryLog.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.BinaryLog.bounds

/--
info: 'ExplicitMajority.Schedule.BinaryLog.scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.BinaryLog.scaled

/--
info: 'ExplicitMajority.Schedule.Pressure.test_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Pressure.test_sound

/--
info: 'ExplicitMajority.Schedule.Pressure.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Pressure.check_sound

/--
info: 'ExplicitMajority.Schedule.Pressure.two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Pressure.two

/--
info: 'ExplicitMajority.Schedule.Pressure.four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Pressure.four

/--
info: 'ExplicitMajority.Schedule.Pressure.sixtyFour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Pressure.sixtyFour

/--
info: 'ExplicitMajority.Schedule.kappa_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.kappa_bound

/--
info: 'ExplicitMajority.Schedule.return_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.return_prices

/--
info: 'ExplicitMajority.Search.length_bySize' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Search.length_bySize

/--
info: 'ExplicitMajority.Search.size_candidate' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Search.size_candidate

/--
info: 'ExplicitMajority.Search.candidate_count' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Search.candidate_count

/--
info: 'ExplicitMajority.Search.volume_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Search.volume_le

/--
info: 'ExplicitMajority.Search.volume_subpolynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Search.volume_subpolynomial

/--
info: 'ExplicitMajority.Search.stop_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Search.stop_exact

/--
info: 'ExplicitMajority.Search.stop_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Search.stop_gap

/--
info: 'ExplicitMajority.Search.signed_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Search.signed_envelope

/--
info: 'ExplicitMajority.Search.threshold_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Search.threshold_volume

/--
info: 'ExplicitMajority.Search.signed_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Search.signed_volume

/--
info: 'ExplicitMajority.Search.gap_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Search.gap_volume

/--
info: 'ExplicitMajority.Schedule.Exact.val_powers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.val_powers

/--
info: 'ExplicitMajority.Schedule.Exact.positiveSide_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.positiveSide_iff

/--
info: 'ExplicitMajority.Schedule.Exact.sign_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.sign_iff

/--
info: 'ExplicitMajority.Schedule.Exact.ratSign_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.ratSign_iff

/--
info: 'ExplicitMajority.Schedule.Exact.slow_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.slow_iff

/--
info: 'ExplicitMajority.Schedule.Exact.test_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.test_iff

/--
info: 'ExplicitMajority.Schedule.Exact.Affine.down_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.Affine.down_eq

/--
info: 'ExplicitMajority.Schedule.Exact.bits_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.bits_eq

/--
info: 'ExplicitMajority.Schedule.Exact.dyadic_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.dyadic_ge

/--
info: 'ExplicitMajority.Schedule.Exact.dyadic_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.dyadic_le

/--
info: 'ExplicitMajority.Schedule.Exact.width_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.width_eval

/--
info: 'ExplicitMajority.Schedule.Exact.split_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.split_iff

/--
info: 'ExplicitMajority.Schedule.Exact.copies_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.copies_bound

/--
info: 'ExplicitMajority.Schedule.Exact.copies_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.copies_le

/--
info: 'ExplicitMajority.Schedule.Exact.lanes_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.lanes_mul

/--
info: 'ExplicitMajority.Schedule.Exact.lanes_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.lanes_bound

/--
info: 'ExplicitMajority.Schedule.Exact.cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.cuts

/--
info: 'ExplicitMajority.Schedule.Exact.layout_scales' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.layout_scales

/--
info: 'ExplicitMajority.Schedule.Exact.layout_routing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.Exact.layout_routing

/--
info: 'ExplicitMajority.Side.u_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.u_bounds

/--
info: 'ExplicitMajority.Side.sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.sizes

/--
info: 'ExplicitMajority.Side.A_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.A_le

/--
info: 'ExplicitMajority.Side.indices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.indices

/--
info: 'ExplicitMajority.Side.extra_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.extra_bounds

/--
info: 'ExplicitMajority.Side.K_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.K_exact

/--
info: 'ExplicitMajority.Side.width_period' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.width_period

/--
info: 'ExplicitMajority.Side.width_final' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.width_final

/--
info: 'ExplicitMajority.Side.width_retained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.width_retained

/--
info: 'ExplicitMajority.Side.kept_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.kept_bound

/--
info: 'ExplicitMajority.Side.omitted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.omitted

/--
info: 'ExplicitMajority.Side.width_power' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.width_power

/--
info: 'ExplicitMajority.Side.polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.polynomial

/--
info: 'ExplicitMajority.Side.Design.retained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.Design.retained

/--
info: 'ExplicitMajority.Side.Design.costs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.Design.costs

/--
info: 'ExplicitMajority.Side.Design.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.Design.valid

/--
info: 'ExplicitMajority.Side.Design.explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.Design.explicit

/--
info: 'ExplicitMajority.Mixer.Elimination.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.Elimination.check_iff

/--
info: 'ExplicitMajority.Mixer.gram_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.gram_form

/--
info: 'ExplicitMajority.Mixer.certify_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.certify_sound

/--
info: 'ExplicitMajority.Mixer.certify_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.certify_complete

/--
info: 'ExplicitMajority.Mixer.certify_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Mixer.certify_iff

/--
info: 'ExplicitMajority.Init.mixed_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Init.mixed_weight

/--
info: 'ExplicitMajority.Init.arrive_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Init.arrive_sum

/--
info: 'ExplicitMajority.Init.eval_sort' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Init.eval_sort

/--
info: 'ExplicitMajority.Init.low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Init.low

/--
info: 'ExplicitMajority.Init.high' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Init.high

/--
info: 'ExplicitMajority.Init.signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Init.signed

/--
info: 'ExplicitMajority.Init.room' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Init.room

/--
info: 'ExplicitMajority.Init.low_le_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Init.low_le_half

/--
info: 'ExplicitMajority.Init.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Init.sound

/--
info: 'ExplicitMajority.Init.leaf_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Init.leaf_cost

/--
info: 'ExplicitMajority.Init.initialization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Init.initialization

/--
info: 'ExplicitMajority.Round.size_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Round.size_eq

/--
info: 'ExplicitMajority.Round.keep_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Round.keep_le

/--
info: 'ExplicitMajority.Round.balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Round.balanced

/--
info: 'ExplicitMajority.Round.beyond_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Round.beyond_sum

/--
info: 'ExplicitMajority.Round.tail_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Round.tail_low

/--
info: 'ExplicitMajority.Round.tail_high' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Round.tail_high

/--
info: 'ExplicitMajority.Round.Step.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Round.Step.valid

/--
info: 'ExplicitMajority.Round.Algorithm.kept_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Round.Algorithm.kept_prefix

/--
info: 'ExplicitMajority.Round.Algorithm.spectral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Round.Algorithm.spectral

/--
info: 'ExplicitMajority.Round.Algorithm.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Round.Algorithm.valid

/--
info: 'ExplicitMajority.Round.Algorithm.prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Round.Algorithm.prices

/--
info: 'ExplicitMajority.Round.Algorithm.explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Round.Algorithm.explicit

/--
info: 'ExplicitMajority.Schedule.strict_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.strict_margin

/--
info: 'ExplicitMajority.Schedule.margin_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.margin_bound

/--
info: 'ExplicitMajority.Schedule.beta_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.beta_slope

/--
info: 'ExplicitMajority.Schedule.ordinal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.ordinal_bound

/--
info: 'ExplicitMajority.Schedule.full_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.full_nonpos

/--
info: 'ExplicitMajority.Schedule.pass_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Schedule.pass_ceiling

/--
info: 'ExplicitMajority.Printer.Key.insert_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.Key.insert_cost

/--
info: 'ExplicitMajority.Printer.Key.add_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.Key.add_cost

/--
info: 'ExplicitMajority.Printer.Key.bank_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.Key.bank_cost

/--
info: 'ExplicitMajority.Printer.Network.allocate_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.Network.allocate_cost

/--
info: 'ExplicitMajority.Printer.Plan.circuit_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Printer.Plan.circuit_cost

/--
info: 'ExplicitMajority.Global.Construction.mass_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Construction.mass_eq

/--
info: 'ExplicitMajority.Global.Construction.circuit_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Construction.circuit_length

/--
info: 'ExplicitMajority.Global.Construction.space' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Construction.space

/--
info: 'ExplicitMajority.Global.Scheme.storage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Global.Scheme.storage

/--
info: 'ExplicitMajority.Round.Algorithm.storage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Round.Algorithm.storage

/-! ## Charged pools, transfers and return blocks -/

/--
info: 'ExplicitMajority.Pool.Shape.make_spec' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Shape.make_spec

/--
info: 'ExplicitMajority.Pool.Shape.dyadic' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Shape.dyadic

/--
info: 'ExplicitMajority.Pool.Shape.height_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Shape.height_le

/--
info: 'ExplicitMajority.Pool.Shape.factor' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Shape.factor

/--
info: 'ExplicitMajority.Pool.Shape.prefix_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Shape.prefix_at

/--
info: 'ExplicitMajority.Pool.Shape.shuffle_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Shape.shuffle_sum

/--
info: 'ExplicitMajority.Pool.Shape.count_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Shape.count_eval

/--
info: 'ExplicitMajority.Pool.Shape.variance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Shape.variance

/--
info: 'ExplicitMajority.Pool.Profile.charge_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Profile.charge_eq

/--
info: 'ExplicitMajority.Pool.marks_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.marks_le

/--
info: 'ExplicitMajority.Pool.capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.capacity

/--
info: 'ExplicitMajority.Pool.fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.fits

/--
info: 'ExplicitMajority.Pool.count_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.count_sum

/--
info: 'ExplicitMajority.Pool.variance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.variance

/--
info: 'ExplicitMajority.Pool.tails' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.tails

/--
info: 'ExplicitMajority.Pool.sum_lanes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.sum_lanes

/--
info: 'ExplicitMajority.Pool.fine_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.fine_eval

/--
info: 'ExplicitMajority.Pool.lane_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.lane_bounds

/--
info: 'ExplicitMajority.Pool.fine_variance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.fine_variance

/--
info: 'ExplicitMajority.Pool.group_variance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.group_variance

/--
info: 'ExplicitMajority.Pool.split_width' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.split_width

/--
info: 'ExplicitMajority.Pool.split_max' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.split_max

/--
info: 'ExplicitMajority.Pool.near_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.near_factor

/--
info: 'ExplicitMajority.Pool.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.recover

/--
info: 'ExplicitMajority.Pool.intermediate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.intermediate

/--
info: 'ExplicitMajority.Pool.fine_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.fine_all

/--
info: 'ExplicitMajority.Pool.Shape.lane_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Shape.lane_eval

/--
info: 'ExplicitMajority.Pool.Shape.lane_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Shape.lane_sum

/--
info: 'ExplicitMajority.Pool.fine_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.fine_capacity

/--
info: 'ExplicitMajority.Pool.fine_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.fine_fits

/--
info: 'ExplicitMajority.Pool.J_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.J_le

/--
info: 'ExplicitMajority.Pool.omitted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.omitted

/--
info: 'ExplicitMajority.Pool.drift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.drift

/--
info: 'ExplicitMajority.Pool.width_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.width_eq

/--
info: 'ExplicitMajority.Pool.width_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.width_mul

/--
info: 'ExplicitMajority.Pool.Inputs.part_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Inputs.part_sum

/--
info: 'ExplicitMajority.Pool.Inputs.mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Inputs.mean

/--
info: 'ExplicitMajority.Pool.Inputs.side_variance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Inputs.side_variance

/--
info: 'ExplicitMajority.Pool.Inputs.pooled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Inputs.pooled

/--
info: 'ExplicitMajority.Pool.firstPass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.firstPass

/--
info: 'ExplicitMajority.Pool.loss_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.loss_bound

/--
info: 'ExplicitMajority.Pool.permanent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.permanent

/--
info: 'ExplicitMajority.Pool.copies_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.copies_sum

/--
info: 'ExplicitMajority.Pool.Shape.ordered_copies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Shape.ordered_copies

/--
info: 'ExplicitMajority.Pool.charge_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.charge_expand

/--
info: 'ExplicitMajority.Pool.marks_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.marks_expand

/--
info: 'ExplicitMajority.Pool.volume_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.volume_expand

/--
info: 'ExplicitMajority.Pool.reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.reserve

/--
info: 'ExplicitMajority.Pool.return_reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.return_reserve

/--
info: 'ExplicitMajority.Pool.restore' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.restore

/--
info: 'ExplicitMajority.Pool.returned_center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.returned_center

/--
info: 'ExplicitMajority.Pool.Layer.column_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Layer.column_count

/--
info: 'ExplicitMajority.Pool.Layer.column_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Layer.column_cost

/--
info: 'ExplicitMajority.Pool.maxHeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.maxHeight_le

/--
info: 'ExplicitMajority.Pool.Wiring.column_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Wiring.column_count

/--
info: 'ExplicitMajority.Pool.Wiring.column_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Wiring.column_length

/--
info: 'ExplicitMajority.Pool.Wiring.column_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Wiring.column_cost

/--
info: 'ExplicitMajority.Pool.gate_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.gate_eval

/--
info: 'ExplicitMajority.Pool.gate_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.gate_charge

/--
info: 'ExplicitMajority.Pool.start_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.start_cost

/--
info: 'ExplicitMajority.Pool.start_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.start_valid

/--
info: 'ExplicitMajority.Pool.opening_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.opening_spec

/--
info: 'ExplicitMajority.Pool.start_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.start_spec

/--
info: 'ExplicitMajority.Pool.start_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.start_price

/--
info: 'ExplicitMajority.Pool.first_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.first_cap

/--
info: 'ExplicitMajority.Pool.Z_le_A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Z_le_A

/--
info: 'ExplicitMajority.Pool.H_reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.H_reserve

/--
info: 'ExplicitMajority.Pool.first_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.first_tail

/--
info: 'ExplicitMajority.Pool.side_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.side_one

/--
info: 'ExplicitMajority.Pool.cut_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.cut_eq

/--
info: 'ExplicitMajority.Pool.cut_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.cut_mean

/--
info: 'ExplicitMajority.Pool.cube_room' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.cube_room

/--
info: 'ExplicitMajority.Pool.common_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.common_fits

/--
info: 'ExplicitMajority.Pool.overflow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.overflow_le

/--
info: 'ExplicitMajority.Pool.root_only' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.root_only

/--
info: 'ExplicitMajority.Pool.pastAll_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.pastAll_le

/--
info: 'ExplicitMajority.Pool.side_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.side_count

/--
info: 'ExplicitMajority.Pool.side_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.side_cost

/--
info: 'ExplicitMajority.Pool.level_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.level_mix

/--
info: 'ExplicitMajority.Pool.first_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.first_root

/--
info: 'ExplicitMajority.Pool.destinations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.destinations

/--
info: 'ExplicitMajority.Pool.center_destination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.center_destination

/--
info: 'ExplicitMajority.Side.D_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.D_le

/--
info: 'ExplicitMajority.Side.TailBudget.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Side.TailBudget.sharp

/--
info: 'ExplicitMajority.Pool.near_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.near_index

/--
info: 'ExplicitMajority.Pool.near_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.near_count

/--
info: 'ExplicitMajority.Pool.near_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.near_root

/--
info: 'ExplicitMajority.Pool.prefixSize_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.prefixSize_eq

/--
info: 'ExplicitMajority.Pool.outward_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.outward_size

/--
info: 'ExplicitMajority.Pool.center_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.center_size

/--
info: 'ExplicitMajority.Pool.first_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.first_size

/--
info: 'ExplicitMajority.Pool.volume_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.volume_bound

/--
info: 'ExplicitMajority.Pool.paid_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.paid_sum

/--
info: 'ExplicitMajority.Pool.first_paid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.first_paid

/--
info: 'ExplicitMajority.Pool.next_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.next_level

/--
info: 'ExplicitMajority.Pool.selected_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.selected_le

/--
info: 'ExplicitMajority.Pool.reference_lists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.reference_lists

/--
info: 'ExplicitMajority.Pool.outward_lists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.outward_lists

/--
info: 'ExplicitMajority.Pool.center_lists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.center_lists

/--
info: 'ExplicitMajority.Pool.height_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.height_bound

/--
info: 'ExplicitMajority.Pool.slots_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.slots_bound

/--
info: 'ExplicitMajority.Pool.level_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.level_sum

/--
info: 'ExplicitMajority.Pool.forest_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.forest_cost

/--
info: 'ExplicitMajority.Pool.forest_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.forest_bound

/--
info: 'ExplicitMajority.Pool.side_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.side_price

/--
info: 'ExplicitMajority.Pool.cube_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.cube_rate

/--
info: 'ExplicitMajority.Pool.K_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.K_exponent

/--
info: 'ExplicitMajority.Pool.price_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.price_exponent

/--
info: 'ExplicitMajority.Pool.side_cost_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.side_cost_exponent

/--
info: 'ExplicitMajority.Pool.center_cost_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.center_cost_exponent

/--
info: 'ExplicitMajority.Pool.opening_cost_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.opening_cost_exponent

/--
info: 'ExplicitMajority.Pool.uncenter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.uncenter

/--
info: 'ExplicitMajority.Pool.block_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.block_moment

/--
info: 'ExplicitMajority.Pool.blocks_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.blocks_moment

/--
info: 'ExplicitMajority.Pool.Block.error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Block.error

/--
info: 'ExplicitMajority.Pool.Block.product_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Pool.Block.product_bound

/-! ## Central passes -/

/--
info: 'ExplicitMajority.Routing.Passes.Arrivals.scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Routing.Passes.Arrivals.scaled

/--
info: 'ExplicitMajority.Central.received' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.received

/--
info: 'ExplicitMajority.Central.arrivals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.arrivals

/--
info: 'ExplicitMajority.Central.balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.balance

/--
info: 'ExplicitMajority.Central.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.complete

/--
info: 'ExplicitMajority.Central.conserved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.conserved

/--
info: 'ExplicitMajority.Central.Bands.charge_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.Bands.charge_nonneg

/--
info: 'ExplicitMajority.Central.Bands.multiplier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.Bands.multiplier

/--
info: 'ExplicitMajority.Central.Bands.mix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.Bands.mix

/--
info: 'ExplicitMajority.Central.permanent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.permanent

/--
info: 'ExplicitMajority.Central.finish_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.finish_bound

/--
info: 'ExplicitMajority.Central.later_of_description' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.later_of_description

/--
info: 'ExplicitMajority.Central.padded_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.padded_count

/--
info: 'ExplicitMajority.Central.rank_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.rank_eval

/--
info: 'ExplicitMajority.Central.wire_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.wire_eval

/--
info: 'ExplicitMajority.Central.delta_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.delta_le

/--
info: 'ExplicitMajority.Central.full_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.full_width

/--
info: 'ExplicitMajority.Central.gap_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.gap_bound

/--
info: 'ExplicitMajority.Central.main_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.main_gap

/--
info: 'ExplicitMajority.Central.aux_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.aux_gap

/--
info: 'ExplicitMajority.Central.single_pile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.single_pile

/--
info: 'ExplicitMajority.Central.shift_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.shift_card

/--
info: 'ExplicitMajority.Central.pile_fine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.pile_fine

/--
info: 'ExplicitMajority.Central.centered_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.centered_eq

/--
info: 'ExplicitMajority.Central.centered_relabel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.centered_relabel

/--
info: 'ExplicitMajority.Central.idle_walk' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.idle_walk

/--
info: 'ExplicitMajority.Central.mixerWalk_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.mixerWalk_eq

/--
info: 'ExplicitMajority.Central.deal_variance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.deal_variance

/--
info: 'ExplicitMajority.Central.value_listOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.value_listOn

/--
info: 'ExplicitMajority.Central.count_append' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.count_append

/--
info: 'ExplicitMajority.Central.count_listOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.count_listOn

/--
info: 'ExplicitMajority.Central.deliver_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.deliver_count

/--
info: 'ExplicitMajority.Central.value_append' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.value_append

/--
info: 'ExplicitMajority.Central.deliver_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.deliver_value

/--
info: 'ExplicitMajority.Central.pile_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.pile_cyclic

/--
info: 'ExplicitMajority.Central.dealt_close' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.dealt_close

/--
info: 'ExplicitMajority.Central.clip_distance' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.clip_distance

/--
info: 'ExplicitMajority.Central.clip_close' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.clip_close

/--
info: 'ExplicitMajority.Central.second_close' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.second_close

/--
info: 'ExplicitMajority.Central.marks_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.marks_low

/--
info: 'ExplicitMajority.Central.marks_high' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.marks_high

/--
info: 'ExplicitMajority.Central.pile_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.pile_total

/--
info: 'ExplicitMajority.Central.interval_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.interval_card

/--
info: 'ExplicitMajority.Central.pile_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.pile_mass

/--
info: 'ExplicitMajority.Central.pile_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.pile_signed

/--
info: 'ExplicitMajority.Central.nodeGate_mark' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.nodeGate_mark

/--
info: 'ExplicitMajority.Central.mergeSize_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.mergeSize_le

/--
info: 'ExplicitMajority.Central.emits_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.emits_count

/--
info: 'ExplicitMajority.Central.emits_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.emits_length

/--
info: 'ExplicitMajority.Central.overflow_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.overflow_length

/--
info: 'ExplicitMajority.Central.overflow_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.overflow_count

/--
info: 'ExplicitMajority.Central.nodeGate_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.nodeGate_price

/--
info: 'ExplicitMajority.Central.emits_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.emits_price

/--
info: 'ExplicitMajority.Central.overflow_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.overflow_bound

/--
info: 'ExplicitMajority.Central.piece_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.piece_eq

/--
info: 'ExplicitMajority.Central.piece_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.piece_bound

/--
info: 'ExplicitMajority.Central.cyclic_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.cyclic_eq

/--
info: 'ExplicitMajority.Central.cyclic_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.cyclic_anti

/--
info: 'ExplicitMajority.Central.cyclic_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.cyclic_sum

/--
info: 'ExplicitMajority.Central.cyclic_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.cyclic_distance

/--
info: 'ExplicitMajority.Central.count_finish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.count_finish

/--
info: 'ExplicitMajority.Central.atPass_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.atPass_count

/--
info: 'ExplicitMajority.Central.finish_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.finish_count

/--
info: 'ExplicitMajority.Central.finish_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.finish_signed

/--
info: 'ExplicitMajority.Central.return_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.return_one

/--
info: 'ExplicitMajority.Central.forward_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.forward_le

/--
info: 'ExplicitMajority.Central.factor_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.factor_le

/--
info: 'ExplicitMajority.Central.first_variance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.first_variance

/--
info: 'ExplicitMajority.Central.empty_pile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.empty_pile

/--
info: 'ExplicitMajority.Central.high_position' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.high_position

/--
info: 'ExplicitMajority.Central.at_position' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.at_position

/--
info: 'ExplicitMajority.Central.packed_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.packed_count

/--
info: 'ExplicitMajority.Central.interleave_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.interleave_signed

/--
info: 'ExplicitMajority.Central.interleave_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.interleave_cost

/--
info: 'ExplicitMajority.Central.joint_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.joint_valid

/--
info: 'ExplicitMajority.Central.joint_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.joint_mixed

/--
info: 'ExplicitMajority.Central.endpoint_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.endpoint_le

/--
info: 'ExplicitMajority.Central.joint_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.joint_charge

/--
info: 'ExplicitMajority.Central.across' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.across

/--
info: 'ExplicitMajority.Central.perturb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.perturb

/--
info: 'ExplicitMajority.Central.replacement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.replacement

/--
info: 'ExplicitMajority.Central.read_join' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.read_join

/--
info: 'ExplicitMajority.Central.first_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.first_read

/--
info: 'ExplicitMajority.Central.network_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.network_read

/--
info: 'ExplicitMajority.Central.pooled_network' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.pooled_network

/--
info: 'ExplicitMajority.Central.duplicate_length' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.duplicate_length

/--
info: 'ExplicitMajority.Central.duplicate_value' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.duplicate_value

/--
info: 'ExplicitMajority.Central.pack_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.pack_signed

/--
info: 'ExplicitMajority.Central.pack_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.pack_cost

/--
info: 'ExplicitMajority.Central.round_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.round_signed

/--
info: 'ExplicitMajority.Central.ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.ends

/--
info: 'ExplicitMajority.Central.marks_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.marks_ends

/--
info: 'ExplicitMajority.Central.parallel_pile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.parallel_pile

/--
info: 'ExplicitMajority.Central.rowPair_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.rowPair_total

/--
info: 'ExplicitMajority.Central.exact_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.exact_fit

/--
info: 'ExplicitMajority.Central.within' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.within

/--
info: 'ExplicitMajority.Central.from_lanes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.from_lanes

/--
info: 'ExplicitMajority.Central.pair_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.pair_bound

/--
info: 'ExplicitMajority.Central.padded_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.padded_price

/--
info: 'ExplicitMajority.Central.rank_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.rank_bound

/--
info: 'ExplicitMajority.Central.wire_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.wire_bound

/--
info: 'ExplicitMajority.Central.delivery_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.delivery_bound

/--
info: 'ExplicitMajority.Central.sources_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.sources_mix

/--
info: 'ExplicitMajority.Central.sum_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.sum_columns

/--
info: 'ExplicitMajority.Central.sources_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.sources_charge

/--
info: 'ExplicitMajority.Central.rejoin_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.rejoin_fits

/--
info: 'ExplicitMajority.Central.trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.trace_eq

/--
info: 'ExplicitMajority.Central.second_main' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.second_main

/--
info: 'ExplicitMajority.Central.second_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.second_aux

/--
info: 'ExplicitMajority.Central.second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.second

/--
info: 'ExplicitMajority.Central.runLen_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.runLen_eq

/--
info: 'ExplicitMajority.Central.runLen_dist' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.runLen_dist

/--
info: 'ExplicitMajority.Central.pair_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.pair_dist

/--
info: 'ExplicitMajority.Central.mixed_spread' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.mixed_spread

/--
info: 'ExplicitMajority.Central.cyclic_spread' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.cyclic_spread

/--
info: 'ExplicitMajority.Central.spread_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.spread_add

/--
info: 'ExplicitMajority.Central.no_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.no_tail

/--
info: 'ExplicitMajority.Central.tails' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.tails

/--
info: 'ExplicitMajority.Central.excessRanks_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.excessRanks_count

/--
info: 'ExplicitMajority.Central.output_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.output_count

/--
info: 'ExplicitMajority.Central.strip_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.strip_le

/--
info: 'ExplicitMajority.Central.second_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.second_cut

/--
info: 'ExplicitMajority.Central.third_main' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.third_main

/--
info: 'ExplicitMajority.Central.rounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.rounded

/--
info: 'ExplicitMajority.Central.reference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.reference

/--
info: 'ExplicitMajority.Central.gap_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.gap_nine

/--
info: 'ExplicitMajority.Central.six_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.six_le

/--
info: 'ExplicitMajority.Central.main_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.main_le

/--
info: 'ExplicitMajority.Central.third_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.third_fits

/--
info: 'ExplicitMajority.Central.unsplit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.unsplit

/--
info: 'ExplicitMajority.Central.odd_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.odd_empty

/--
info: 'ExplicitMajority.Central.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.extend

/--
info: 'ExplicitMajority.Central.verified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.verified

/--
info: 'ExplicitMajority.Central.initial_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.initial_signed

/-! ## Ordinary sources through pass four -/

/--
info: 'ExplicitMajority.Central.gap_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.gap_constant

/--
info: 'ExplicitMajority.Central.depth_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.depth_le

/--
info: 'ExplicitMajority.Central.before_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.before_contraction

/--
info: 'ExplicitMajority.Central.initial_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.initial_bound

/--
info: 'ExplicitMajority.Central.return_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.return_le

/--
info: 'ExplicitMajority.Central.three_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.three_width

/--
info: 'ExplicitMajority.Central.fourth_main' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.fourth_main

/--
info: 'ExplicitMajority.Central.fourth_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.fourth_aux

/--
info: 'ExplicitMajority.Central.outgoing_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.outgoing_prefixes

/--
info: 'ExplicitMajority.Central.waiting_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.waiting_prefixes

/--
info: 'ExplicitMajority.Central.fourth_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.fourth_gap

/--
info: 'ExplicitMajority.Central.aux_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.aux_le

/--
info: 'ExplicitMajority.Central.extend_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.extend_four

/--
info: 'ExplicitMajority.Central.distance_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.distance_add

/--
info: 'ExplicitMajority.Central.shuffle_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.shuffle_mono

/--
info: 'ExplicitMajority.Central.nonexpansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.nonexpansion

/--
info: 'ExplicitMajority.Central.interval_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.interval_eq

/--
info: 'ExplicitMajority.Central.interval_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.interval_distance

/--
info: 'ExplicitMajority.Central.above' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.above

/--
info: 'ExplicitMajority.Central.reset_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.reset_rows

/--
info: 'ExplicitMajority.Central.ordinary_pile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.ordinary_pile

/--
info: 'ExplicitMajority.Central.stripLen_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.stripLen_dist

/--
info: 'ExplicitMajority.Central.two_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.two_fit

/--
info: 'ExplicitMajority.Central.one_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.one_fit

/--
info: 'ExplicitMajority.Central.prefixes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.prefixes

/--
info: 'ExplicitMajority.Central.zero_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.zero_prefixes

/--
info: 'ExplicitMajority.Central.Prefixes.close' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.Prefixes.close

/--
info: 'ExplicitMajority.Central.Prefixes.spread' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.Prefixes.spread

/--
info: 'ExplicitMajority.Central.two_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.two_valid

/--
info: 'ExplicitMajority.Central.two_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.two_mix

/--
info: 'ExplicitMajority.Central.two_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.two_charge

/--
info: 'ExplicitMajority.Central.end_dist' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.end_dist

/--
info: 'ExplicitMajority.Central.row_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.row_distance

/--
info: 'ExplicitMajority.Central.rejoin_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.rejoin_distance

/--
info: 'ExplicitMajority.Central.third_close' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.third_close

/--
info: 'ExplicitMajority.Central.boost_room' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.boost_room

/--
info: 'ExplicitMajority.Central.separation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.separation

/--
info: 'ExplicitMajority.Central.cap_before_wait' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.cap_before_wait

/--
info: 'ExplicitMajority.Central.no_companion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.no_companion

/--
info: 'ExplicitMajority.Central.waiting_main_only' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ExplicitMajority.Central.waiting_main_only

/-!
## Executable examples

The two spectral examples are checked in the kernel. The regression tests
exercise pooling, paired cancellation, overflow, delayed routing and padding.
Printer cases include
a shared child, the empty table and small copy constructions. These tests are independent of the proof declarations above.
-/
namespace ExplicitMajority.Tests

open Printer Printer.Unfold Global

private def run : ℕ → Cfg → Option Cfg
  | 0, s => if s.l.isNone then some s else none
  | k+1, s => match Turing.TM2.step code s with
    | none => some s
    | some u => run k u

private def printed {n : ℕ} (c : Circuit n) (expected : List Bool) : Bool :=
  let w := c.compile
  let fuel := 24*(w.length+1)*(c.tree 0).size + w.length+2
  match run fuel (machine.start .tape w) with
  | none => false
  | some s => s.l.isNone && s.var.isNone && s.stk .tape == [] && s.stk .trail == [] &&
      s.stk .counter == [] && s.stk .result == expected

private def repeated : Circuit 2 :=
  [.gate true 0 0, .gate false 0 1, .input 0, .input 1]

private def expected : Formula (Fin 2) := .or (.and (.var 0) (.var 1)) (.and (.var 0) (.var 1))

private def checkCopy (n p : ℕ) (hp : 1 ≤ p) : Bool :=
  let K := copyConstruction ⟨2, 1, p, by decide, le_rfl, hp⟩
  (List.finRange n).all fun j =>
    printed (K.circuit n j) (output K.build ⟨n,j⟩)

private def cyclic (w : ℕ) [NeZero w] : Reader.Graph w :=
  fun i => Equiv.addRight (Fin.ofNat w i.val)

example : Mixer.Spectral (cyclic 4) := Mixer.certify_sound _ (by decide +kernel)
example : ¬Mixer.Spectral (fun _ => Equiv.refl (Fin 2)) := by
  rw [← Mixer.certify_iff]
  decide +kernel

#guard printed repeated (encodeTree expected)
#guard printed (n := 0) [] (encodeTree (n := 0) (.const false))
#guard checkCopy 1 1 (by decide)
#guard checkCopy 2 1 (by decide)
#guard checkCopy 3 3 (by decide)

end ExplicitMajority.Tests

namespace ExplicitMajority.Tests

private def noShuffle (r : ℕ) (_ : ℕ) := Equiv.refl (Fin r)

private def partialBand : Pool.Shape 4 :=
  ⟨1,2,2,3,false,by decide,by decide,by decide,.inl rfl⟩

private def dealt : List (List ℕ) :=
  List.ofFn fun k => List.ofFn (partialBand.shuffle (noShuffle 4) 0
    (fun j i => 3*j.val + i.val + 1) k)

#guard dealt == [[1,3],[2,0],[4,6],[5,0]]

private def reversedBand : Pool.Shape 4 := { partialBand with reverse := true }

private def reversed : List (List ℕ) :=
  List.ofFn fun k => List.ofFn (reversedBand.shuffle (noShuffle 4) 0
    (fun j i => 3*j.val + i.val + 1) k)

#guard reversed == [[3,1],[2,0],[6,4],[5,0]]

private def flipAlternate (i : ℕ) : Equiv.Perm (Fin 4) :=
  if i % 2 = 0 then Equiv.refl _ else Fin.revPerm

private def splitLanes : List (List ℕ) :=
  List.ofFn fun k => List.ofFn fun e : Fin 2 =>
    partialBand.lane flipAlternate 0 (fun j i => 3*j.val+i.val+1) k e ⟨0,by decide⟩

#guard splitLanes == [[1,0],[2,6],[4,0],[5,3]]

private def mixedLengths := partialBand.lengthAt (fun j => 3-j.val)

#guard List.ofFn (Pool.fine flipAlternate 2 mixedLengths) == [1,0,1,0,1,0,1,1]
#guard List.ofFn (Pool.count
  (fun _ : Fin 1 => ⟨partialBand,fun _ j => 3-j.val,fun _ _ => Nat.sub_le _ _⟩)
  flipAlternate) == [1,1,1,2]

private def tinyGate (hi lo : Bool) : List Bool :=
  let G : Pool.Graphs := fun _ _ => Equiv.refl _
  let y := fun w : Fin (Round.size 0 1 0) => if w.val = 0 then hi else lo
  List.ofFn fun i => (Pool.gate G (Pool.start 0 1 false) (Pool.start 0 1 true)
    (fun _ => 1) 1 0 i).eval y

#guard tinyGate false false == [false,false]
#guard tinyGate true false == [true,false]
#guard tinyGate true true == [true,true]

end ExplicitMajority.Tests

namespace ExplicitMajority.Tests

open Central

private def alternate : Edge 1 2 :=
  fun _ _ _ q => ⟨q%2, Nat.mod_lt _ (by decide)⟩

-- The first three marks of the main low list cancel against the companion.
#guard List.ofFn (pile alternate 0 3 (fun _ => 5) (fun _ => -3) false) == [0,0]
#guard List.ofFn (pile alternate 3 4 (fun _ => 5) (fun _ => -3) false) == [0,1]
#guard List.ofFn (pile alternate 4 8 (fun _ => 5) (fun _ => -3) false) == [1,0]
#guard List.ofFn (pile alternate 0 8 (fun _ => -5) (fun _ => 3) true) == [1,1]

private def paired : Lists (Fin 2) 1 :=
  fun aux h _ => if aux then (if h then [.var 1] else []) else
    (if h then [] else [.var 0])

private def pairBits (x y : Bool) :=
  [false,true].map fun h => (wire (fun _ => 1) paired 1 1 false h 0 0).eval ![x,y]

#guard pairBits false false == [false,false]
#guard pairBits true false == [false,true]
#guard pairBits false true == [false,true]
#guard pairBits true true == [true,true]

private def comparatorCounts (x y : Bool) (h : Bool) :=
  let z := ![x,y]
  let B := deliver (fun _ => 1) paired 1 1 alternate 0 1 h
  List.ofFn fun k => count z h (B k)

#guard comparatorCounts true false false == [0,0]
#guard comparatorCounts true false true == [0,0]
#guard comparatorCounts true true false == [1,0]
#guard comparatorCounts false false true == [1,0]

private def spill (h x y : Bool) :=
  (overflow (fun _ => 1) h 1 [.var 0,.var 1]).map (Formula.eval ![x,y])

#guard spill false true false == [false]
#guard spill false true true == [true]
#guard spill true false true == [true]
#guard spill true false false == [false]
#guard (overflow (fun _ : Fin 1 => 1) false 4 [.var 0,.var 0]).isEmpty

-- The two lanes have opposite surviving signs. Three waiting ranks
-- add two low marks to the first lane and two high marks to the second.
private def joined (h : Bool) :=
  List.ofFn (rejoin (r := 1) (fun _ => Equiv.refl _) 1 3 6 ![5,-4] ![-3,1] (fun _ => 3) h)
#guard joined false == [4,1]
#guard joined true == [1,5]

private def paddedPair (x : Bool) :=
  List.ofFn fun j : Fin 3 => List.ofFn fun e : Fin 2 =>
    (pick (fun _ => duplicate 2 [.var 0]) j e).eval ![x]

#guard paddedPair false == [[false,false],[false,false],[true,false]]
#guard paddedPair true == [[true,true],[true,true],[true,false]]

end ExplicitMajority.Tests

namespace ExplicitMajority.Tests

open Central

private def alternatingRows (q : ℕ) : Equiv.Perm (Fin 2) :=
  if q % 2 = 0 then Equiv.refl _ else Fin.revPerm

-- The companion stops at rank three. Row numbering restarts at
-- rank four, the first waiting rank.
private def waitExample (h : Bool) :=
  List.ofFn (pile (parallel 1 (fun q => alternatingRows (q-3))) 3 6 ![6,-4] ![-3,3] h)

#guard waitExample false == [2,1]
#guard waitExample true == [0,1]
#guard waitExample false == List.ofFn (shuffle alternatingRows ![3,0])
#guard waitExample true == List.ofFn (shuffle alternatingRows ![0,1])

-- Two distinct prefix profiles can have identical mixed counts.
#guard distance ![2,0] ![0,2] == 4
#guard distance (shuffle alternatingRows ![2,0]) (shuffle alternatingRows ![0,2]) == 0

end ExplicitMajority.Tests
