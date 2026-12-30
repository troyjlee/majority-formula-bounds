import MajorityLower

/-! The build fails if the proof acquires any additional axioms. -/

/-- info: 'MajorityLower.majority_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MajorityLower.majority_lower_bound

/-- info: 'MajorityLower.and_subadditive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MajorityLower.and_subadditive

/-- info: 'MajorityLower.uniform_moment_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MajorityLower.uniform_moment_lower_bound
