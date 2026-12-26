# Verification status of the 37-target revision

The 30 original compared results are preserved. Seven additional comparisons expose the precise bivariate specialization, both exact amplitude and uniform ray-error statements, and both joint directional root-exhaustion theorems.

All 162 modules in the integrated Solution import closure passed kernel elaboration under Lean 4.36.0-rc2 with the pinned dependency manifest. This includes 123 freshly checked exact modules and 39 previously checked modules whose source and entire dependency closure were identical. Each corresponding source and compiler-log SHA-256 was rechecked. The standalone Challenge also elaborated without importing the Solution or its proof modules.

All 37 Solution targets depend exclusively on the standard Lean axioms propext, Classical.choice and Quot.sound. An independent comparison copied the Challenge into a separate namespace and checked all 49 aligned definition types and bodies and all 37 aligned theorem types by Lean definitional equality. The only placeholders are the 37 intentional theorem placeholders in the independent Challenge and its comparison copy; none is a proof premise of the Solution. A pre-existing deprecated import warning in the Challenge is nonfatal.

The accompanying files record the exact local checks:
- FINAL37-MODULE-CHECKS.txt: source and successful compiler-log hashes for all 162 Solution modules.
- Final37AxiomAudit.log.txt: actual 37-target axiom output.
- Final37TypeComparison.txt: actual 49 definition and 37 theorem equality confirmations.
- Final37TypeComparator.lean.txt: the local comparison source, retained as text rather than as a Solution module.
- FINAL37-LOCAL-CHECKS.json: exact key source and raw-log hashes, toolchain, and status.
- COMPLETE-FIDELITY-CROSSWALK.md: published statement coverage and scope.
- PUBLISHED-F-EXACT.md: exactness of the integer discriminant exponent in the relevant products.

The ordinary Palomar preflight has not yet been performed for this revision. The existing registration is unchanged, and no new submission or registry outcome is claimed. This local evidence is additional to the preserved 30-target original release receipt.
