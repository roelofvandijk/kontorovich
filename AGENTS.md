# Kontorovich

Each paper has one folder and Lean namespace under `Kontorovich/<PaperName>/`.
Use a distinctive short title in PascalCase. Keep the paper's Lean modules,
plan.md and math_deviations.md together. Read both and the live consumer.

Expose each paper through `Kontorovich/<PaperName>.lean`. Import that module
from Kontorovich.lean and add the title, arXiv identifier, build target and
links to the root README.md. Papers share one Lake project and manifest.
Use direct provider imports across papers to avoid cycles.

## Mathematics

- Formalize the published proofs and cited inputs directly. Do not use the
  prove-math skill for this work. Give workers the source reference and Lean
  consumer. Record justified departures in math_deviations.md and the blueprint.
- Keep file-local helpers private. Export the packing result through the paper
  entry point and the complete development through its All module.

- Preserve the target, quantifiers, labels, signs, multiplicities and uniformity.
  Distinguish the paper's original statement from its formal model and record
  any remaining equivalence, effectivity or specialization obligations.
- Check every citation against its hypotheses. Treat suggested repairs as open
  until proved. Work on the actual obstruction independently of perceived difficulty.
- Keep definitions, arguments, counterexamples and exact remaining obligations in
  the owning Lean file. Reuse an existing producer before adding another statement.
  Give each open result one named theorem with a proof sketch and an explicit
  `sorry`. For each external input, explain the source, hypotheses, precise
  specialization, and candidate Lean providers beside the declaration.
  Identify any unproved conversion or axiom in a candidate.
  Never add axioms or hide missing mathematics in definitions.
- Maintain two Markdown documents. Update individual rows in place.
  No dates, journals, activity reports or duplicate summaries.
  - plan.md tracks formalization progress. Give checked declarations, open
    obligations, direct and inherited admissions, external assumptions and
    the next proof. Distinguish candidates for reuse from actual dependencies.
  - math_deviations.md is the mathematical changes sheet for publication. Organize by
    paper reference. Give the change, why it is needed and the consequence.
    Separate proposed repairs from changes used. Omit development history.
  - Keep the standalone reader in docs/index.html aligned with the Lean sources and math_deviations.md.
- Use the catalogs. Lugo and Lean LSP are optional. Never use Lean diagnostics.
  Write new theorem statements as temporary stubs. Send proof bodies to
  the Lugo MCP for checking and writing. Batch repairs. Avoid repeated
  Lake builds. Emit only necessary provider artifacts in a shared Lake
  environment and verify the consumers once per integrated batch.

## Build and workspace

- Use the pinned Lean 4.36.0 manifest. Check providers in .lake/packages.
  Main-branch catalogs may describe declarations absent from the pinned release.
  Inspect PaperLib megatheorem dependencies. Import precise modules.
- Check changed files with `lake env lean <file>` after building their providers.
  Check affected consumers with `lake build Kontorovich`. Report inherited
  admissions separately. Never use `native_decide` or `#print axioms`.
- Edit canonical files directly. Use _scratch/ only for a necessary transient
  computation or reusable local index. Avoid duplicate trees, running journals
  and generated reports. Keep command output inline unless a long job needs a log.
- Preserve concurrent work. No destructive Git, broad rg, or Python file edits.
  Bound lookups by subject and path. Do not edit dependencies in .lake/packages.
