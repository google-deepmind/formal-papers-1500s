# La Nova Scientia, Libro Primo

> This formalization is of the specific edition of the work recorded in [`formalization.yaml`](formalization.yaml). Other editions, translations, or subsequent revisions may differ. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of `tartaglia-nova-scientia-1537` (Niccolò Tartaglia).

## Source & Attribution

- **Source:** Niccolò Tartaglia, *La Nova Scientia*, Libro Primo (Stephano da Sabio, Venice, 1537; 1558 edition transcription) — <https://it.wikisource.org/wiki/La_Nova_Scientia/Libro_primo>
- **License:** `LicenseRef-PublicDomain` (public domain worldwide; Lean 4 formalization licensed under Apache-2.0)

## Main Results

- `Papers.tartaglia_nova_scientia_1537.TartagliaSystem.proposition_I`
- `Papers.tartaglia_nova_scientia_1537.TartagliaSystem.proposition_I_cor_1`
- `Papers.tartaglia_nova_scientia_1537.TartagliaSystem.proposition_I_cor_2`
- `Papers.tartaglia_nova_scientia_1537.TartagliaSystem.proposition_II`
- `Papers.tartaglia_nova_scientia_1537.TartagliaSystem.proposition_II_part2_euclid`
- `Papers.tartaglia_nova_scientia_1537.TartagliaSystem.proposition_III`
- `Papers.tartaglia_nova_scientia_1537.TartagliaSystem.proposition_III_cor_1`
- `Papers.tartaglia_nova_scientia_1537.TartagliaSystem.proposition_III_cor_2`
- `Papers.tartaglia_nova_scientia_1537.TartagliaSystem.proposition_IV`
- `Papers.tartaglia_nova_scientia_1537.TartagliaSystem.proposition_V`
- `Papers.tartaglia_nova_scientia_1537.TartagliaSystem.proposition_VI`
- `Papers.tartaglia_nova_scientia_1537.exists_nontrivial_tartagliaSystem`

## Formalization Notes

- **Source text**: Niccolò Tartaglia, *La Nova Scientia*, Libro Primo (first published Venice, 1537; source transcription from the 1558 edition via Wikisource, public domain). Original Italian terminology and labels (`Diffinitione I–XIIII`, `Suppositione I–V`, `Comune sententie I–IV`, `Propositione I–VI`, `Correlario I–II`) are formalized into English Lean identifiers and docstrings.
- **Axiomatic structure and concrete model**: `TartagliaSystem` packages Definitions I–XIIII, Suppositions I–V, and Common Notions I–IV (with similarity and motion-type relations stored as `Set`-valued fields and exposed via propositional predicates `simBody`, `simRes`, `simPower`, `isNaturalOn`, `isViolentOn`). Consistency and non-vacuity of the full axiomatic system are established by constructing a real-valued constant-acceleration model (`kinematicModel`) in `exists_nontrivial_tartagliaSystem`.
- **Prose commentary**: The scholium following `Propositione I` (discussing damped oscillation through a diametral tunnel piercing the Earth) is informal physical commentary rather than a numbered proposition and is noted in the docstring of `TartagliaSystem.proposition_I`.
- **Axioms**: Formalized in Lean 4 (`v4.36.0`) under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.
