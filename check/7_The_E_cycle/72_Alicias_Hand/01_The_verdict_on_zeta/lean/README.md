# lean

The Lean checks of the verdict on zeta, run from proof/ by the steps of lean.json.

- [`CalendarAgreement.lean`](CalendarAgreement.lean): Lean compiles CalendarAgreement.lean; its printed axioms must match the log
- [`ContactCodes.lean`](ContactCodes.lean): Prints the calendar codes of four requests at step 73.
- [`NamedCentreVerdict.lean`](NamedCentreVerdict.lean): Lean compiles NamedCentreVerdict.lean; its printed axioms must match the log
- [`Prefix26i.lean`](Prefix26i.lean): Lean reads the prefix of the visits 0 to 31 of the closed verdict by the decoder of the active file, and the three larger visits (Prefix26i.lean); its output must match the deposited one
- [`TraversalWitnesses.lean`](TraversalWitnesses.lean): Emits the decoded requests at indices 0–255 and three probes encoded from known requests.
- [`VerdictAgreement.lean`](VerdictAgreement.lean): Lean compiles VerdictAgreement.lean; its printed axioms must match the log
- [`ZeroVerdictAgreement.lean`](ZeroVerdictAgreement.lean): Lean compiles ZeroVerdictAgreement.lean; its printed axioms must match the log
