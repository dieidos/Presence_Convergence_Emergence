/- Check of the axioms of the head statements. Compiling this file prints, for each head, the
axioms it depends on; the expected output is `results/compile_HeadAxioms.log`, where every head
depends on `propext`, `Classical.choice` and `Quot.sound` only: no `sorryAx`, no new axiom.
It imports the two roots of the short check: the path of the 33 anchors and the conclusion.
Usage, from the Lean project folder: lake env lean <path>/CheckHeadAxioms.lean -/
import Proof.«000_RiemannHypothesisPractice»
import Proof.«9_Conclusion».«008_Topimatics»

#print axioms Topimatic.RH_of_pure
#print axioms Topimatic.implicationIII_iff_RH
#print axioms Topimatic.emergence
#print axioms Topimatic.ZetaSpectrum.rh_iff_pure
#print axioms Topimatic.rh_of_translates_density
#print axioms Topimatic.TrudgianWindow.thmQV_theoremV_rs
#print axioms Topimatic.TrudgianWindow.thmQV_theoremQ_rs
#print axioms Topimatic.WindowHyp.window_full_cert
#print axioms Topimatic.PresenceCount.count_free
#print axioms Topimatic.IndexFine.middle_exclusion
#print axioms Topimatic.ProofEntries.reversible
#print axioms Topimatic.ProofEntries.final_link
#print axioms Topimatic.ProofEntries.rh_iff_property
#print axioms Topimatic.TopimaticsFinal.topimatics_iff_heart
#print axioms Topimatic.TopimaticsFinal.heart_iff_RH
#print axioms Topimatic.RiemannHypothesisPractice.rh_of_engine_receipts
#print axioms Topimatic.AliciaVerificationRectangle.receipts_iff_RH_full
#print axioms Topimatic.AliciaVerificationRectangle.receipts_iff_closure_full
#print axioms Topimatic.AliciaVerificationRectangle.rh_of_generic_verifier
#print axioms Topimatic.AliciaVerificationRectangle.rh_of_order_verifier
#print axioms Topimatic.BoxCheck.VerifyBoxesBin
#print axioms Topimatic.BoxCheck.VerifyBoxesDeriv
#print axioms Topimatic.BoxCheck.verifyBoxesBin_sound
#print axioms Topimatic.BoxCheck.verifyBoxesDeriv_sound
#print axioms Topimatic.BoxCheck.rh_of_verified_boxes
#print axioms Topimatic.BoxCheck.simple_of_verified_derivative
#print axioms Topimatic.BoxCheck.jet_value_error_explicit
#print axioms Topimatic.AliciaPrimeJet.sample_of_jet_explicit
#print axioms Topimatic.AliciaPrimeJet.received_from_prime_jet_explicit
#print axioms Topimatic.PublicProver.publicProver_kernel_covers_iff_RH
