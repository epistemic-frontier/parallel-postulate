$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Mathbox for Epistemic Frontier parallel-postulate
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)

$( Model separation in Tarski geometry.  Mathematical construction by
   Mingli Yuan.  Formal proofs by the Codex proof team.  The project
   documentation records the authorship of the individual modules. $)

$( Specialize the existing Euclidean model to the same coordinate
   dimension as the five-point configuration.  No geometric axioms
   are added. $)

$( Identify the carrier with the Euclidean coordinate space for N = 2. $)
ppflatbase $p |- ( EE ` 2 ) = ( Base ` ( EEG ` 2 ) ) $=
  c2 cn wcel c2 cee cfv c2 ceeng cfv cbs cfv wceq
  2nn c2 eengbas ax-mp $.

$( The Euclidean example satisfies the neutral Tarski axioms. $)
ppflatg $p |- ( EEG ` 2 ) e. TarskiG $=
  c2 cn wcel c2 ceeng cfv cstrkg wcel 2nn c2 eengtrkg ax-mp $.

$( The same example satisfies Tarski's Euclidean axiom. $)
ppflatge $p |- ( EEG ` 2 ) e. TarskiGE $=
  c2 cn wcel c2 ceeng cfv cstrkge wcel 2nn c2 eengtrkge ax-mp $.

$( Pack both assertions for the identical witness. $)
ppflatboth $p |- ( ( EEG ` 2 ) e. TarskiG /\ ( EEG ` 2 ) e. TarskiGE ) $=
  c2 ceeng cfv cstrkg wcel c2 ceeng cfv cstrkge wcel
  ppflatg ppflatge pm3.2i $.

$( Membership form of the common witness. $)
ppflatin $p |- ( EEG ` 2 ) e. ( TarskiG i^i TarskiGE ) $=
  c2 ceeng cfv cstrkg cstrkge cin wcel
  c2 ceeng cfv cstrkg wcel c2 ceeng cfv cstrkge wcel wa
  ppflatboth c2 ceeng cfv cstrkg cstrkge elin mpbir $.

$( The positive side of the model separation. $)
ppflatne $p |- ( TarskiG i^i TarskiGE ) =/= (/) $=
  c2 ceeng cfv cstrkg cstrkge cin ppflatin ne0ii $.
