$( The marked points in the Euclidean model use two-entry coordinate
   functions.  The signs of the coordinates follow equation (1.1). $)

${
  ppflatpt.1 $e |- A e. RR $.
  ppflatpt.2 $e |- B e. RR $.
  $( Construct a point in the carrier from two real coordinates. $)
  ppflatpt $p |- { <. 1 , A >. , <. 2 , B >. } e.
      ( Base ` ( EEG ` 2 ) ) $=
    c1 cA cop c2 cB cop cpr c2 cee cfv c2 ceeng cfv cbs cfv
    c1 cA cop c2 cB cop cpr c2 cee cfv wcel
    c1 c2 cfz co cr c1 cA cop c2 cB cop cpr wf
    cA cB ppflatpt.1 ppflatpt.2 axlowdimlem4
    c2 cn wcel
    c1 cA cop c2 cB cop cpr c2 cee cfv wcel
    c1 c2 cfz co cr c1 cA cop c2 cB cop cpr wf wb
    2nn c1 cA cop c2 cB cop cpr c2 elee ax-mp mpbir
    ppflatbase eleqtri $.
$}

$( The positive and negative signed coordinates are real. $)
ppflatpos $p |- ( 2 / 3 ) e. RR $=
  c2 c3 2re 3re 3ne0 redivcli $.

$( Negative coordinate. $)
ppflatneg $p |- -u ( 2 / 3 ) e. RR $=
  c2 c3 cdiv co ppflatpos renegcli $.

$( The first corner x. $)
ppflatx $p |- { <. 1 , -u ( 2 / 3 ) >. , <. 2 , -u ( 2 / 3 ) >. }
    e. ( Base ` ( EEG ` 2 ) ) $=
  c2 c3 cdiv co cneg c2 c3 cdiv co cneg ppflatneg ppflatneg ppflatpt $.

$( The adjacent corner y. $)
ppflaty $p |- { <. 1 , ( 2 / 3 ) >. , <. 2 , -u ( 2 / 3 ) >. }
    e. ( Base ` ( EEG ` 2 ) ) $=
  c2 c3 cdiv co c2 c3 cdiv co cneg ppflatpos ppflatneg ppflatpt $.

$( The adjacent corner z. $)
ppflatz $p |- { <. 1 , -u ( 2 / 3 ) >. , <. 2 , ( 2 / 3 ) >. }
    e. ( Base ` ( EEG ` 2 ) ) $=
  c2 c3 cdiv co cneg c2 c3 cdiv co ppflatneg ppflatpos ppflatpt $.

$( The centre u. $)
ppflatu $p |- { <. 1 , 0 >. , <. 2 , 0 >. }
    e. ( Base ` ( EEG ` 2 ) ) $=
  cc0 cc0 0re 0re ppflatpt $.

$( The opposite corner v. $)
ppflatv $p |- { <. 1 , ( 2 / 3 ) >. , <. 2 , ( 2 / 3 ) >. }
    e. ( Base ` ( EEG ` 2 ) ) $=
  c2 c3 cdiv co c2 c3 cdiv co ppflatpos ppflatpos ppflatpt $.
