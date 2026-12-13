$( Coordinate certificates for the diagonals after tripling all the
   coordinates of the five points.  These are scalar equalities and
   inequalities.  They do not assert an interval membership. $)

${
  ppflatcancel.1 $e |- A e. CC $.
  ppflatcancel.2 $e |- B e. CC $.
  $( Equal weights cancel a pair of opposite coordinates. $)
  ppflatcancel $p |- ( ( A x. B ) + ( A x. -u B ) ) = 0 $=
    cA cB cmul co cA cB cneg cmul co caddc co
    cA cB cmul co cA cB cmul co cneg caddc co cc0
    cA cB cneg cmul co cA cB cmul co cneg cA cB cmul co caddc
    cA cB ppflatcancel.1 ppflatcancel.2 mulneg2i oveq2i
    cA cB cmul co cA cB ppflatcancel.1 ppflatcancel.2 mulcli
    negidi eqtri $.
$}

$( The positive coordinate followed by the negative coordinate. $)
ppflatmidpn $p |- ( ( ( 1 / 2 ) x. 2 ) + ( ( 1 / 2 ) x. -u 2 ) ) = 0 $=
  c1 c2 cdiv co c2 halfcn 2cn ppflatcancel $.

$( The negative coordinate followed by the positive coordinate. $)
ppflatmidnp $p |- ( ( ( 1 / 2 ) x. -u 2 ) + ( ( 1 / 2 ) x. 2 ) ) = 0 $=
  c1 c2 cdiv co c2 cmul co c1 c2 cdiv co c2 cneg cmul co cc0
  c1 c2 cdiv co c2 halfcn 2cn mulcli
  c1 c2 cdiv co c2 cneg halfcn c2 2cn negcli mulcli
  ppflatmidpn addcomli $.

$( Distinguish a corner from the centre by its negative coordinate. $)
ppflatneg2ne0 $p |- -u 2 =/= 0 $=
  c2 2cn 2ne0 negne0i $.

$( Distinguish the centre from a corner by a positive coordinate. $)
ppflat0ne2 $p |- 0 =/= 2 $=
  0ne2 $.

$( The two midpoint weights form a convex combination. $)
ppflathalf $p |- ( 0 <_ ( 1 / 2 ) /\ 0 <_ ( 1 / 2 ) /\
    ( ( 1 / 2 ) + ( 1 / 2 ) ) = 1 ) $=
  cc0 c1 c2 cdiv co cle wbr cc0 c1 c2 cdiv co cle wbr
  c1 c2 cdiv co c1 c2 cdiv co caddc co c1 wceq
  halfge0 halfge0
  c1 cc wcel c1 c2 cdiv co c1 c2 cdiv co caddc co c1 wceq
  ax-1cn c1 2halves ax-mp 3pm3.2i $.
