${
  ppcvxlin.a $e |- ( ph -> A e. RR ) $.
  ppcvxlin.b $e |- ( ph -> B e. RR ) $.
  ppcvxlin.c $e |- ( ph -> C e. RR ) $.
  ppcvxlin.d $e |- ( ph -> D e. RR ) $.
  ppcvxlin.s $e |- ( ph -> S e. RR ) $.
  ppcvxlin.t $e |- ( ph -> T e. RR ) $.
  ppcvxlin.s0 $e |- ( ph -> 0 <_ S ) $.
  ppcvxlin.t0 $e |- ( ph -> 0 <_ T ) $.
  ppcvxlin.ac $e |- ( ph -> A <_ C ) $.
  ppcvxlin.bd $e |- ( ph -> B <_ D ) $.
$( A nonnegative linear combination preserves a pair of weak inequalities. $)
  ppcvxlin $p |- ( ph -> ( ( S x. A ) + ( T x. B ) ) <_ ( ( S x. C ) + ( T x.
    D ) ) ) $=
    wph cS cA cmul co cT cB cmul co cS cC cmul co cT cD cmul co wph cS cA
      ppcvxlin.s ppcvxlin.a remulcld wph cT cB ppcvxlin.t ppcvxlin.b remulcld
      wph cS cC ppcvxlin.s ppcvxlin.c remulcld wph cT cD ppcvxlin.t
      ppcvxlin.d remulcld wph cA cC cS ppcvxlin.a ppcvxlin.c ppcvxlin.s
      ppcvxlin.s0 ppcvxlin.ac lemul2ad wph cB cD cT ppcvxlin.b ppcvxlin.d
      ppcvxlin.t ppcvxlin.t0 ppcvxlin.bd lemul2ad le2addd $.
$}

${
  ppcvxadd.a $e |- ( ph -> A e. RR ) $.
  ppcvxadd.b $e |- ( ph -> B e. RR ) $.
  ppcvxadd.c $e |- ( ph -> C e. RR ) $.
  ppcvxadd.d $e |- ( ph -> D e. RR ) $.
  ppcvxadd.s $e |- ( ph -> S e. RR ) $.
  ppcvxadd.t $e |- ( ph -> T e. RR ) $.
$( Expand a weighted sum of sums and regroup by coordinate. $)
  ppcvxadd $p |- ( ph -> ( ( S x. ( A + B ) ) + ( T x. ( C + D ) ) ) = ( ( (
    S x. A ) + ( T x. C ) ) + ( ( S x. B ) + ( T x. D ) ) ) ) $=
    wph cS cA cB caddc co cmul co cT cC cD caddc co cmul co caddc co cS cA
      cmul co cS cB cmul co caddc co cT cC cmul co cT cD cmul co caddc co
      caddc co cS cA cmul co cT cC cmul co caddc co cS cB cmul co cT cD cmul
      co caddc co caddc co wph cS cA cB caddc co cmul co cS cA cmul co cS cB
      cmul co caddc co cT cC cD caddc co cmul co cT cC cmul co cT cD cmul co
      caddc co caddc wph cS cA cB wph cS ppcvxadd.s recnd wph cA ppcvxadd.a
      recnd wph cB ppcvxadd.b recnd adddid wph cT cC cD wph cT ppcvxadd.t
      recnd wph cC ppcvxadd.c recnd wph cD ppcvxadd.d recnd adddid oveq12d
      wph cS cA cmul co cS cB cmul co cT cC cmul co cT cD cmul co wph cS cA
      cmul co wph cS cA ppcvxadd.s ppcvxadd.a remulcld recnd wph cS cB cmul
      co wph cS cB ppcvxadd.s ppcvxadd.b remulcld recnd wph cT cC cmul co wph
      cT cC ppcvxadd.t ppcvxadd.c remulcld recnd wph cT cD cmul co wph cT cD
      ppcvxadd.t ppcvxadd.d remulcld recnd add4d eqtrd $.
$}

${
  ppcvxmul.a $e |- ( ph -> A e. RR ) $.
  ppcvxmul.b $e |- ( ph -> B e. RR ) $.
  ppcvxmul.c $e |- ( ph -> C e. RR ) $.
  ppcvxmul.s $e |- ( ph -> S e. RR ) $.
  ppcvxmul.t $e |- ( ph -> T e. RR ) $.
$( A common right factor passes through the weighted sum. $)
  ppcvxmul $p |- ( ph -> ( ( ( S x. A ) + ( T x. B ) ) x. C ) = ( ( S x. ( A
    x. C ) ) + ( T x. ( B x. C ) ) ) ) $=
    wph cS cA cmul co cT cB cmul co caddc co cC cmul co cS cA cmul co cC cmul
      co cT cB cmul co cC cmul co caddc co cS cA cC cmul co cmul co cT cB cC
      cmul co cmul co caddc co wph cS cA cmul co cT cB cmul co cC wph cS cA
      cmul co wph cS cA ppcvxmul.s ppcvxmul.a remulcld recnd wph cT cB cmul
      co wph cT cB ppcvxmul.t ppcvxmul.b remulcld recnd wph cC ppcvxmul.c
      recnd adddird wph cS cA cmul co cC cmul co cS cA cC cmul co cmul co cT
      cB cmul co cC cmul co cT cB cC cmul co cmul co caddc wph cS cA cC wph
      cS ppcvxmul.s recnd wph cA ppcvxmul.a recnd wph cC ppcvxmul.c recnd
      mulassd wph cT cB cC wph cT ppcvxmul.t recnd wph cB ppcvxmul.b recnd
      wph cC ppcvxmul.c recnd mulassd oveq12d eqtrd $.
$}

${
  ppcvxpol.a $e |- ( ph -> A e. RR ) $.
  ppcvxpol.b $e |- ( ph -> B e. RR ) $.
  ppcvxpol.c $e |- ( ph -> C e. RR ) $.
  ppcvxpol.s $e |- ( ph -> S e. RR ) $.
  ppcvxpol.t $e |- ( ph -> T e. RR ) $.
  ppcvxpol.s0 $e |- ( ph -> 0 <_ S ) $.
  ppcvxpol.t0 $e |- ( ph -> 0 <_ T ) $.
  ppcvxpol.sum $e |- ( ph -> ( S + T ) = 1 ) $.
  ppcvxpol.val $e |- ( ph -> ( ( S x. A ) + ( T x. B ) ) = C ) $.
$( Polarize each endpoint against the weighted mean C. After weighting the two inequalities, cancel one copy of C times C. $)
  ppcvxpol $p |- ( ph -> ( C x. C ) <_ ( ( S x. ( A x. A ) ) + ( T x. ( B x.
    B ) ) ) ) $=
    wph cC cC cmul co cS cA cA cmul co cmul co cT cB cB cmul co cmul co caddc
      co cle wbr cC cC cmul co cC cC cmul co caddc co cS cA cA cmul co cmul
      co cT cB cB cmul co cmul co caddc co cC cC cmul co caddc co cle wbr wph
      cC cC cmul co cC cC cmul co caddc co cS cA cA cmul co cC cC cmul co
      caddc co cmul co cT cB cB cmul co cC cC cmul co caddc co cmul co caddc
      co cS cA cA cmul co cmul co cT cB cB cmul co cmul co caddc co cC cC
      cmul co caddc co cle wph cS cA cC cmul co cA cC cmul co caddc co cmul
      co cT cB cC cmul co cB cC cmul co caddc co cmul co caddc co cC cC cmul
      co cC cC cmul co caddc co cS cA cA cmul co cC cC cmul co caddc co cmul
      co cT cB cB cmul co cC cC cmul co caddc co cmul co caddc co cle wph cS
      cA cC cmul co cA cC cmul co caddc co cmul co cT cB cC cmul co cB cC
      cmul co caddc co cmul co caddc co cS cA cC cmul co cmul co cT cB cC
      cmul co cmul co caddc co cS cA cC cmul co cmul co cT cB cC cmul co cmul
      co caddc co caddc co cC cC cmul co cC cC cmul co caddc co wph cA cC
      cmul co cA cC cmul co cB cC cmul co cB cC cmul co cS cT wph cA cC
      ppcvxpol.a ppcvxpol.c remulcld wph cA cC ppcvxpol.a ppcvxpol.c remulcld
      wph cB cC ppcvxpol.b ppcvxpol.c remulcld wph cB cC ppcvxpol.b
      ppcvxpol.c remulcld ppcvxpol.s ppcvxpol.t ppcvxadd wph cS cA cC cmul co
      cmul co cT cB cC cmul co cmul co caddc co cC cC cmul co cS cA cC cmul
      co cmul co cT cB cC cmul co cmul co caddc co cC cC cmul co caddc wph cS
      cA cmul co cT cB cmul co caddc co cC cmul co cS cA cC cmul co cmul co
      cT cB cC cmul co cmul co caddc co cC cC cmul co wph cA cB cC cS cT
      ppcvxpol.a ppcvxpol.b ppcvxpol.c ppcvxpol.s ppcvxpol.t ppcvxmul wph cS
      cA cmul co cT cB cmul co caddc co cC cC cmul ppcvxpol.val oveq1d eqtr3d
      wph cS cA cmul co cT cB cmul co caddc co cC cmul co cS cA cC cmul co
      cmul co cT cB cC cmul co cmul co caddc co cC cC cmul co wph cA cB cC cS
      cT ppcvxpol.a ppcvxpol.b ppcvxpol.c ppcvxpol.s ppcvxpol.t ppcvxmul wph
      cS cA cmul co cT cB cmul co caddc co cC cC cmul ppcvxpol.val oveq1d
      eqtr3d oveq12d eqtrd wph cA cC cmul co cA cC cmul co caddc co cB cC
      cmul co cB cC cmul co caddc co cA cA cmul co cC cC cmul co caddc co cB
      cB cmul co cC cC cmul co caddc co cS cT wph cA cC cmul co cA cC cmul co
      wph cA cC ppcvxpol.a ppcvxpol.c remulcld wph cA cC ppcvxpol.a
      ppcvxpol.c remulcld readdcld wph cB cC cmul co cB cC cmul co wph cB cC
      ppcvxpol.b ppcvxpol.c remulcld wph cB cC ppcvxpol.b ppcvxpol.c remulcld
      readdcld wph cA cA cmul co cC cC cmul co wph cA cA ppcvxpol.a
      ppcvxpol.a remulcld wph cC cC ppcvxpol.c ppcvxpol.c remulcld readdcld
      wph cB cB cmul co cC cC cmul co wph cB cB ppcvxpol.b ppcvxpol.b
      remulcld wph cC cC ppcvxpol.c ppcvxpol.c remulcld readdcld ppcvxpol.s
      ppcvxpol.t ppcvxpol.s0 ppcvxpol.t0 wph cA cC ppcvxpol.a ppcvxpol.c
      ppdiskpol wph cB cC ppcvxpol.b ppcvxpol.c ppdiskpol ppcvxlin eqbrtrrd
      wph cS cA cA cmul co cC cC cmul co caddc co cmul co cT cB cB cmul co cC
      cC cmul co caddc co cmul co caddc co cS cA cA cmul co cmul co cT cB cB
      cmul co cmul co caddc co cS cC cC cmul co cmul co cT cC cC cmul co cmul
      co caddc co caddc co cS cA cA cmul co cmul co cT cB cB cmul co cmul co
      caddc co cC cC cmul co caddc co wph cA cA cmul co cC cC cmul co cB cB
      cmul co cC cC cmul co cS cT wph cA cA ppcvxpol.a ppcvxpol.a remulcld
      wph cC cC ppcvxpol.c ppcvxpol.c remulcld wph cB cB ppcvxpol.b
      ppcvxpol.b remulcld wph cC cC ppcvxpol.c ppcvxpol.c remulcld ppcvxpol.s
      ppcvxpol.t ppcvxadd wph cS cC cC cmul co cmul co cT cC cC cmul co cmul
      co caddc co cC cC cmul co cS cA cA cmul co cmul co cT cB cB cmul co
      cmul co caddc co caddc wph cC cC cmul co cS cT wph cC cC cmul co wph cC
      cC ppcvxpol.c ppcvxpol.c remulcld recnd wph cS ppcvxpol.s recnd wph cT
      ppcvxpol.t recnd ppcvxpol.sum pprayconst oveq2d eqtrd breqtrd wph cC cC
      cmul co cS cA cA cmul co cmul co cT cB cB cmul co cmul co caddc co cC
      cC cmul co wph cC cC ppcvxpol.c ppcvxpol.c remulcld wph cS cA cA cmul
      co cmul co cT cB cB cmul co cmul co wph cS cA cA cmul co ppcvxpol.s wph
      cA cA ppcvxpol.a ppcvxpol.a remulcld remulcld wph cT cB cB cmul co
      ppcvxpol.t wph cB cB ppcvxpol.b ppcvxpol.b remulcld remulcld readdcld
      wph cC cC ppcvxpol.c ppcvxpol.c remulcld leadd1d mpbird $.
$}

${
  ppcvxsq.a $e |- ( ph -> A e. RR ) $.
  ppcvxsq.b $e |- ( ph -> B e. RR ) $.
  ppcvxsq.s $e |- ( ph -> S e. RR ) $.
  ppcvxsq.t $e |- ( ph -> T e. RR ) $.
  ppcvxsq.s0 $e |- ( ph -> 0 <_ S ) $.
  ppcvxsq.t0 $e |- ( ph -> 0 <_ T ) $.
  ppcvxsq.sum $e |- ( ph -> ( S + T ) = 1 ) $.
$( Two-point convexity of the real square, including zero weights. $)
  ppcvxsq $p |- ( ph -> ( ( ( S x. A ) + ( T x. B ) ) ^ 2 ) <_ ( ( S x. ( A ^
    2 ) ) + ( T x. ( B ^ 2 ) ) ) ) $=
    wph cS cA cmul co cT cB cmul co caddc co c2 cexp co cS cA cA cmul co cmul
      co cT cB cB cmul co cmul co caddc co cS cA c2 cexp co cmul co cT cB c2
      cexp co cmul co caddc co cle wph cS cA cmul co cT cB cmul co caddc co
      c2 cexp co cS cA cmul co cT cB cmul co caddc co cS cA cmul co cT cB
      cmul co caddc co cmul co cS cA cA cmul co cmul co cT cB cB cmul co cmul
      co caddc co cle wph cS cA cmul co cT cB cmul co caddc co wph cS cA cmul
      co cT cB cmul co caddc co wph cS cA cmul co cT cB cmul co wph cS cA
      ppcvxsq.s ppcvxsq.a remulcld wph cT cB ppcvxsq.t ppcvxsq.b remulcld
      readdcld recnd sqvald wph cA cB cS cA cmul co cT cB cmul co caddc co cS
      cT ppcvxsq.a ppcvxsq.b wph cS cA cmul co cT cB cmul co wph cS cA
      ppcvxsq.s ppcvxsq.a remulcld wph cT cB ppcvxsq.t ppcvxsq.b remulcld
      readdcld ppcvxsq.s ppcvxsq.t ppcvxsq.s0 ppcvxsq.t0 ppcvxsq.sum wph cS
      cA cmul co cT cB cmul co caddc co eqidd ppcvxpol eqbrtrd wph cS cA c2
      cexp co cmul co cS cA cA cmul co cmul co cT cB c2 cexp co cmul co cT cB
      cB cmul co cmul co caddc wph cA c2 cexp co cA cA cmul co cS cmul wph cA
      wph cA ppcvxsq.a recnd sqvald oveq2d wph cB c2 cexp co cB cB cmul co cT
      cmul wph cB wph cB ppcvxsq.b recnd sqvald oveq2d oveq12d breqtrrd $.
$}

${
  ppcvxlt.a $e |- ( ph -> A e. RR ) $.
  ppcvxlt.b $e |- ( ph -> B e. RR ) $.
  ppcvxlt.s $e |- ( ph -> S e. RR ) $.
  ppcvxlt.t $e |- ( ph -> T e. RR ) $.
  ppcvxlt.s0 $e |- ( ph -> 0 <_ S ) $.
  ppcvxlt.t0 $e |- ( ph -> 0 <_ T ) $.
  ppcvxlt.sum $e |- ( ph -> ( S + T ) = 1 ) $.
  ppcvxlt.l $e |- ( ph -> A < 9 ) $.
  ppcvxlt.r $e |- ( ph -> B < 9 ) $.
$( Bound the mean by the larger endpoint to retain strictness even if one coefficient vanishes. $)
  ppcvxlt $p |- ( ph -> ( ( S x. A ) + ( T x. B ) ) < 9 ) $=
    wph cS cA cmul co cT cB cmul co caddc co cA cB cle wbr cB cA cif c9 wph
      cS cA cmul co cT cB cmul co wph cS cA ppcvxlt.s ppcvxlt.a remulcld wph
      cT cB ppcvxlt.t ppcvxlt.b remulcld readdcld wph cA cB cle wbr cB cA cr
      ppcvxlt.b ppcvxlt.a ifcld c9 cr wcel wph 9re a1i wph cS cA cmul co cT
      cB cmul co caddc co cS cA cB cle wbr cB cA cif cmul co cT cA cB cle wbr
      cB cA cif cmul co caddc co cA cB cle wbr cB cA cif cle wph cA cB cA cB
      cle wbr cB cA cif cA cB cle wbr cB cA cif cS cT ppcvxlt.a ppcvxlt.b wph
      cA cB cle wbr cB cA cr ppcvxlt.b ppcvxlt.a ifcld wph cA cB cle wbr cB
      cA cr ppcvxlt.b ppcvxlt.a ifcld ppcvxlt.s ppcvxlt.t ppcvxlt.s0
      ppcvxlt.t0 wph cA cB ppcvxlt.a ppcvxlt.b ppmax1d wph cA cB ppcvxlt.a
      ppcvxlt.b ppmax2d ppcvxlin wph cA cB cle wbr cB cA cif cS cT wph cA cB
      cle wbr cB cA cif wph cA cB cle wbr cB cA cr ppcvxlt.b ppcvxlt.a ifcld
      recnd wph cS ppcvxlt.s recnd wph cT ppcvxlt.t recnd ppcvxlt.sum
      pprayconst breqtrd wph cB c9 clt wbr cA c9 clt wbr cA cB cle wbr cB cA
      cif c9 clt wbr ppcvxlt.r ppcvxlt.l cA cB cle wbr cB c9 clt wbr cA c9
      clt wbr cA cB cle wbr cB cA cif c9 clt wbr cB cA cB cA cB cle wbr cB cA
      cif c9 clt breq1 cA cA cB cle wbr cB cA cif c9 clt breq1 ifboth syl2anc
      lelttrd $.
$}

${
  ppcvx2.a $e |- ( ph -> A e. RR ) $.
  ppcvx2.b $e |- ( ph -> B e. RR ) $.
  ppcvx2.c $e |- ( ph -> C e. RR ) $.
  ppcvx2.d $e |- ( ph -> D e. RR ) $.
  ppcvx2.s $e |- ( ph -> S e. RR ) $.
  ppcvx2.t $e |- ( ph -> T e. RR ) $.
  ppcvx2.s0 $e |- ( ph -> 0 <_ S ) $.
  ppcvx2.t0 $e |- ( ph -> 0 <_ T ) $.
  ppcvx2.sum $e |- ( ph -> ( S + T ) = 1 ) $.
  ppcvx2.l $e |- ( ph -> ( ( A ^ 2 ) + ( B ^ 2 ) ) < 9 ) $.
  ppcvx2.r $e |- ( ph -> ( ( C ^ 2 ) + ( D ^ 2 ) ) < 9 ) $.
$( The sum of two squared coordinates stays strictly below 9 under convex interpolation. $)
  ppcvx2 $p |- ( ph -> ( ( ( S x. A ) + ( T x. C ) ) e. RR /\ ( ( S x. B ) +
    ( T x. D ) ) e. RR /\ ( ( ( ( S x. A ) + ( T x. C ) ) ^ 2 ) + ( ( ( S x.
    B ) + ( T x. D ) ) ^ 2 ) ) < 9 ) ) $=
    wph cS cA cmul co cT cC cmul co caddc co cr wcel cS cB cmul co cT cD cmul
      co caddc co cr wcel cS cA cmul co cT cC cmul co caddc co c2 cexp co cS
      cB cmul co cT cD cmul co caddc co c2 cexp co caddc co c9 clt wbr wph cS
      cA cmul co cT cC cmul co wph cS cA ppcvx2.s ppcvx2.a remulcld wph cT cC
      ppcvx2.t ppcvx2.c remulcld readdcld wph cS cB cmul co cT cD cmul co wph
      cS cB ppcvx2.s ppcvx2.b remulcld wph cT cD ppcvx2.t ppcvx2.d remulcld
      readdcld wph cS cA cmul co cT cC cmul co caddc co c2 cexp co cS cB cmul
      co cT cD cmul co caddc co c2 cexp co caddc co cS cA c2 cexp co cB c2
      cexp co caddc co cmul co cT cC c2 cexp co cD c2 cexp co caddc co cmul
      co caddc co c9 wph cS cA cmul co cT cC cmul co caddc co c2 cexp co cS
      cB cmul co cT cD cmul co caddc co c2 cexp co wph cS cA cmul co cT cC
      cmul co caddc co wph cS cA cmul co cT cC cmul co wph cS cA ppcvx2.s
      ppcvx2.a remulcld wph cT cC ppcvx2.t ppcvx2.c remulcld readdcld resqcld
      wph cS cB cmul co cT cD cmul co caddc co wph cS cB cmul co cT cD cmul
      co wph cS cB ppcvx2.s ppcvx2.b remulcld wph cT cD ppcvx2.t ppcvx2.d
      remulcld readdcld resqcld readdcld wph cS cA c2 cexp co cB c2 cexp co
      caddc co cmul co cT cC c2 cexp co cD c2 cexp co caddc co cmul co wph cS
      cA c2 cexp co cB c2 cexp co caddc co ppcvx2.s wph cA c2 cexp co cB c2
      cexp co wph cA ppcvx2.a resqcld wph cB ppcvx2.b resqcld readdcld
      remulcld wph cT cC c2 cexp co cD c2 cexp co caddc co ppcvx2.t wph cC c2
      cexp co cD c2 cexp co wph cC ppcvx2.c resqcld wph cD ppcvx2.d resqcld
      readdcld remulcld readdcld c9 cr wcel wph 9re a1i wph cS cA cmul co cT
      cC cmul co caddc co c2 cexp co cS cB cmul co cT cD cmul co caddc co c2
      cexp co caddc co cS cA c2 cexp co cmul co cT cC c2 cexp co cmul co
      caddc co cS cB c2 cexp co cmul co cT cD c2 cexp co cmul co caddc co
      caddc co cS cA c2 cexp co cB c2 cexp co caddc co cmul co cT cC c2 cexp
      co cD c2 cexp co caddc co cmul co caddc co cle wph cS cA cmul co cT cC
      cmul co caddc co c2 cexp co cS cB cmul co cT cD cmul co caddc co c2
      cexp co cS cA c2 cexp co cmul co cT cC c2 cexp co cmul co caddc co cS
      cB c2 cexp co cmul co cT cD c2 cexp co cmul co caddc co wph cS cA cmul
      co cT cC cmul co caddc co wph cS cA cmul co cT cC cmul co wph cS cA
      ppcvx2.s ppcvx2.a remulcld wph cT cC ppcvx2.t ppcvx2.c remulcld
      readdcld resqcld wph cS cB cmul co cT cD cmul co caddc co wph cS cB
      cmul co cT cD cmul co wph cS cB ppcvx2.s ppcvx2.b remulcld wph cT cD
      ppcvx2.t ppcvx2.d remulcld readdcld resqcld wph cS cA c2 cexp co cmul
      co cT cC c2 cexp co cmul co wph cS cA c2 cexp co ppcvx2.s wph cA
      ppcvx2.a resqcld remulcld wph cT cC c2 cexp co ppcvx2.t wph cC ppcvx2.c
      resqcld remulcld readdcld wph cS cB c2 cexp co cmul co cT cD c2 cexp co
      cmul co wph cS cB c2 cexp co ppcvx2.s wph cB ppcvx2.b resqcld remulcld
      wph cT cD c2 cexp co ppcvx2.t wph cD ppcvx2.d resqcld remulcld readdcld
      wph cA cC cS cT ppcvx2.a ppcvx2.c ppcvx2.s ppcvx2.t ppcvx2.s0 ppcvx2.t0
      ppcvx2.sum ppcvxsq wph cB cD cS cT ppcvx2.b ppcvx2.d ppcvx2.s ppcvx2.t
      ppcvx2.s0 ppcvx2.t0 ppcvx2.sum ppcvxsq le2addd wph cA c2 cexp co cB c2
      cexp co cC c2 cexp co cD c2 cexp co cS cT wph cA ppcvx2.a resqcld wph
      cB ppcvx2.b resqcld wph cC ppcvx2.c resqcld wph cD ppcvx2.d resqcld
      ppcvx2.s ppcvx2.t ppcvxadd breqtrrd wph cA c2 cexp co cB c2 cexp co
      caddc co cC c2 cexp co cD c2 cexp co caddc co cS cT wph cA c2 cexp co
      cB c2 cexp co wph cA ppcvx2.a resqcld wph cB ppcvx2.b resqcld readdcld
      wph cC c2 cexp co cD c2 cexp co wph cC ppcvx2.c resqcld wph cD ppcvx2.d
      resqcld readdcld ppcvx2.s ppcvx2.t ppcvx2.s0 ppcvx2.t0 ppcvx2.sum
      ppcvx2.l ppcvx2.r ppcvxlt lelttrd 3jca $.
$}

${
  $d x y $.
  $d x A $.
  $d y A $.
  $d x B $.
  $d y B $.
  $d x S $.
  $d y S $.
  $d x T $.
  $d y T $.
  ppdiskcvx.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) +
    ( y ^ 2 ) ) < 9 ) } $.
  ppdiskcvx.a $e |- ( ph -> A e. P ) $.
  ppdiskcvx.b $e |- ( ph -> B e. P ) $.
  ppdiskcvx.s $e |- ( ph -> S e. RR ) $.
  ppdiskcvx.t $e |- ( ph -> T e. RR ) $.
  ppdiskcvx.s0 $e |- ( ph -> 0 <_ S ) $.
  ppdiskcvx.t0 $e |- ( ph -> 0 <_ T ) $.
  ppdiskcvx.sum $e |- ( ph -> ( S + T ) = 1 ) $.
$( Convexity of the radius-three disk in ordered-pair coordinates. $)
  ppdiskcvxd $p |- ( ph -> <. ( ( S x. ( 1st ` A ) ) + ( T x. ( 1st ` B ) ) )
    , ( ( S x. ( 2nd ` A ) ) + ( T x. ( 2nd ` B ) ) ) >. e. P ) $=
    wph cS cA c1st cfv cmul co cT cB c1st cfv cmul co caddc co cr wcel cS cA
      c2nd cfv cmul co cT cB c2nd cfv cmul co caddc co cr wcel cS cA c1st cfv
      cmul co cT cB c1st cfv cmul co caddc co c2 cexp co cS cA c2nd cfv cmul
      co cT cB c2nd cfv cmul co caddc co c2 cexp co caddc co c9 clt wbr w3a
      cS cA c1st cfv cmul co cT cB c1st cfv cmul co caddc co cS cA c2nd cfv
      cmul co cT cB c2nd cfv cmul co caddc co cop cP wcel wph cA c1st cfv cA
      c2nd cfv cB c1st cfv cB c2nd cfv cS cT wph vx vy cA cP ppdiskcvx.p
      ppdiskcvx.a ppdisk1red wph vx vy cA cP ppdiskcvx.p ppdiskcvx.a
      ppdisk2red wph vx vy cB cP ppdiskcvx.p ppdiskcvx.b ppdisk1red wph vx vy
      cB cP ppdiskcvx.p ppdiskcvx.b ppdisk2red ppdiskcvx.s ppdiskcvx.t
      ppdiskcvx.s0 ppdiskcvx.t0 ppdiskcvx.sum wph vx vy cA cP ppdiskcvx.p
      ppdiskcvx.a ppdiskrad2d wph vx vy cB cP ppdiskcvx.p ppdiskcvx.b
      ppdiskrad2d ppcvx2 vx vy cS cA c1st cfv cmul co cT cB c1st cfv cmul co
      caddc co cS cA c2nd cfv cmul co cT cB c2nd cfv cmul co caddc co cP
      ppdiskcvx.p cS cA c1st cfv cmul co cT cB c1st cfv cmul co caddc ovex cS
      cA c2nd cfv cmul co cT cB c2nd cfv cmul co caddc ovex ppdiskel sylibr
      $.
$}
