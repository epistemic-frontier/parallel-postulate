${
  $d A y $.
  $d ch x $.
  $d ch y $.
  $d ph x $.
  $d ph y $.
  $d x y $.
  ppexpair.1 $e |- ( ( ( ph /\ ( x e. A /\ y e. A ) ) /\ ps ) -> ch ) $.
  $( Discharge two witnesses of the same domain under one antecedent. $)
  ppexpair $p |- ( ph -> ( E. x e. A E. y e. A ps -> ch ) ) $=
    wph wps wch vx vy cA cA wph vx cv cA wcel vy cv cA wcel wa wa wps wch
      ppexpair.1 ex rexlimdvva $.
$}

  ${
    $d x y $.
    $d x X $.
    $d x Z $.
    $d y X $.
    $d y Z $.
    $d i j k s t P $.
    $d i j k s t X $.
    $d i j k s t Z $.
    $d i j ph $.
    $d s t ph $.
    ppid6d.1 $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + (
      y ^ 2 ) ) < 9 ) } $.
    ppid6d.2 $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR
      ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + (
      t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. (
      2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
    ppid6d.3 $e |- ( ph -> X e. P ) $.
    ppid6d.4 $e |- ( ph -> Z e. P ) $.
    $( Betweenness identity on the open disk. Both affine expressions reduce
       to the corresponding coordinate of X because the weights sum to one.
       The two coordinate equalities then recover the point. $)
    ppid6d $p |- ( ph -> ( Z e. ( X I X ) -> X = Z ) ) $=
    wph cZ cX cX cI co wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cX c1st cfv cmul co
      caddc co cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cX c2nd cfv
      cmul co caddc co cZ c2nd cfv wceq wa wa vt cr wrex vs cr wrex cX cZ wceq
      wph vt cP vi vj vk cI cX cX cZ vs ppid6d.2 ppid6d.3 ppid6d.3 ppid6d.4 cP
      cvv wcel wph vx vy cP ppid6d.1 ppdiskex a1i ppitv wph cc0 vs cv cle wbr
      cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv
      cmul co vt cv cX c1st cfv cmul co caddc co cZ c1st cfv wceq vs cv cX
      c2nd cfv cmul co vt cv cX c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa
      wa cX cZ wceq vs vt cr wph vs cv cr wcel vt cv cr wcel wa wa cc0 vs cv
      cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st
      cfv cmul co vt cv cX c1st cfv cmul co caddc co cZ c1st cfv wceq vs cv cX
      c2nd cfv cmul co vt cv cX c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa
      wa wa vx vy cX cZ cP ppid6d.1 wph cX cP wcel vs cv cr wcel vt cv cr wcel
      wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a
      vs cv cX c1st cfv cmul co vt cv cX c1st cfv cmul co caddc co cZ c1st cfv
      wceq vs cv cX c2nd cfv cmul co vt cv cX c2nd cfv cmul co caddc co cZ
      c2nd cfv wceq wa wa ppid6d.3 ad2antrr wph cZ cP wcel vs cv cr wcel vt cv
      cr wcel wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1
      wceq w3a vs cv cX c1st cfv cmul co vt cv cX c1st cfv cmul co caddc co cZ
      c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cX c2nd cfv cmul co caddc
      co cZ c2nd cfv wceq wa wa ppid6d.4 ad2antrr wph vs cv cr wcel vt cv cr
      wcel wa wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1
      wceq w3a vs cv cX c1st cfv cmul co vt cv cX c1st cfv cmul co caddc co cZ
      c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cX c2nd cfv cmul co caddc
      co cZ c2nd cfv wceq wa wa wa vs cv cX c1st cfv cmul co vt cv cX c1st cfv
      cmul co caddc co cX c1st cfv cZ c1st cfv wph vs cv cr wcel vt cv cr wcel
      wa wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv cX c1st cfv cmul co vt cv cX c1st cfv cmul co caddc co cZ c1st
      cfv wceq vs cv cX c2nd cfv cmul co vt cv cX c2nd cfv cmul co caddc co cZ
      c2nd cfv wceq wa wa wa cX c1st cfv vs cv vt cv wph vs cv cr wcel vt cv
      cr wcel wa wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co
      c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cX c1st cfv cmul co caddc co
      cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cX c2nd cfv cmul co
      caddc co cZ c2nd cfv wceq wa wa wa cX c1st cfv wph vs cv cr wcel vt cv
      cr wcel wa wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co
      c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cX c1st cfv cmul co caddc co
      cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cX c2nd cfv cmul co
      caddc co cZ c2nd cfv wceq wa wa wa vx vy cX cP ppid6d.1 wph cX cP wcel
      vs cv cr wcel vt cv cr wcel wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv
      vt cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cX c1st cfv
      cmul co caddc co cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cX
      c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa wa ppid6d.3 ad2antrr
      ppdisk1red recnd wph vs cv cr wcel vt cv cr wcel wa wa cc0 vs cv cle wbr
      cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv
      cmul co vt cv cX c1st cfv cmul co caddc co cZ c1st cfv wceq vs cv cX
      c2nd cfv cmul co vt cv cX c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa
      wa wa vs cv wph vs cv cr wcel vt cv cr wcel cc0 vs cv cle wbr cc0 vt cv
      cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv
      cX c1st cfv cmul co caddc co cZ c1st cfv wceq vs cv cX c2nd cfv cmul co
      vt cv cX c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa wa simplrl recnd
      wph vs cv cr wcel vt cv cr wcel wa wa cc0 vs cv cle wbr cc0 vt cv cle
      wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cX
      c1st cfv cmul co caddc co cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt
      cv cX c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa wa wa vt cv wph vs
      cv cr wcel vt cv cr wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cX c1st cfv cmul co
      caddc co cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cX c2nd cfv
      cmul co caddc co cZ c2nd cfv wceq wa wa simplrr recnd cc0 vs cv cle wbr
      cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq vs cv cX c1st cfv cmul co
      vt cv cX c1st cfv cmul co caddc co cZ c1st cfv wceq vs cv cX c2nd cfv
      cmul co vt cv cX c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa wph vs cv
      cr wcel vt cv cr wcel wa wa simprl3 pprayconst wph vs cv cr wcel vt cv
      cr wcel wa wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co
      c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cX c1st cfv cmul co caddc co
      cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cX c2nd cfv cmul co
      caddc co cZ c2nd cfv wceq simprrl eqtr3d wph vs cv cr wcel vt cv cr wcel
      wa wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq
      w3a vs cv cX c1st cfv cmul co vt cv cX c1st cfv cmul co caddc co cZ c1st
      cfv wceq vs cv cX c2nd cfv cmul co vt cv cX c2nd cfv cmul co caddc co cZ
      c2nd cfv wceq wa wa wa vs cv cX c2nd cfv cmul co vt cv cX c2nd cfv cmul
      co caddc co cX c2nd cfv cZ c2nd cfv wph vs cv cr wcel vt cv cr wcel wa
      wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a
      vs cv cX c1st cfv cmul co vt cv cX c1st cfv cmul co caddc co cZ c1st cfv
      wceq vs cv cX c2nd cfv cmul co vt cv cX c2nd cfv cmul co caddc co cZ
      c2nd cfv wceq wa wa wa cX c2nd cfv vs cv vt cv wph vs cv cr wcel vt cv
      cr wcel wa wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co
      c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cX c1st cfv cmul co caddc co
      cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cX c2nd cfv cmul co
      caddc co cZ c2nd cfv wceq wa wa wa cX c2nd cfv wph vs cv cr wcel vt cv
      cr wcel wa wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co
      c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cX c1st cfv cmul co caddc co
      cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cX c2nd cfv cmul co
      caddc co cZ c2nd cfv wceq wa wa wa vx vy cX cP ppid6d.1 wph cX cP wcel
      vs cv cr wcel vt cv cr wcel wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv
      vt cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cX c1st cfv
      cmul co caddc co cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cX
      c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa wa ppid6d.3 ad2antrr
      ppdisk2red recnd wph vs cv cr wcel vt cv cr wcel wa wa cc0 vs cv cle wbr
      cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv
      cmul co vt cv cX c1st cfv cmul co caddc co cZ c1st cfv wceq vs cv cX
      c2nd cfv cmul co vt cv cX c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa
      wa wa vs cv wph vs cv cr wcel vt cv cr wcel cc0 vs cv cle wbr cc0 vt cv
      cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv
      cX c1st cfv cmul co caddc co cZ c1st cfv wceq vs cv cX c2nd cfv cmul co
      vt cv cX c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa wa simplrl recnd
      wph vs cv cr wcel vt cv cr wcel wa wa cc0 vs cv cle wbr cc0 vt cv cle
      wbr vs cv vt cv caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cX
      c1st cfv cmul co caddc co cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt
      cv cX c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa wa wa vt cv wph vs
      cv cr wcel vt cv cr wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cX c1st cfv cmul co
      caddc co cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cX c2nd cfv
      cmul co caddc co cZ c2nd cfv wceq wa wa simplrr recnd cc0 vs cv cle wbr
      cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq vs cv cX c1st cfv cmul co
      vt cv cX c1st cfv cmul co caddc co cZ c1st cfv wceq vs cv cX c2nd cfv
      cmul co vt cv cX c2nd cfv cmul co caddc co cZ c2nd cfv wceq wa wph vs cv
      cr wcel vt cv cr wcel wa wa simprl3 pprayconst wph vs cv cr wcel vt cv
      cr wcel wa wa cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co
      c1 wceq w3a vs cv cX c1st cfv cmul co vt cv cX c1st cfv cmul co caddc co
      cZ c1st cfv wceq vs cv cX c2nd cfv cmul co vt cv cX c2nd cfv cmul co
      caddc co cZ c2nd cfv wceq simprrr eqtr3d ppdiskeqd ppexpair sylbid $.
  $}

  ${
    $d x y $.
    $d x X $.
    $d x Z $.
    $d y X $.
    $d y Z $.
    $d i j k s t P $.
    $d i j k s t X $.
    $d i j k s t Z $.
    $d i j ph $.
    $d s t ph $.
    ppid6.1 $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + (
      y ^ 2 ) ) < 9 ) } $.
    ppid6.2 $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR (
      ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
      x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. (
      2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
    ppid6.3 $e |- ( ph -> X e. P ) $.
    ppid6.4 $e |- ( ph -> Z e. P ) $.
    ppid6.5 $e |- ( ph -> Z e. ( X I X ) ) $.
    $( Eliminate membership in a degenerate interval. $)
    ppid6 $p |- ( ph -> Z = X ) $=
      wph cX cZ wph cZ cX cX cI co wcel cX cZ wceq ppid6.5 wph vx vy vt cP vi
      vj vk cI cX cZ vs ppid6.1 ppid6.2 ppid6.3 ppid6.4 ppid6d mpd eqcomd $.
  $}

  ${
    $d x y a b $.
    $d i j k s t P $.
    $d i j k s t a b $.
    $d a b P $.
    $d a b I $.
    ppid6all.1 $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) +
      ( y ^ 2 ) ) < 9 ) } $.
    ppid6all.2 $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e.
      RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) +
      ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x.
      ( 2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
    $( The first conjunct in the definition of TarskiGB, with the disk and the
       interval operation specified by defining equalities. $)
    ppid6all $p |- A. a e. P A. b e. P ( b e. ( a I a ) -> a = b ) $=
      vb cv va cv va cv cI co wcel va cv vb cv wceq wi va vb cP va cv cP wcel
      vb cv cP wcel wa vx vy vt cP vi vj vk cI va cv vb cv vs ppid6all.1
      ppid6all.2 va cv cP wcel vb cv cP wcel simpl va cv cP wcel vb cv cP wcel
      simpr ppid6d rgen2a $.
  $}

  ${
    $d x y a b i j k s t $.
    $( Betweenness identity for the explicit radius-three disk and its affine
       interval operation. This statement has no essential hypotheses. $)
    ppid6closed $p |- A. a e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^
      2 ) + ( y ^ 2 ) ) < 9 ) } A. b e. { <. x , y >. | ( x e. RR /\ y e. RR
      /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } ( b e. ( a ( i e. { <. x , y >. | (
      x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , j e. { <. x ,
      y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } |-> { k
      e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9
      ) } | E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ (
      ( ( s x. ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s
      x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) a ) -> a
      = b ) $=
      vx vy vt vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab vi vj vk vi vj vx cv cr wcel vy cv
      cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy
      copab vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr
      vs cv vt cv caddc co c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj
      cv c1st cfv cmul co caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv
      cmul co vt cv vj cv c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa
      vt cr wrex vs cr wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy
      cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab crab cmpo vs va vb vx
      cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9
      clt wbr w3a vx vy copab eqid vi vj vx cv cr wcel vy cv cr wcel vx cv c2
      cexp co vy cv c2 cexp co caddc co c9 clt wbr w3a vx vy copab vx cv cr
      wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co caddc co c9 clt wbr
      w3a vx vy copab cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc co
      c1 wceq w3a vs cv vi cv c1st cfv cmul co vt cv vj cv c1st cfv cmul co
      caddc co vk cv c1st cfv wceq vs cv vi cv c2nd cfv cmul co vt cv vj cv
      c2nd cfv cmul co caddc co vk cv c2nd cfv wceq wa wa vt cr wrex vs cr
      wrex vk vx cv cr wcel vy cv cr wcel vx cv c2 cexp co vy cv c2 cexp co
      caddc co c9 clt wbr w3a vx vy copab crab cmpo eqid ppid6all $.
  $}
