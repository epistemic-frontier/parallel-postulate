${
  $d s t $.
  $d s A $.
  $d s B $.
  $d s Z $.
  $d s ph $.
  $d s F $.
  $d t A $.
  $d t B $.
  $d t Z $.
  $d t ph $.
  $d t F $.
  $d w P $.
  $d x y $.
  $d w A $.
  $d w B $.
  $d x A $.
  $d x B $.
  $d y A $.
  $d y B $.
  ppfseg.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + (
    y ^ 2 ) ) < 9 ) } $.
  ppfseg.f $e |- F = ( w e. P |-> { <. 1 , ( 1st ` w ) >. , <. 2 , ( 2nd ` w
    ) >. } ) $.
  ppfseg.a $e |- ( ph -> A e. P ) $.
  ppfseg.b $e |- ( ph -> B e. P ) $.
  ppfseg.z $e |- ( ph -> Z e. ( EE ` 2 ) ) $.
$( The image endpoints determine both coordinates of every Euclidean intermediate point. $)
  ppfseg $p |- ( ph -> ( Z e. ( ( F ` A ) ( Itv ` ( EEG ` 2 ) ) ( F ` B ) )
    <-> E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( (
    ( s x. ( 1st ` A ) ) + ( t x. ( 1st ` B ) ) ) = ( Z ` 1 ) /\ ( ( s x. (
    2nd ` A ) ) + ( t x. ( 2nd ` B ) ) ) = ( Z ` 2 ) ) ) ) ) $=
    wph cZ cA cF cfv cB cF cfv c2 ceeng cfv citv cfv co wcel cc0 vs cv cle
      wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv c1 cA cF
      cfv cfv cmul co vt cv c1 cB cF cfv cfv cmul co caddc co c1 cZ cfv wceq
      vs cv c2 cA cF cfv cfv cmul co vt cv c2 cB cF cfv cfv cmul co caddc co
      c2 cZ cfv wceq wa wa vt cr wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv
      cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cA c1st cfv cmul co vt
      cv cB c1st cfv cmul co caddc co c1 cZ cfv wceq vs cv cA c2nd cfv cmul
      co vt cv cB c2nd cfv cmul co caddc co c2 cZ cfv wceq wa wa vt cr wrex
      vs cr wrex wph vt cA cF cfv cB cF cfv cZ vs wph vx vy vw cA cP cF
      ppfseg.f ppfseg.a ppfseg.p ppfcl wph vx vy vw cB cP cF ppfseg.f
      ppfseg.b ppfseg.p ppfcl ppfseg.z ppbt2w wph vt c1 cA cF cfv cfv c1 cB
      cF cfv cfv c1 cZ cfv c2 cA cF cfv cfv c2 cB cF cfv cfv c2 cZ cfv cA
      c1st cfv cB c1st cfv c1 cZ cfv cA c2nd cfv cB c2nd cfv c2 cZ cfv vs wph
      vw cA cP cF ppfseg.f ppfseg.a ppfcoord1 wph vw cB cP cF ppfseg.f
      ppfseg.b ppfcoord1 wph c1 cZ cfv eqidd wph vw cA cP cF ppfseg.f
      ppfseg.a ppfcoord2 wph vw cB cP cF ppfseg.f ppfseg.b ppfcoord2 wph c2
      cZ cfv eqidd ppcoeq bitrd $.
$}

${
  $d i j k s t $.
  $d i A $.
  $d i B $.
  $d i P $.
  $d j A $.
  $d j B $.
  $d j P $.
  $d k A $.
  $d k B $.
  $d k P $.
  $d s A $.
  $d s B $.
  $d s P $.
  $d t A $.
  $d t B $.
  $d t P $.
  $d i ph $.
  $d j ph $.
  $d s ph $.
  $d t ph $.
  $d s F $.
  $d t F $.
  $d w P $.
  $d x y w $.
  $d x A $.
  $d x B $.
  $d x s $.
  $d x t $.
  $d y A $.
  $d y B $.
  $d y s $.
  $d y t $.
  $d w A $.
  $d w B $.
  $d w s $.
  $d w t $.
  $d i Z $.
  $d j Z $.
  $d k Z $.
  $d s Z $.
  $d t Z $.
  $d x Z $.
  $d y Z $.
  $d w Z $.
  ppfsegel.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) +
    ( y ^ 2 ) ) < 9 ) } $.
  ppfsegel.f $e |- F = ( w e. P |-> { <. 1 , ( 1st ` w ) >. , <. 2 , ( 2nd `
    w ) >. } ) $.
  ppfsegel.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR
    ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
    x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
    ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
  ppfsegel.a $e |- ( ph -> A e. P ) $.
  ppfsegel.b $e |- ( ph -> B e. P ) $.
  ppfsegel.z $e |- ( ph -> Z e. P ) $.
$( The coordinate embedding preserves and reflects the disk interval relation. $)
  ppfsegel $p |- ( ph -> ( Z e. ( A I B ) <-> ( F ` Z ) e. ( ( F ` A ) ( Itv
    ` ( EEG ` 2 ) ) ( F ` B ) ) ) ) $=
    wph cZ cA cB cI co wcel cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv
      caddc co c1 wceq w3a vs cv cA c1st cfv cmul co vt cv cB c1st cfv cmul
      co caddc co cZ c1st cfv wceq vs cv cA c2nd cfv cmul co vt cv cB c2nd
      cfv cmul co caddc co cZ c2nd cfv wceq wa wa vt cr wrex vs cr wrex cZ cF
      cfv cA cF cfv cB cF cfv c2 ceeng cfv citv cfv co wcel wph vt cP vi vj
      vk cI cA cB cZ vs ppfsegel.i ppfsegel.a ppfsegel.b ppfsegel.z cP cvv
      wcel wph vx vy cP ppfsegel.p ppdiskex a1i ppitv wph cZ cF cfv cA cF cfv
      cB cF cfv c2 ceeng cfv citv cfv co wcel cc0 vs cv cle wbr cc0 vt cv cle
      wbr vs cv vt cv caddc co c1 wceq w3a vs cv cA c1st cfv cmul co vt cv cB
      c1st cfv cmul co caddc co c1 cZ cF cfv cfv wceq vs cv cA c2nd cfv cmul
      co vt cv cB c2nd cfv cmul co caddc co c2 cZ cF cfv cfv wceq wa wa vt cr
      wrex vs cr wrex cc0 vs cv cle wbr cc0 vt cv cle wbr vs cv vt cv caddc
      co c1 wceq w3a vs cv cA c1st cfv cmul co vt cv cB c1st cfv cmul co
      caddc co cZ c1st cfv wceq vs cv cA c2nd cfv cmul co vt cv cB c2nd cfv
      cmul co caddc co cZ c2nd cfv wceq wa wa vt cr wrex vs cr wrex wph vx vy
      vw vt cA cB cP cF cZ cF cfv vs ppfsegel.p ppfsegel.f ppfsegel.a
      ppfsegel.b wph vx vy vw cZ cP cF ppfsegel.f ppfsegel.z ppfsegel.p ppfcl
      ppfseg wph vt cA c1st cfv cB c1st cfv c1 cZ cF cfv cfv cA c2nd cfv cB
      c2nd cfv c2 cZ cF cfv cfv cA c1st cfv cB c1st cfv cZ c1st cfv cA c2nd
      cfv cB c2nd cfv cZ c2nd cfv vs wph cA c1st cfv eqidd wph cB c1st cfv
      eqidd wph vw cZ cP cF ppfsegel.f ppfsegel.z ppfcoord1 wph cA c2nd cfv
      eqidd wph cB c2nd cfv eqidd wph vw cZ cP cF ppfsegel.f ppfsegel.z
      ppfcoord2 ppcoeq bitrd bitr4d $.
$}

${
  $d i j k s t $.
  $d i A $.
  $d i B $.
  $d i P $.
  $d j A $.
  $d j B $.
  $d j P $.
  $d k A $.
  $d k B $.
  $d k P $.
  $d s A $.
  $d s B $.
  $d s P $.
  $d t A $.
  $d t B $.
  $d t P $.
  $d i ph $.
  $d j ph $.
  $d s ph $.
  $d t ph $.
  $d s F $.
  $d t F $.
  $d w P $.
  $d x y w $.
  $d x A $.
  $d x B $.
  $d x s $.
  $d x t $.
  $d y A $.
  $d y B $.
  $d y s $.
  $d y t $.
  $d w A $.
  $d w B $.
  $d w s $.
  $d w t $.
  $d i z $.
  $d j z $.
  $d k z $.
  $d s z $.
  $d t z $.
  $d x z $.
  $d y z $.
  $d w z $.
  $d A z $.
  $d B z $.
  $d P z $.
  $d F z $.
  $d I z $.
  $d ph z $.
  ppfimad.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + (
    y ^ 2 ) ) < 9 ) } $.
  ppfimad.f $e |- F = ( w e. P |-> { <. 1 , ( 1st ` w ) >. , <. 2 , ( 2nd ` w
    ) >. } ) $.
  ppfimad.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR
    ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
    x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
    ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
  ppfimad.a $e |- ( ph -> A e. P ) $.
  ppfimad.b $e |- ( ph -> B e. P ) $.
$( The image of a disk interval is the entire Euclidean interval since the disk is convex. $)
  ppfimad $p |- ( ph -> ( F " ( A I B ) ) = ( ( F ` A ) ( Itv ` ( EEG ` 2 ) )
    ( F ` B ) ) ) $=
    wph cF cA cB cI co cima cA cF cfv cB cF cfv c2 ceeng cfv citv cfv co wph
      vz cA cB cP cF cI c2 ceeng cfv citv cfv cP c2 cee cfv cF wf1 wph vx vy
      vw cP cF ppfimad.p ppfimad.f ppf1 a1i wph vz cv cP wcel wa vz cv cA cB
      cI co wcel vz cv cF cfv cA cF cfv cB cF cfv c2 ceeng cfv citv cfv co
      wcel wph vz cv cP wcel wa vx vy vw vt cA cB cP vi vj vk cF cI vz cv vs
      ppfimad.p ppfimad.f ppfimad.i wph cA cP wcel vz cv cP wcel ppfimad.a
      adantr wph cB cP wcel vz cv cP wcel ppfimad.b adantr wph vz cv cP wcel
      simpr ppfsegel biimpd ppctsub wph vz cA cF cfv cB cF cfv c2 ceeng cfv
      citv cfv co cF cA cB cI co cima wph vz cv cA cF cfv cB cF cfv c2 ceeng
      cfv citv cfv co wcel vz cv cF cA cB cI co cima wcel wph vz cv cA cF cfv
      cB cF cfv c2 ceeng cfv citv cfv co wcel wa vx vy vw vt cA cB cP vi vj
      vk cF cI vz cv vs ppfimad.p ppfimad.f ppfimad.i wph cA cP wcel vz cv cA
      cF cfv cB cF cfv c2 ceeng cfv citv cfv co wcel ppfimad.a adantr wph cB
      cP wcel vz cv cA cF cfv cB cF cfv c2 ceeng cfv citv cfv co wcel
      ppfimad.b adantr wph vz cv cA cF cfv cB cF cfv c2 ceeng cfv citv cfv co
      wcel wa cA cF cfv cB cF cfv vz cv wph vz cv cA cF cfv cB cF cfv c2
      ceeng cfv citv cfv co wcel wa vx vy vw cA cP cF ppfimad.f wph cA cP
      wcel vz cv cA cF cfv cB cF cfv c2 ceeng cfv citv cfv co wcel ppfimad.a
      adantr ppfimad.p ppfcl wph vz cv cA cF cfv cB cF cfv c2 ceeng cfv citv
      cfv co wcel wa vx vy vw cB cP cF ppfimad.f wph cB cP wcel vz cv cA cF
      cfv cB cF cfv c2 ceeng cfv citv cfv co wcel ppfimad.b adantr ppfimad.p
      ppfcl wph vz cv cA cF cfv cB cF cfv c2 ceeng cfv citv cfv co wcel simpr
      ppeecl wph vz cv cA cF cfv cB cF cfv c2 ceeng cfv citv cfv co wcel wa
      vz cv cA cF cfv cB cF cfv c2 ceeng cfv citv cfv co wcel cc0 vs cv cle
      wbr cc0 vt cv cle wbr vs cv vt cv caddc co c1 wceq w3a vs cv cA c1st
      cfv cmul co vt cv cB c1st cfv cmul co caddc co c1 vz cv cfv wceq vs cv
      cA c2nd cfv cmul co vt cv cB c2nd cfv cmul co caddc co c2 vz cv cfv
      wceq wa wa vt cr wrex vs cr wrex wph vz cv cA cF cfv cB cF cfv c2 ceeng
      cfv citv cfv co wcel simpr wph vz cv cA cF cfv cB cF cfv c2 ceeng cfv
      citv cfv co wcel wa vx vy vw vt cA cB cP cF vz cv vs ppfimad.p
      ppfimad.f wph cA cP wcel vz cv cA cF cfv cB cF cfv c2 ceeng cfv citv
      cfv co wcel ppfimad.a adantr wph cB cP wcel vz cv cA cF cfv cB cF cfv
      c2 ceeng cfv citv cfv co wcel ppfimad.b adantr wph vz cv cA cF cfv cB
      cF cfv c2 ceeng cfv citv cfv co wcel wa cA cF cfv cB cF cfv vz cv wph
      vz cv cA cF cfv cB cF cfv c2 ceeng cfv citv cfv co wcel wa vx vy vw cA
      cP cF ppfimad.f wph cA cP wcel vz cv cA cF cfv cB cF cfv c2 ceeng cfv
      citv cfv co wcel ppfimad.a adantr ppfimad.p ppfcl wph vz cv cA cF cfv
      cB cF cfv c2 ceeng cfv citv cfv co wcel wa vx vy vw cB cP cF ppfimad.f
      wph cB cP wcel vz cv cA cF cfv cB cF cfv c2 ceeng cfv citv cfv co wcel
      ppfimad.b adantr ppfimad.p ppfcl wph vz cv cA cF cfv cB cF cfv c2 ceeng
      cfv citv cfv co wcel simpr ppeecl ppfseg mpbid ppfrev ex ssrdv eqssd $.
$}

${
  $d x y w i j k s t p q $.
  $d w P $.
  $d i P $.
  $d j P $.
  $d k P $.
  $d s P $.
  $d t P $.
  $d p P $.
  $d q P $.
  $d s F $.
  $d t F $.
  $d p F $.
  $d q F $.
  $d p I $.
  $d q I $.
  ppfima.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + (
    y ^ 2 ) ) < 9 ) } $.
  ppfima.f $e |- F = ( w e. P |-> { <. 1 , ( 1st ` w ) >. , <. 2 , ( 2nd ` w
    ) >. } ) $.
  ppfima.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR (
    ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
    x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
    ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
$( All disk intervals are carried onto the corresponding intervals of EEG at dimension 2. $)
  ppfima $p |- A. p e. P A. q e. P ( F " ( p I q ) ) = ( ( F ` p ) ( Itv ` (
    EEG ` 2 ) ) ( F ` q ) ) $=
    cF vp cv vq cv cI co cima vp cv cF cfv vq cv cF cfv c2 ceeng cfv citv cfv
      co wceq vp vq cP cP vp cv cP wcel vq cv cP wcel wa vx vy vw vt vp cv vq cv
      cP vi vj vk cF cI vs ppfima.p ppfima.f ppfima.i vp cv cP wcel vq cv cP
      wcel simpl vp cv cP wcel vq cv cP wcel simpr ppfimad rgen2 $.
$}
