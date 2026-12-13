${
  $d x y w i j k s t p q h l a b m n $.
  $d w P $.
  $d i P $.
  $d j P $.
  $d k P $.
  $d s P $.
  $d t P $.
  $d p P $.
  $d q P $.
  $d h P $.
  $d l P $.
  $d a P $.
  $d b P $.
  $d m P $.
  $d n P $.
  $d p I $.
  $d q I $.
  ppdcont.p $e |- P = { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + (
    y ^ 2 ) ) < 9 ) } $.
  ppdcont.i $e |- I = ( i e. P , j e. P |-> { k e. P | E. s e. RR E. t e. RR
    ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t
    x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd
    ` j ) ) ) = ( 2nd ` k ) ) ) } ) $.
$( Tarski continuity for the scaled disk, by the explicit coordinate embedding in EEG at dimension 2. $)
  ppdcont $p |- A. h e. ~P P A. l e. ~P P ( E. a e. P A. m e. h A. n e. l m
    e. ( a I n ) -> E. b e. P A. m e. h A. n e. l b e. ( m I n ) ) $=
    vm vn vl cP vw cP c1 vw cv c1st cfv cop c2 vw cv c2nd cfv cop cpr cmpt cI
      vh vq vp va vb vx vy vw cP vw cP c1 vw cv c1st cfv cop c2 vw cv c2nd
      cfv cop cpr cmpt ppdcont.p vw cP c1 vw cv c1st cfv cop c2 vw cv c2nd
      cfv cop cpr cmpt eqid ppf1 vx vy vw vt cP vi vj vk vw cP c1 vw cv c1st
      cfv cop c2 vw cv c2nd cfv cop cpr cmpt cI vs vq vp ppdcont.p vw cP c1
      vw cv c1st cfv cop c2 vw cv c2nd cfv cop cpr cmpt eqid ppdcont.i ppfima
      ppctmap2i $.
$}
