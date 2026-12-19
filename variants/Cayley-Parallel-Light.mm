$( Five points and the parallel postulate.  Model separation in Tarski geometry.
   Mathematical construction by Mingli Yuan.  Original formal proofs by the
   Codex proof team.  Consumer assembly and checks by OpenAI Codex.
   Load the pinned set.mm and the native hyperbolic-cayley-model package first.
   set.mm 4117c0ced28d4395f52d6f28021dbd4e7ee37e20
   hyperbolic-cayley-model 1deb9b5b2ef8ecbfe5283bc8f139fad33b54f873
   Source proofs from parallel-postulate ce0b6a6e669f4dae51105e7c76a1cd24204f99f1.
   The package supplies ppflatg, ppkleing and ppkleinnot.  No new axiom. $)

$( The two-dimensional Euclidean structure satisfies A10. $)
ppflatge $p |- ( EEG ` 2 ) e. TarskiGE $=
    c2 cn wcel c2 ceeng cfv cstrkge wcel 2nn c2 eengtrkge ax-mp $.

$( Use the same flat structure for both predicates. $)
ppflatboth $p |- ( ( EEG ` 2 ) e. TarskiG /\ ( EEG ` 2 ) e. TarskiGE ) $=
  ( wcel c2 ceeng cfv cstrkg cstrkge pm3.2i ppflatg ppflatge )
  BCDZEAJFAHIG $.

$( The flat witness lies in the intersection. $)
ppflatin $p |- ( EEG ` 2 ) e. ( TarskiG i^i TarskiGE ) $=
  ( cstrkg cstrkge wcel c2 ceeng cfv cin elin mpbir ppflatboth wa )
  DEFZABGCLACLBCKJLABHI $.

$( The intersection is nonempty. $)
ppflatne $p |- ( TarskiG i^i TarskiGE ) =/= (/) $=
    c2 ceeng cfv cstrkg cstrkge cin ppflatin ne0ii $.

${
$d x y i j k s t f g h l m u v a b c $.
$( Pair the two judgments on one Klein structure before applying eldif. $)
ppkleinmem $p |- ( { <. ( Base ` ndx ) , { <. x , y >. | ( x e. RR /\ y e.
    RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } >. , <. ( dist ` ndx ) , ( i e. {
    <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } ,
    j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) <
    9 ) } |-> ( ( ( 9 - ( ( ( 1st ` i ) x. ( 1st ` j ) ) + ( ( 2nd ` i ) x. (
    2nd ` j ) ) ) ) ^ 2 ) / ( ( 9 - ( ( ( 1st ` i ) x. ( 1st ` i ) ) + ( (
    2nd ` i ) x. ( 2nd ` i ) ) ) ) x. ( 9 - ( ( ( 1st ` j ) x. ( 1st ` j ) )
    + ( ( 2nd ` j ) x. ( 2nd ` j ) ) ) ) ) ) ) >. , <. ( Itv ` ndx ) , ( i e.
    { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) }
    , j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) )
    < 9 ) } |-> { k e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) +
    ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s +
    t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) ) = ( 1st `
    k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd ` k ) ) )
    } ) >. } sSet <. ( LineG ` ndx ) , ( f e. { <. x , y >. | ( x e. RR /\ y
    e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , g e. ( { <. x , y >. | ( x
    e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } \ { f } ) |-> { h
    e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9
    ) } | ( h e. ( f ( i e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2
    ) + ( y ^ 2 ) ) < 9 ) } , j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ (
    ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } |-> { k e. { <. x , y >. | ( x e. RR /\ y
    e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0
    <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. (
    1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j
    ) ) ) = ( 2nd ` k ) ) ) } ) g ) \/ f e. ( h ( i e. { <. x , y >. | ( x e.
    RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } , j e. { <. x , y >. |
    ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } |-> { k e. { <.
    x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9 ) } | E.
    s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ ( s + t ) = 1 ) /\ ( ( ( s x.
    ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) ) = ( 1st ` k ) /\ ( ( s x. ( 2nd `
    i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd ` k ) ) ) } ) g ) \/ g e. ( f ( i
    e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2 ) ) < 9
    ) } , j e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2 ) + ( y ^ 2
    ) ) < 9 ) } |-> { k e. { <. x , y >. | ( x e. RR /\ y e. RR /\ ( ( x ^ 2
    ) + ( y ^ 2 ) ) < 9 ) } | E. s e. RR E. t e. RR ( ( 0 <_ s /\ 0 <_ t /\ (
    s + t ) = 1 ) /\ ( ( ( s x. ( 1st ` i ) ) + ( t x. ( 1st ` j ) ) ) = (
    1st ` k ) /\ ( ( s x. ( 2nd ` i ) ) + ( t x. ( 2nd ` j ) ) ) = ( 2nd ` k
    ) ) ) } ) h ) ) } ) >. ) e. ( TarskiG \ TarskiGE ) $=
  ( co cmul cfv cv wcel caddc c9 cnx cop cr cstrkge c1st c2 c2nd cexp cmin cmpo
  cstrkg wa wbr wceq cc0 cdif cle crab w3a wrex c1 cbs cdiv cds citv clng clt
  copab csn csts ctp eldif mpbir neli pm3.2i ppkleing ppkleinnot w3o wn )
  RUSMANZTOBNZTOVQUCUEKVRUCUEKPKQVDUJUPABVEZSRVAMGHVSVSQGNZUBMZHNZUBMZLKVTUDMZWB
  UDMZLKPKUFKUCUEKQWAWALKWDWDLKPKUFKQWCWCLKWEWELKPKUFKLKUTKUGSRVBMGHVSVSULJNZUNU
  JULCNZUNUJWFWGPKURUKUPWFWALKWGWCLKPKINZUBMUKWFWDLKWGWELKPKWHUDMUKUIUICTUQJTUQI
  VSUOUGZSVHRVCMDEVSVSDNZVFUMFNZWJENZWIKOWJWKWLWIKOWLWJWKWIKOVOFVSUOUGSVGKZUHUAU
  MOWMUHOZWMUAOVPZUIWNWOABCDEFGHIJVMWMUAABCDEFGHIJVNVKVLWMUHUAVIVJ $.
$( The difference has a witness. $)
ppnegative $p |- ( TarskiG \ TarskiGE ) =/= (/) $=
  ( co cmul cfv cv caddc wcel c9 cnx cop cr vi vj c1st c2 c2nd cexp cmin cmpo vf
  vg vh vk vs vt vx vy wbr wceq cc0 cdif cle crab w3a wa wrex c1 cbs cdiv cds
  citv clng clt copab csn cstrkg cstrkge csts ctp ne0ii ppkleinmem w3o )
  HUQCUEDZJFUFDZJFVLNPAVMNPAEAGVBUGUMUEUFVCZIHUSCKLVNVNGKDZMCZLDZMCZBAVOOCZVQOCZ
  BAEAQANPAGVPVPBAVSVSBAEAQAGVRVRBAVTVTBAEAQABAURARIHUTCKLVNVNUIUCDZUKUGUIUDDZUK
  UGWAWBEAUPUHUMWAVPBAWBVRBAEAUBDZMCUHWAVSBAWBVTBAEAWCOCUHUNUNUDJUOUCJUOUBVNULRZ
  IVHHVACSTVNVNSDZVDUJUADZWETDZWDAFWEWFWGWDAFWGWEWFWDAFVKUAVNULRIVGAVEVFUJUEUFUD
  STUAKLUBUCVJVI $.
$( The two model classes are both inhabited. $)
ppindep $p |- ( ( TarskiG i^i TarskiGE ) =/= (/) /\ ( TarskiG \ TarskiGE )
    =/= (/) ) $=
    cstrkg cstrkge cin c0 wne cstrkg cstrkge cdif c0 wne ppflatne ppnegative
      pm3.2i $.
$}
