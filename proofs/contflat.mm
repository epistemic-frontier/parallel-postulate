${
  $d D a $.  $d D b $.  $d D t $.  $d D x $.  $d D y $.
  $d a b $.  $d a ph $.  $d a s $.  $d a t $.  $d a x $.  $d a y $.
  $d b s $.  $d b t $.  $d b x $.  $d b y $.
  $d ph s $.  $d ph t $.  $d ph x $.  $d ph y $.
  $d s t $.  $d s x $.  $d s y $.
  $d t x $.  $d t y $.
  $d x y $.
  ppctflat.sub $e |- ( ph -> D C_ ( EE ` 2 ) ) $.
  ppctflat.conv $e |- ( ( ph /\ ( x e. D /\ y e. D ) ) -> ( x ( Itv ` ( EEG `
    2 ) ) y ) C_ D ) $.
  $( A11 on a convex subset of the Euclidean coordinate plane with its ambient
    intervals. Only inclusion and segment closure are needed. $)
  ppctflat $p |- ( ph -> A. s e. ~P D A. t e. ~P D ( E. a e. D A. x e. s A. y
    e. t x e. ( a ( Itv ` ( EEG ` 2 ) ) y ) -> E. b e. D A. x e. s A. y e. t b
    e. ( x ( Itv ` ( EEG ` 2 ) ) y ) ) ) $=
    wph vx vy vt cD c2 cee cfv c2 ceeng cfv c2 ceeng cfv citv cfv vs va vb
      ppflatbase c2 ceeng cfv citv cfv eqid c2 ceeng cfv cstrkg wcel wph
      ppflatg a1i ppctflat.sub ppctflat.conv ppcontinuity $.
$}
