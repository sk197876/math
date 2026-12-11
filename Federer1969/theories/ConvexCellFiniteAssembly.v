(** Federer (1969), 4.1.32, p. 393: assemble
    the finite positive-cell families on distinct
    containing planes. The dependent finite index
    retains every original coefficient and cell;
    the final ordinal enumeration permits empty
    families. Finite masses are converted to
    real sums before reindexing, so no
    unrestricted associativity of extended-real addition
    is assumed.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import PolyhedralConvexCellDefinitions Hom AffineSubspaceSpace RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentSupportGeometry CurrentMassSealed CurrentMassBasic
  PolyhedralCellDecompositionUP OrientedConvexCellGeometry AffinePlaneIntersectionSubplane.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ConvexCellFiniteAssembly.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation m:=j.+1.
Local Notation Full:=(fun _:R_n R n=>True).
Local Notation hFull:=(fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R
  (R_n R n) (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation C:=(@current_space R h2 n Full hFull m).
Local Notation M:=(@CurrentMass.value R h2 n m Full hFull).
Local Notation support:=(@current_support R h2 n Full hFull m).
Variable I:finType.
Variable A:I->set (R_n R n).
Hypothesis hPlane:forall i,@is_affine_subspace_dim R (R_n R n) m (A i).
Hypothesis hDistinct:injective A.
Variable P:I->C.
Variable q:I->nat.
Variable r:forall i,'I_(q i)->R.
Variable E:forall i,'I_(q i)->C.
Arguments r : clear implicits.
Arguments E : clear implicits.
Hypothesis hLaw:forall i,@is_real_convex_cell_decomposition R h2 n j
  (P i) (q i) (r i) (E i).
Hypothesis hSupport:forall i k,support (E i k) `<=` A i.
Local Notation J:=([the finType of {i:I & 'I_(q i)}]).
Local Notation a:=(fun z:J=>r (tag z) (tagged z)).
Local Notation H:=(fun z:J=>E (tag z) (tagged z)).

(** Source for [convex_cell_finite_plane_assembly]:
    flatten the exact original positive-real cell
    decompositions on distinct containing planes,
    preserving the current, mass and lower-plane
    intersection clauses of 4.1.32, p. 393.
    The returned enumeration keeps coefficient
    identities available for the integral version. *)
Theorem convex_cell_finite_plane_assembly (T:C):
  T=\sum_i P i->M T=(\sum_i M (P i))%E->
  exists N (index:'I_N->J),injective index /\
    @is_real_convex_cell_decomposition R h2 n j T N
      (fun k=>a (index k)) (fun k=>H (index k)).
Proof.
move=>hValue hMass.
have hMember z:@is_oriented_convex_cell R h2 n m (H z).
  case:(hLaw (tag z))=>_ hMembers _ _ _;exact:hMembers (tagged z).
have hPositive z:0<a z.
  case:(hLaw (tag z))=>hPositive _ _ _ _;exact:hPositive (tagged z).
have hMassFinite z:(M (H z)< +oo)%E.
  exact:(@oriented_convex_cell_finite_mass R h2 n m (H z) (hMember z)).
have hRealValues z:exists b:R,M (H z)=b%:E.
  have[b [_ hb]]:=@current_finite_mass_value R h2 n m Full hFull (H z) (hMassFinite z).
  by exists b.
have[b hb]:=choice hRealValues.
have hFlatValue:T=\sum_(z:J) a z*:H z.
  rewrite hValue.
  transitivity (\sum_i \sum_(k<q i) r i k*:E i k).
  - apply:eq_bigr=>i _;case:(hLaw i)=>_ _ hCurrent _ _;exact:hCurrent.
  - by rewrite sig_big_dep /=.
have hRealPiece i:M (P i)=
    (\sum_(k<q i) r i k*b (@Tagged I i (fun i=>'I_(q i)) k))%:E.
  case:(hLaw i)=>_ _ _ hMassPiece _;rewrite hMassPiece.
  transitivity (\sum_(k<q i)
    (r i k*b (@Tagged I i (fun i=>'I_(q i)) k))%:E)%E.
  - apply:eq_bigr=>k _.
    rewrite (hb (@Tagged I i (fun i=>'I_(q i)) k)).
    exact:esym (EFinM _ _).
  - by rewrite -sumEFin.
have hFlatMass:M T=(\sum_(z:J) a z*b z)%:E.
  rewrite hMass.
  transitivity (\sum_i
    (\sum_(k<q i) r i k*b (@Tagged I i (fun i=>'I_(q i)) k))%:E)%E.
  - apply:eq_bigr=>i _;exact:hRealPiece i.
  - rewrite sumEFin; congr (_%:E).
    rewrite sig_big_dep /=; apply:eq_bigr=>[[i k]] _; reflexivity.
have hPair:forall z w:J,z!=w->exists B:set (R_n R n),
    @is_affine_subspace_dim R (R_n R n) j B /\
    (support (H z) `&` support (H w)) `<=` B.
  move=>[i k] [i0 l] hDifferent.
  case:(eqVneq i i0)=>[hSame|hOther].
  - subst i0.
    have hKL:k!=l.
      apply/eqP=>hKL;subst l;by rewrite eqxx in hDifferent.
    case:(hLaw i)=>_ _ _ _ hPairs;exact:hPairs k l hKL.
  - have hPlanesDifferent:A i<>A i0.
      move=>he;have hi:i = i0:=@hDistinct _ _ he;by rewrite hi eqxx in hOther.
    have[B [hB hIn]]:=@affine_plane_intersection_subplane R n j
      (A i) (A i0) (hPlane i) (hPlane i0) hPlanesDifferent.
    exists B;split;first exact:hB.
    move=>x [hx hy];apply:hIn;split.
    + exact:(@hSupport i k x hx).
    + exact:(@hSupport i0 l x hy).
pose N:=#|J|.
pose index:'I_N->J:=enum_val.
exists N,index;split;first exact:enum_val_inj.
constructor.
- move=>k;exact:hPositive (index k).
- move=>k;exact:hMember (index k).
- by rewrite hFlatValue (big_enum_val (A:=predT) (fun z:J=>a z*:H z)).
- rewrite hFlatMass (big_enum_val (A:=predT) (fun z:J=>a z*b z)).
  transitivity (\sum_(k<N) (a (index k)*b (index k))%:E)%E.
  + by rewrite -sumEFin.
  + apply:eq_bigr=>k _;rewrite hb;exact:EFinM _ _.
- move=>k l hDifferent;apply:hPair.
  by rewrite (inj_eq (@enum_val_inj J predT)).
Qed.
End ConvexCellFiniteAssembly.
