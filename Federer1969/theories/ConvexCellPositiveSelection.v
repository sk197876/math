(** Federer (1969), 4.1.32, p. 393: discard
    zero common multiplicities and reverse cells with
    a negative multiplicity, preserving the exact
    current and mass sums and the original lower-
    plane intersection condition. The finite index
    is reindexed by its existing enumeration, which
    also handles an empty family without choosing a
    point or cell.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AffineSubspaceSpace SmoothCompactSet CurrentSpaces
  CurrentSupportGeometry CurrentMassSealed CurrentMassBasic
  CurrentFiniteMassHomogeneity PolyhedralConvexCellDefinitions
  PolyhedralCellDecompositionUP OrientedConvexCellGeometry OrientedConvexCellNegation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ConvexCellPositiveSelection.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation m:=j.+1.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation C:=(@current_space R h2 n Full hFull m).
Local Notation M:=(@CurrentMass.value R h2 n m Full hFull).
Local Notation support:=(@current_support R h2 n Full hFull m).
Variable I:finType.
Variable E:I->C.
Variable K:I->smooth_compact_set hNX Full.
Hypothesis hCell:forall i,@is_oriented_convex_cell R h2 n m (E i).
Hypothesis hSupport:forall i,support (E i) `<=` smooth_compact_carrier (K i).
Hypothesis hIntersections:forall i k,i!=k->
  exists P:set X,@is_affine_subspace_dim R X j P /\
    (smooth_compact_carrier (K i) `&` smooth_compact_carrier (K k)) `<=` P.

(** Source for [real_convex_cell_positive_selection]:
    a finite signed cell family with the original
    exact current and mass sums gives the original
    positive-real-coefficient decomposition of 4.1.32,
    p. 393. Positive degree permits the
    proved literal cell negation. No nonempty-index
    assumption, additional mass hypothesis or modified
    pairwise intersection condition is introduced. *)
Theorem real_convex_cell_positive_selection (b:I->R) (T:C):
  T=\sum_i b i*:E i->M T=(\sum_i M (b i*:E i))%E->
  exists q (index:'I_q->I) (S:'I_q->C),
    injective index /\(forall k,b (index k)!=0) /\
    @is_real_convex_cell_decomposition R h2 n j T q
      (fun k=>`|b (index k)|) S.
Proof.
move=>hValue hMass.
pose active:pred I:=fun i=>b i!=0.
pose q:=#|active|.
pose index (k:'I_q):I:=@enum_val I active k.
pose signed (i:I):C:=if 0<b i then E i else -E i.
pose S (k:'I_q):C:=signed (index k).
have hIndex:injective index:=@enum_val_inj I active.
have hActive k:b (index k)!=0:=@enum_valP I active k.
have hFinite i:(M (E i)< +oo)%E.
  exact:(@oriented_convex_cell_finite_mass R h2 n m (E i) (hCell i)).
have hSignedCell i:@is_oriented_convex_cell R h2 n m (signed i).
  rewrite /signed;case hPositive:(0<b i);first exact:hCell i.
  exact:(@oriented_convex_cell_negate R h2 n j (E i) (hCell i)).
have hSignedSupport i:support (signed i) `<=` smooth_compact_carrier (K i).
  rewrite /signed;case hPositive:(0<b i);first exact:(@hSupport i).
  have h:=@current_support_linear_subset R h2 n m Full hFull (K i)
    (-1) (E i) 0 (@hSupport i) (@current_support_zero_subset R h2 n m Full hFull (K i)).
  by rewrite addr0 scaleN1r in h.
have hSignedMass i:M (signed i)=M (E i).
  rewrite /signed;case:(0<b i)=>//.
  exact:(@current_finite_mass_negate R h2 n m Full hFull (E i) (hFinite i)).
have hTerm i:b i*:E i=`|b i|*:signed i.
  rewrite /signed;case hPositive:(0<b i).
  - by rewrite (ger0_norm (ltW hPositive)).
  - have hNonpositive:b i<=0 by rewrite leNgt hPositive.
    by rewrite (ler0_norm hNonpositive) scalerN scaleNr opprK.
have hCurrentFilter:(\sum_i b i*:E i)=\sum_(i in active) b i*:E i.
  rewrite [RHS]big_mkcond;apply:eq_bigr=>i _.
  change (b i*:E i = if b i!=0 then b i*:E i else 0).
  case hZero:(b i==0);last by [].
  by rewrite (eqP hZero) scale0r.
have hSizes i:exists a:R,M (E i)=a%:E.
  have[a [_ hA]]:=@current_finite_mass_value R h2 n m Full hFull (E i) (hFinite i).
  by exists a.
have[a hA]:=choice hSizes.
have hWeightedMass i:M (b i*:E i)=(`|b i|*a i)%:E.
  rewrite (@current_finite_mass_homogeneous R h2 n m Full hFull (E i) (b i) (hFinite i))
    (hA i);exact:esym (EFinM _ _).
have hOriginalRealMass:M T=(\sum_i `|b i|*a i)%:E.
  rewrite hMass;transitivity (\sum_i (`|b i|*a i)%:E)%E.
  - apply:eq_bigr=>i _;exact:hWeightedMass i.
  - by rewrite -sumEFin.
have hRealFilter:(\sum_i `|b i|*a i)=\sum_(i in active) `|b i|*a i.
  rewrite [RHS]big_mkcond;apply:eq_bigr=>i _.
  change (`|b i|*a i = if b i!=0 then `|b i|*a i else 0).
  case hZero:(b i==0);last by [].
  by rewrite (eqP hZero) normr0 mul0r.
have hNewMass:(\sum_(k<q) `|b (index k)|%:E*M (S k))%E=
    (\sum_(k<q) `|b (index k)|*a (index k))%:E.
  transitivity (\sum_(k<q) (`|b (index k)|*a (index k))%:E)%E.
  - apply:eq_bigr=>k _;rewrite /S hSignedMass hA;exact:esym (EFinM _ _).
  - by rewrite -sumEFin.
exists q,index,S;split;first exact:hIndex.
split;first exact:hActive.
constructor.
- move=>k;rewrite normr_gt0;exact:hActive k.
- move=>k;exact:hSignedCell (index k).
- rewrite hValue hCurrentFilter (big_enum_val (A:=active) (fun i=>b i*:E i)).
  apply:eq_bigr=>k _;exact:hTerm (index k).
- rewrite hOriginalRealMass hNewMass hRealFilter
    (big_enum_val (A:=active) (fun i=>`|b i|*a i)).
  reflexivity.
- move=>i k hik.
  have hDifferent:index i!=index k by rewrite (inj_eq hIndex).
  have[P [hP hIn]]:=@hIntersections (index i) (index k) hDifferent.
  exists P;split;first exact:hP.
  move=>x [hSi hSk];apply:hIn;split.
  + exact:hSignedSupport (index i) x hSi.
  + exact:hSignedSupport (index k) x hSk.
Qed.

(** Source for [integral_convex_cell_positive_selection]:
    integer common multiplicities yield positive
    natural-number coefficients in the same actual
    cell decomposition, exactly 4.1.32, p. 393.
    The norm of an embedded integer is its
    natural absolute value. The real selection law
    supplies every current, mass and support clause;
    no arithmetic convention changes the cells. *)
Theorem integral_convex_cell_positive_selection (z:I->int) (T:C):
  T=\sum_i (z i)%:~R*:E i->M T=(\sum_i M ((z i)%:~R*:E i))%E->
  exists q (r:'I_q->nat) (S:'I_q->C),
    @is_integral_convex_cell_decomposition R h2 n j T q r S.
Proof.
move=>hValue hMass.
have[q [index [S [hIndex [hActive hReal]]]]]:=
  @real_convex_cell_positive_selection (fun i=>(z i)%:~R) T hValue hMass.
pose r (k:'I_q):nat:=absz (z (index k)).
have hCoefficient k:(r k)%:R=`|(z (index k))%:~R:R|.
  by rewrite /r natr_absz intr_norm.
case:hReal=>hPositive hMember hCurrent hMassSum hPair.
exists q,r,S;constructor.
- move=>k;have h:0<((r k)%:R:R) by rewrite (hCoefficient k);exact:hPositive k.
  by rewrite ltr0n in h.
- exact:hMember.
- apply:(eq_trans hCurrent);apply:eq_bigr=>k _.
  by rewrite hCoefficient.
- apply:(eq_trans hMassSum);apply:eq_bigr=>k _.
  by rewrite hCoefficient.
- exact:hPair.
Qed.
End ConvexCellPositiveSelection.
