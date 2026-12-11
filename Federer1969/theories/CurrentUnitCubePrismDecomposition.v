(** Federer (1969), 4.1.32, p. 393: recover
    the original simplex/cell normalization from the preceding
    rectangular prism formula of 4.1.11, p. 366.
    Retain one increasing-coordinate simplex with coefficient
    one. Every other summand has a reversed coordinate
    order and can later be removed by a closed cut.
    This strengthens only the geometric account of the
    old finite decomposition; no current is reconstructed.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals.
From Federer Require Import Biorthogonal
  Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanOneCoordinate EuclideanBlockCoordinates
  CurrentSpaces CurrentDirac OrientedRectangleDomain ScalarSegmentFactors
  CurrentScalarRectangle EuclideanFundamentalCurrentPoint
  OrientedSimplexCurrentSealed OrientedSimplexCurrentLaws OrientedSimplexCurrentLowDegrees
  CurrentCartesianPointInclusion CurrentAmbientCartesianProduct CurrentAmbientProductFiniteSums
  CurrentPrismVerticesSealed CurrentSimplexPrism CubePathPrismGeometry
  IncreasingCubeVertices.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CurrentUnitCubePrismDecomposition.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Local Notation D:=(fun f=>oriented_rectangle_dimension (@scalar_segment_factors R f)).
Local Notation F:=(fun n m (v:'I_(m.+1)->R_n R n)=>
  @OrientedSimplexCurrent.value R h2 n m v).

(** Source for [current_unit_cube_distinguished_simplex_decomposition]:
    the actual original unit rectangle has a finite signed
    simplex sum with one coefficient-one increasing coordinate
    path; every other summand has an inverted coordinate
    order. This is the original 4.1.11 prism induction,
    p. 366, used for the literal cell identification in
    4.1.32, p. 393. Empty products and every original
    vertex order remain; no positivity of arbitrary signs
    or unit-simplex density is assumed. *)
Theorem current_unit_cube_distinguished_simplex_decomposition (f:seq (R*R)):
  all (fun a=>a==(0,1)) f->
  exists I:finType,exists distinguished:I,exists c:I->R,
    exists v:I->'I_((D f).+1)->R_n R (D f),
    @current_scalar_rectangle R h2 f=\sum_(r:I) c r*:F (D f) (D f) (v r) /\
    c distinguished= 1 /\is_increasing_cube_vertices (v distinguished) /\
    (forall r:I,(0<D f)%N->is_leading_unit_cube_path (v r)) /\
    forall r:I,r!=distinguished->exists a b:'I_(D f),
      (a<b)%N /\forall k,v r k a<=v r k b.
Proof.
elim:f=>[|a [|b t] ih] hAll.
- exists [the finType of 'I_1],ord0,(fun _=>(1:R)),(fun _ _=>0).
  split.
  + rewrite current_scalar_rectangle_empty euclidean_fundamental_current_point
      big_ord_recl big_ord0 addr0 scale1r oriented_simplex_current_point.
    by [].
  + split;first by [].
    split.
    * by move=>r i;have:=ltn_ord i;rewrite ltn0.
    * split.
      -- by move=>r hPositive;rewrite scalar_rectangle_dimension /= in hPositive.
      -- move=>r hOther;by rewrite (ord1 r) eqxx in hOther.
- move/andP:hAll=>[/eqP hUnit _];subst a.
  pose w:'I_2->R_n R 1%N:=ordinal_cons (@euclidean_one_embed R 0)
    (fun _:'I_1=>@euclidean_one_embed R 1).
  have hIncreasing:is_increasing_cube_vertices w.
    move=>r i;rewrite (ord1 i);case:(unliftP ord0 r)=>[s ->|->].
    * rewrite /w ordinal_consS /euclidean_one_embed ffunE.
      have hPositive:(0<lift ord0 s)%N by change (is_true (0<s.+1)%N);exact:ltn0Sn.
      by rewrite hPositive.
    * by rewrite /w ordinal_cons0 /euclidean_one_embed ffunE ltn0.
  exists [the finType of 'I_1],ord0,(fun _=>(1:R)),(fun _=>w).
  split.
  + rewrite current_scalar_rectangle_single big_ord_recl big_ord0 addr0 scale1r.
    have hSegment:=@oriented_simplex_current_segment R h2 1%N w
      (fun (s:R) (_:s\in `[0,1])=>Logic.I).
    by rewrite /w ordinal_cons0 ordinal_consS in hSegment;rewrite -hSegment.
  + split;first by [].
    split;first exact:hIncreasing.
    split.
    * move=>r _;exact:increasing_cube_vertices_leading (ltn0Sn 0) hIncreasing.
    * move=>r hOther;by rewrite (ord1 r) eqxx in hOther.
- move/andP:hAll=>[/eqP hUnit hTailUnit];subst a.
  have[I [e [c [v [hRectangle [hCoefficient [hIncreasing [hLeading hOther]]]]]]]]:=
    ih hTailUnit.
  pose J:finType:=[the finType of (I*'I_((D (b::t)).+1))%type].
  pose Lower:=@current_cartesian_point_inclusion R 1%N (D (b::t))
    (@euclidean_one_embed R 0).
  pose Upper:=@current_cartesian_point_inclusion R 1%N (D (b::t))
    (@euclidean_one_embed R 1).
  pose P (r:J):'I_((D (b::t)).+2)->R_n R (D ((0,1)::b::t)):=
    @CurrentPrismVertices.value (R_n R (D (b::t))) (R_n R (D ((0,1)::b::t)))
      Lower Upper (D (b::t)) (v r.1) r.2.
  pose coefficients (r:J):=c r.1*(-1:R)^+(val r.2).
  have hPositiveTail:(0<D (b::t))%N by rewrite scalar_rectangle_dimension /=.
  exists J,(e,ord0),coefficients,P;split.
  + rewrite current_scalar_rectangle_attach hRectangle
      current_ambient_product_second_weighted_sum.
    transitivity (\sum_(r:I) \sum_(s<(D (b::t)).+1)
      (c r*(-1:R)^+s)*:F (D ((0,1)::b::t)) (D ((0,1)::b::t)) (P (r,s))).
    * apply:eq_bigr=>r _.
      rewrite (@current_simplex_prism_formula R h2 (D (b::t)) 1%N (D (b::t))
        (@euclidean_one_embed R 0) (@euclidean_one_embed R 1) (v r)) scaler_sumr.
      apply:eq_bigr=>s _;exact:scalerA.
    * by rewrite pair_bigA.
  + split.
    * by rewrite /coefficients hCoefficient expr0 mulr1.
    * split.
      -- exact:(@increasing_cube_vertices_prism_zero R (D (b::t)) (v e) hIncreasing).
      -- split.
         ++ move=>r _.
            exact:(@cube_prism_leading_coordinate R (D (b::t)) (v r.1)
              (hLeading r.1 hPositiveTail) r.2).
         ++ move=>[r s] hDifferent /=.
            case:(eqVneq r e)=>[hEqual|hNotEqual].
            ** subst r.
               have hSecond:s!=ord0.
                 apply/eqP=>hS;by rewrite hS eqxx in hDifferent.
               have[i hInversion]:=@cube_prism_positive_insertion_inversion R
                 (D (b::t)) (v e) (hLeading e hPositiveTail) s hSecond.
               exists (lshift (D (b::t)) (ord0:'I_1)),(rshift 1%N i);split.
               --- change (is_true (0<i.+1)%N);exact:ltn0Sn.
               --- exact:hInversion.
            ** have[i [k [hik hInversion]]]:=hOther r hNotEqual.
               exists (rshift 1%N i),(rshift 1%N k);split.
               --- change (is_true (i.+1<k.+1)%N);by rewrite ltnS.
               --- exact:(@cube_prism_lifted_inversion R (D (b::t)) (v r)
                     i k hInversion s).
Qed.
End CurrentUnitCubePrismDecomposition.
