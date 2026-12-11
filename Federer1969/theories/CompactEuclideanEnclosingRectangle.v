(** Federer (1969), 4.1.32, p. 393: compact W
    lies in an ordered open coordinate box. Reuse the preceding
    norm bound for a continuous identity map and the exact old
    scalar rectangle coordinates. The closed box will index the
    starting current.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormCompactFunctionBound
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCoordinateMetric CurrentOpenIdentitySmooth
  OrientedRectangleDomain ScalarSegmentFactors ScalarRectangleBox
  ScalarRectangleBoxCoordinates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [compact_euclidean_strict_coordinate_bound]: an
    open coordinate rectangle contains the compact original W,
    supporting the enclosing-box step of 4.1.32, p. 393.
    Empty W and zero ambient dimension require no point choice. *)
Theorem compact_euclidean_strict_coordinate_bound (R:realType) m
    (W:set (R_n R m)):
  @compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R m))) W->
  exists r:R,0<r /\forall x,W x->forall i:'I_m,-r<x i<r.
Proof.
move=>hCompact.
pose X:=R_n R m;pose N:=inner_norm (@euclidean_inner_productP R m).
pose hN:=inner_norm_real_norm (@euclidean_inner_productP R m).
pose Full:set X:=fun _=>True.
pose hFull:=fun (x:X) (_:True)=>@norm_full_domain_interior R X N x.
have[M [hM hBound]]:=@norm_class_zero_compact_bounded R X X N N hN hN
  Full W (fun x=>x) hCompact (fun _ _=>Logic.I)
  (norm_class_continuous (@current_open_identity_smooth R m Full hFull 0%N)).
exists (M+1);split;first by nra.
move=>x hx i.
have hCoordinate:=@euclidean_coordinate_norm_bound R m i x.
have hOriginal:=hBound x hx.
have hWeak : `|x i| <= M := le_trans hCoordinate hOriginal.
have hStep : M < M+1 by lra.
have hAbsolute : `|x i| < M+1 := le_lt_trans hWeak hStep.
by move:hAbsolute;rewrite ltr_norml.
Qed.

(** Source for [scalar_enclosing_rectangle_parameters]: original
    scalar endpoint pairs supply exactly m ordered factors. The
    dimension equality is a proved parameter law, supporting the
    original E^m rectangle in Federer 4.1.32, p. 393. *)
Theorem scalar_enclosing_rectangle_parameters (R:realType) m (r:R):
  0<r->exists f:seq (R*R),
    oriented_rectangle_dimension (@scalar_segment_factors R f)=m /\
    @scalar_rectangle_ordered R f /\
    forall i:'I_(oriented_rectangle_dimension (@scalar_segment_factors R f)),
      nth (0,0) f (val i)=(-r,r).
Proof.
move=>hr;exists (nseq m (-r,r));split.
- by rewrite scalar_rectangle_dimension size_nseq.
- split.
  + rewrite /scalar_rectangle_ordered all_nseq /=.
    have hOrder:-r<r by nra.
    by rewrite hOrder orbT.
  + move=>i;rewrite nth_nseq.
    have hi:(i<m)%N.
      have hCount : (oriented_rectangle_dimension (scalar_segment_factors (nseq m (-r, r))) <= m)%N by rewrite scalar_rectangle_dimension size_nseq.
      exact: leq_trans (ltn_ord i) hCount.
    by rewrite hi.
Qed.
