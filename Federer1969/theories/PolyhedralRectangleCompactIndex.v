(** Federer (1969), 4.1.32, p. 393: an enclosing
    ordered coordinate rectangle supplies a starting integral
    polyhedral current. Its compact index is the closed rectangle,
    and its literal current is E^m restricted to the old open
    rectangle. Reuse the existing factorial simplex decomposition.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric InnerConvex HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueHaar
  EuclideanDistributionMeasureContext SmoothCompactSet CurrentSpaces
  OrientedRectangleDomain ScalarSegmentFactors ScalarRectangleBox
  CurrentScalarRectangleVertex ScalarRectangleBoxMeasurable
  EuclideanCharacteristicRestriction PolyhedralCurrentAlgebra
  PolyhedralScalarRectangles.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [scalar_rectangle_closed_carrier]: the closed
    coordinate rectangle used to index the enclosing current in
    Federer 4.1.32, p. 393. Its original endpoint order is kept. *)
Definition scalar_rectangle_closed_carrier (R:realType) (f:seq (R*R)):
    set (R_n R (oriented_rectangle_dimension (@scalar_segment_factors R f))):=
  [set x|forall i,(nth (0,0) f (val i)).1<=x i<=(nth (0,0) f (val i)).2].

(** Source for [scalar_rectangle_closed_compact]: finite closed
    boxes are compact in the actual norm topology of current
    indices, supporting the finite-cut proof of 4.1.32, p. 393. *)
Theorem scalar_rectangle_closed_compact (R:realType) (f:seq (R*R)):
  @compact (real_norm_metric_space (inner_norm_real_norm
    (@euclidean_inner_productP R
      (oriented_rectangle_dimension (@scalar_segment_factors R f)))))
    (@scalar_rectangle_closed_carrier R f).
Proof.
pose d:=oriented_rectangle_dimension (@scalar_segment_factors R f).
pose IT:=inner_metric_space (@euclidean_inner_productP R d).
pose NT:=real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R d)).
pose B:set IT:=@scalar_rectangle_closed_carrier R f.
have hB:compact B:=@euclidean_closed_box_compact R d
  (fun i=>(nth (0,0) f (val i)).1) (fun i=>(nth (0,0) f (val i)).2).
have hImage:(fun x:IT=>(x:NT)) @` B=
    (@scalar_rectangle_closed_carrier R f:set NT).
  apply/seteqP;split=>x hx.
  - by have[y hy <-]:=hx.
  - by exists x.
rewrite -hImage;apply:continuous_compact hB.
exact:continuous_subspaceT (@euclidean_distribution_inner_to_norm R d).
Qed.

(** Source for [scalar_rectangle_closed_index]: the exact closed
    rectangle compact index for its ordered Euclidean current,
    supporting the enclosing-box argument of 4.1.32, p. 393. *)
Definition scalar_rectangle_closed_index (R:realType) (f:seq (R*R)):
  smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R
    (oriented_rectangle_dimension (@scalar_segment_factors R f)))) (fun _=>True):=
  @Build_smooth_compact_set R _ _ _ (fun _=>True)
    (@scalar_rectangle_closed_carrier R f) (fun _ _=>Logic.I)
    (@scalar_rectangle_closed_compact R f).

(** Source for [scalar_rectangle_closed_convex]: the enclosing
    rectangle is convex, so the full original corner hulls stay
    in its exact index, Federer 4.1.32, p. 393. *)
Theorem scalar_rectangle_closed_convex (R:realType) (f:seq (R*R)):
  is_inner_convex (@scalar_rectangle_closed_carrier R f).
Proof.
move=>x y hx hy t ht0 ht1 i.
have[hx0 hx1]:=andP (hx i);have[hy0 hy1]:=andP (hy i).
have h1t:0<=1-t by rewrite subr_ge0.
rewrite !ffunE;apply/andP;split.
- have lower:=lerD (ler_wpM2l h1t hx0) (ler_wpM2l ht0 hy0).
  by rewrite -mulrDl subrK mul1r in lower.
- have upper:=lerD (ler_wpM2l h1t hx1) (ler_wpM2l ht0 hy1).
  by rewrite -mulrDl subrK mul1r in upper.
Qed.

(** Source for [integral_polyhedral_euclidean_rectangle_fixed]:
    the actual Euclidean current of the enclosing ordered open
    rectangle is integral polyhedral with its exact closed box
    index, the starting case of the fifth proposition of
    Federer 4.1.32, p. 393. The empty product remains E^0. *)
Theorem integral_polyhedral_euclidean_rectangle_fixed (R:realType)
    (h2:(1+1:R)!=0) (f:seq (R*R)) (hOrder:@scalar_rectangle_ordered R f):
  @integral_polyhedral_current_class R h2
    (oriented_rectangle_dimension (@scalar_segment_factors R f))
    (oriented_rectangle_dimension (@scalar_segment_factors R f))
    (fun _=>True)
    (fun (x:R_n R (oriented_rectangle_dimension (@scalar_segment_factors R f)))
      (_:True)=>@norm_full_domain_interior R _
        (inner_norm (@euclidean_inner_productP R
          (oriented_rectangle_dimension (@scalar_segment_factors R f)))) x)
    (@scalar_rectangle_closed_index R f)
    (@euclidean_fundamental_restricted_current R h2
      (oriented_rectangle_dimension (@scalar_segment_factors R f))
      (@scalar_rectangle_box R f) (@scalar_rectangle_box_measurable R f)).
Proof.
rewrite -(@scalar_rectangle_full_euclidean_restriction R h2 f hOrder).
apply:(@integral_polyhedral_scalar_rectangle_fixed R h2 f
  (@scalar_rectangle_closed_index R f) (@scalar_rectangle_closed_convex R f)).
move=>x hx i.
have hCount:(oriented_rectangle_dimension (@scalar_segment_factors R f)<=size f)%N
  by rewrite scalar_rectangle_dimension.
have hi:(i<size f)%N:=leq_trans (ltn_ord i) hCount.
have hPair:(nth (0,0) f (val i)).1<(nth (0,0) f (val i)).2.
  exact:(allP hOrder _ (mem_nth (0,0) hi)).
case:(hx i)=>->;apply/andP;split;try exact:lexx;exact:ltW hPair.
Qed.
