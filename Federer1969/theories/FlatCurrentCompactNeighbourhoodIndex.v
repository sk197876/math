(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.12, p. 368,
    used in 4.1.30, p. 388:
    an actual flat current belongs to every
    compact index that is a neighbourhood of
    its support. This follows from the original
    K-intersect-closure localization and index monotonicity;
    it does not replace the index by the support itself. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentSupportGeometry SmoothCompactSet SmoothCompactClosureIntersection
  FlatCurrentsUP FlatCurrentNeighbourhoodLocalisation CurrentFlatCompactMonotone.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [flat_current_compact_neighbourhood_index]: a
    common compact neighbourhood may index all chart
    currents in 4.1.30, p. 388, by
    the already proved 4.1.12 localization. No
    normality, mass or convexity is required. *)
Theorem flat_current_compact_neighbourhood_index (R:realType)
    (h2:(1+1:R)!=0) n m (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (T:@current_space R h2 n U hU m):
  @is_flat_current R h2 n m U hU T->
  (forall x,@current_support R h2 n U hU m T x->
    @nbhs _ (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) x (smooth_compact_carrier K))->
  @is_flat_current_supported_in R h2 n m U hU K T.
Proof.
move=>[C hC] hNeighbourhood.
pose X:=R_n R n.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose L:=@smooth_compact_closure_intersection R X NX hNX U C (smooth_compact_carrier K).
have hLocal:=@flat_current_neighbourhood_localisation R h2 n m U hU C T
  (smooth_compact_carrier K) hC hNeighbourhood.
have hClosed:@closed (real_norm_metric_space hNX) (smooth_compact_carrier K).
  exact:compact_closed (@metric_hausdorff R (real_norm_metric_space hNX))
    (smooth_compact_is_compact K).
have hInclusion:smooth_compact_carrier L `<=` smooth_compact_carrier K.
  move=>x hx.
  have hClosure:@closure (real_norm_metric_space hNX) (smooth_compact_carrier K) x:=hx.2.
  by rewrite -((@closure_id (real_norm_metric_space hNX) (smooth_compact_carrier K)).1 hClosed)
    in hClosure.
exact:(@flat_current_compact_monotone R h2 n m U hU L K hInclusion T hLocal).
Qed.
