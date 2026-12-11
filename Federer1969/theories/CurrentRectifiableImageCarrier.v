(** Federer (1969), 4.1.30, p. 388:
    the exact target carrier G(W) is measurable
    and (H^m,m) rectifiable. The original local
    map is replaced only near the compact
    field carrier; the preceding measurable multiplicity
    and Lipschitz image laws give both conclusions. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading SmoothCompactSet LipschitzUP LipschitzBasic
  MeasureUP HausdorffMeasure RectifiableSetUP FiniteMeasureRectifiableImages
  FiniteHausdorffMeasurableImage CurrentLipschitzGlobalPlateau
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_image_carrier]: the original
    G(W) in the target-tangent conclusion of
    4.1.30, p. 388, has both
    source properties needed by 3.2.22. Its
    exact original carrier is retained; no Borel
    replacement or compact enlargement is substituted. *)
Theorem current_rectifiable_image_carrier (R:realType)
    (h2:(1+1:R)!=0) n nu m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (G:R_n R n->R_n R nu):
  @is_current_rectifiable_field R h2 n m U K xi->
  @is_locally_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R nu))) U G->
  let Z:=G @` current_rectifiable_field_locus xi in
  measure_measurable (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R nu)) m) Z /\
  @is_measure_m_rectifiable R (inner_metric_space (@euclidean_inner_productP R nu))
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m) m Z.
Proof.
move=>hXi hLocal Z.
pose W:=current_rectifiable_field_locus xi.
have[F [N [L [_ [hKN [_ [hAgree [hL [hBound _]]]]]]]]]:=
  @current_lipschitz_global_plateau_exists R n nu U hU K G hLocal.
have hFBound:@is_metric_lipschitz_bound R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) setT F L.
  split;first exact:ltW hL.
  move=>x y _ _;change (inner_norm (@euclidean_inner_productP R nu) (F x-F y)<=
    L*inner_norm (@euclidean_inner_productP R n) (x-y));exact:(@hBound x y).
have hAgreeW:forall x,W x->F x=G x.
  move=>x hx;exact:(@hAgree x (@hKN x
    (@current_rectifiable_locus_in_compact R h2 n m U K xi hXi x hx))).
have hImage:F @` W=Z.
  apply/seteqP;split.
  - move=>y [x hx <-];exists x;first exact:hx;exact:esym (@hAgreeW x hx).
  - move=>y [x hx <-];exists x;first exact:hx;exact:(@hAgreeW x hx).
have hMeas:=@finite_hausdorff_lipschitz_measurable_image R n nu m F W
  (metric_lipschitz_of_bound hFBound)
  (@current_rectifiable_locus_measurable R h2 n m U K xi hXi)
  (current_rectifiable_field_rectifiable hXi).2.
have hFW:@is_metric_lipschitz R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) W F.
  exists L;split;first exact:hL.
  exact:(@metric_lipschitz_bound_restrict R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) setT W F L
    (fun _ _=>Logic.I) hFBound).
have hRect:=@hausdorff_measure_rectifiable_lipschitz_image R
  (inner_metric_space (@euclidean_inner_productP R n))
  (inner_metric_space (@euclidean_inner_productP R nu)) m W F hFW
  (current_rectifiable_field_rectifiable hXi).
by rewrite -hImage;split.
Qed.
