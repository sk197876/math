(** Federer (1969), 4.1.31(1), p.389:
    the actual current image of the
    compact unsigned coordinate ball. The
    source is flat by 4.1.26; its
    image is an original unsigned chart
    on U and has boundary outside
    the open manifold patch. No normality
    or finite-perimeter hypothesis is imposed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology constructive_ereal.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric InnerNormTopologyAdapters HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanNormClosedBalls
  LipschitzUP LipschitzBasic SmoothCompactSet EuclideanCompactLebesgueData
  EuclideanLebesgueDimensions EuclideanCharacteristicCurrent CurrentSpaces
  CurrentBoundary CurrentOpenRestriction CurrentOpenRestrictionBoundary
  CurrentOpenRestrictionSupport FlatCurrentsUP CurrentLocallyFlatBoundary
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary CurrentBoundedCharacteristicFlat
  CurrentCharacteristicBoundarySupport UnsignedCurrentChartUP UnsignedCurrentChartAmbient
  NormCoordinateSystemUP MetricClosedBalls SubmanifoldCompactChartUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_compact_coordinate_source]: the
    literal compact closed parameter ball of
    the original precompact manifold chart.
    See Federer 4.1.31(1), p. 389. *)
Definition submanifold_compact_coordinate_source (R : realType) m
    (c : R_n R m) (r : R) :
    smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R m)) (fun _=>True).
Proof.
refine (@Build_smooth_compact_set R (R_n R m)
  (inner_norm (@euclidean_inner_productP R m))
  (inner_norm_real_norm (@euclidean_inner_productP R m)) (fun _=>True)
  (@metric_closed_ball R (inner_metric_space (@euclidean_inner_productP R m)) c r)
  (fun _ _=>Logic.I) _).
exact: (@euclidean_norm_closed_ball_compact R m c r).
Defined.

(** Source for [submanifold_compact_coordinate_source_measurable]:
    the original compact source is Lebesgue measurable.
    See Federer 4.1.31(1), p. 389. *)
Definition submanifold_compact_coordinate_source_measurable (R : realType) m c r :=
  @euclidean_smooth_compact_lebesgue_measurable R m (fun _=>True)
    (@submanifold_compact_coordinate_source R m c r).

(** Source for [submanifold_compact_coordinate_source_bounded]:
    the same literal source is bounded.
    See Federer 4.1.31(1), p. 389. *)
Definition submanifold_compact_coordinate_source_bounded (R : realType) m c r :=
  @euclidean_smooth_compact_bounded R m (fun _=>True)
    (@submanifold_compact_coordinate_source R m c r).

(** Source for [submanifold_compact_coordinate_source_flat]:
    flatness of its actual characteristic current
    follows from the earlier bounded-characteristic theorem.
    See Federer 4.1.31(1), p. 389. *)
Definition submanifold_compact_coordinate_source_flat (R : realType) (h2 : (1+1:R)!=0) m c r :=
  @current_bounded_characteristic_flat R h2 m
    (smooth_compact_carrier (@submanifold_compact_coordinate_source R m c r))
    (@submanifold_compact_coordinate_source_measurable R m c r)
    (@submanifold_compact_coordinate_source_bounded R m c r).

Section CompactChartCurrent.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation S := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NS := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNS := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation ST := (real_norm_metric_space hNS).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation SI := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation FullX := (fun _ : X=>True).
Local Notation FullS := (fun _ : S=>True).
Local Notation hFullX := (fun (x : X) (_ : True)=>norm_full_domain_interior NX x).
Local Notation hFullS := (fun (u : S) (_ : True)=>norm_full_domain_interior NS u).
Variables U B : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Variable b : X.
Variables T0 : set X.
Variables V0 : set S.
Variables (phi : X->S) (psi : S->X).
Variables (T : set X) (Z : set S) (c : S) (r : R).
Variables (Phi : X->S) (F : S->X).
Hypothesis hPatch : @is_submanifold_compact_coordinate_patch R n m U B b
  T0 V0 phi psi T Z c r Phi F.
Local Notation K := (@submanifold_compact_coordinate_source R m c r).
Local Notation A := (smooth_compact_carrier K).
Local Notation V := ([set u : SI | @mdist R SI c u<r]).
Local Notation hA := (@submanifold_compact_coordinate_source_measurable R m c r).
Local Notation hBound := (@submanifold_compact_coordinate_source_bounded R m c r).
Local Notation Source := (@euclidean_characteristic_current R h2 m A hA).
Local Notation hFlat := (@submanifold_compact_coordinate_source_flat R h2 m c r).
Let hLip : @is_metric_lipschitz R ST XT FullS F :=
  compact_coordinate_inverse_extension_lipschitz hPatch.
Let hLocal := @metric_lipschitz_is_local R ST XT FullS F hLip.
Local Notation Q := (@CurrentFlatLipschitzPushforward.value R h2 m n m
  FullS FullX hFullS hFullX F (fun _ _=>Logic.I) hLocal Source hFlat).
Local Notation P := (@current_open_restriction R h2 n m U FullX hU hFullX
  (fun _ _=>Logic.I) Q).

(** Source for [submanifold_compact_chart_current]: the
    actual compact characteristic source image,
    restricted to the original open target.
    This abbreviation uses only preceding
    current operations and their public laws.
    See Federer 4.1.31(1), p. 389. *)
Definition submanifold_compact_chart_current := P.

(** Source for [submanifold_compact_chart_unsigned_current]:
    the actual chart current is an
    unsigned source image in the original
    U, even when the ambient extension
    F leaves U away from its compact source.
    See Federer 4.1.31(1), p. 389. *)
Theorem submanifold_compact_chart_unsigned_current :
  @is_unsigned_current_chart R h2 n m U hU
    submanifold_compact_chart_current.
Proof.
apply: (@ambient_unsigned_current_chart_original R h2 n m U hU P).
exists K,hA,F,hLip.
exists (fun u hu=>compact_coordinate_inverse_extension_image hPatch hu),hFlat.
reflexivity.
Qed.

(** Source for [submanifold_compact_chart_boundary_away]:
    injectivity on the closed parameter ball
    separates its boundary image from the
    open image patch. Both the actual
    current boundary and original open restriction
    are used; finite perimeter is unnecessary.
    See Federer 4.1.31(1), p. 389. *)
Theorem submanifold_compact_chart_boundary_away :
  forall x,T x -> ~@current_support R h2 n U hU j
    (@current_boundary R h2 n j U hU submanifold_compact_chart_current) x.
Proof.
move=> x hx hBoundary.
have hBoundaryFlat := @flat_current_boundary R h2 m j FullS hFullS Source hFlat.
have hCommutation := @current_flat_lipschitz_pushforward_boundary R h2 m n j
  FullS FullX hFullS hFullX F (fun _ _=>Logic.I) hLocal Source hFlat hBoundaryFlat.
have hRaw : @current_support R h2 n FullX hFullX j
    (@current_boundary R h2 n j FullX hFullX Q) x.
  apply: (@current_open_restriction_support_subset R h2 n j U FullX hU hFullX
    (fun _ _=>Logic.I) (@current_boundary R h2 n j FullX hFullX Q) x).
  by rewrite current_open_restriction_boundary.
rewrite hCommutation in hRaw.
have [u hu hux] := @current_flat_lipschitz_pushforward_support R h2 m n j
  FullS FullX hFullS hFullX F (fun _ _=>Logic.I) hLocal
  (@current_boundary R h2 m j FullS hFullS Source) hBoundaryFlat x hRaw.
have hEdge := @euclidean_characteristic_boundary_support R h2 j A hA u hu.
have hClosedA : @closed ST A.
  change (@closed ST (@metric_closed_ball R ST c r)).
  exact: metric_closed_ball_closed.
have huA : A u := hClosedA u hEdge.1.
have huZ := compact_coordinate_source_compact_inside hPatch huA.
have huV0 := compact_coordinate_source_subset hPatch huZ.
have hFu := compact_coordinate_inverse_extension_agreement hPatch huA.
have hBu : B (psi u) := (norm_coordinate_backward_membership
  (compact_coordinate_original_chart hPatch) huV0).1.
have hBx : B x by rewrite -hux hFu.
have hImage : (psi @` V) x.
  by rewrite (compact_coordinate_patch_image hPatch); split.
have [v hv hvx] := hImage.
have hvA : A v := ltW hv.
have hvV0 := compact_coordinate_source_subset hPatch
  (compact_coordinate_source_compact_inside hPatch hvA).
have hEqual : v=u.
  have h := congr1 phi (eq_trans hvx (eq_trans (esym hux) hFu)).
  by rewrite (norm_coordinate_cancel (compact_coordinate_original_chart hPatch) hvV0)
    (norm_coordinate_cancel (compact_coordinate_original_chart hPatch) huV0) in h.
have huV : V u by rewrite -hEqual.
have hVInner : @open SI V := @metric_open_ball_open R SI c r.
have hVOwn := (@inner_norm_openP R S (@euclidean_inner_product R m)
  (@euclidean_inner_productP R m) V).1 hVInner.
have [w [hwOutside hwV]] := hEdge.2 V (open_nbhs_nbhs (conj hVOwn huV)).
exact: hwOutside (ltW hwV).
Qed.
End CompactChartCurrent.
