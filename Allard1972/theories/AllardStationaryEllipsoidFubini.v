(** Allard (1972), proof of 5.3, p. 450. Fubini
    interchanges a bundle point (x,S) and a centre a.
    At almost every bundle point the weight on its
    ellipsoid is carried by x+S. Since the origin is in
    the support of the weight, this plane passes through it. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground CoveringFamilyUP EuclideanClosedBallCompact
  MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure MeasurePushforward PushforwardMeasurableSets
  MeasureAlmostUP MeasureAlmostBasic MeasureSupport MeasureSupportLaws TopologicalBorel
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP ContinuousBorelPreimages
  CountablyMeasurableBasic ProductMeasure ProductSections ProductBorelRectangles
  ProductAlmostEverywhereSections ProductNullSections SeparableMetricBaseConstruction
  EuclideanLebesgueHaar.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalWeightRegularity AllardStationaryEllipsoid.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryEllipsoidFubini.
Variables (R : realType) (n k : nat) (r : R).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation U := (metric_open_ball (0:X) r).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation mu := (varifold_weight ambient).
Local Notation F := (@allard_5_3_ellipsoid R n r).
Local Notation plane := (@allard_5_3_affine_plane R n k).

Theorem allard_5_3_ellipsoid_fubini :
  allard_local_varifold V -> (mu U < +oo)%E ->
  measure_almost_everywhere mu [set a : X |
    measure_almost_everywhere_on ambient [set z : GB | F z.1 a] [set z : GB | plane z a]] ->
  measure_almost_everywhere ambient [set z : GB | measure_almost_everywhere_on mu (F z.1) (plane z)].
Proof.
move=> is_V finite_mass radial.
have measure_V := measure_pushforward_is_measure inc is_V.1.
have measure_mu := allard_local_weight_is_measure is_V.
have fin_V : (ambient setT < +oo)%E.
  suff same : ambient setT = mu U by rewrite same.
  rewrite /allard_local_to_ambient /varifold_weight /measure_pushforward preimage_setT.
  congr V; apply/seteqP; split=> z _; first exact: set_valP z.
  exact: Logic.I.
have fin_mu : (mu setT < +oo)%E.
  change (ambient (pi @^-1` setT) < +oo)%E.
  by rewrite preimage_setT.
have sigma_V := finite_measurable_set_countably_measurable (measure_measurable_whole measure_V) fin_V.
have sigma_mu := finite_measurable_set_countably_measurable (measure_measurable_whole measure_mu) fin_mu.
pose S := [set p : GB * X | F p.1.1 p.2] `\` [set p : GB * X | plane p.1 p.2].
have open_S : open S.
  exact: openI (@allard_5_3_ellipsoid_pair_open R n k r)
    (closed_openC (@allard_5_3_affine_pair_closed R n k)).
have [D [countable_D dense_D]] := @grassmann_bundle_separable R n k.
have [B_G base_G] := separable_metric_countable_base_exists countable_D dense_D.
have [B_X base_X] := @euclidean_countable_open_base R n.
have measurable_V A : open A -> measure_measurable ambient A.
  move=> open_A; apply: pushforward_measurable_from_preimage.
  apply: (borel_regular_borel_measurable is_V.1 (radon_borel_regular is_V.1 is_V.2)).
  exact: (@continuous_borel_preimage L GB inc
    (@metric_subset_inclusion_continuous R GB (pi @^-1` U)) A (open_borel_set open_A)).
have measurable_mu A : open A -> measure_measurable mu A.
  by move=> open_A; exact: (allard_local_weight_borel_measurable is_V (open_borel_set open_A)).
have meas_S := @product_open_sets_measurable R GB X ambient mu measure_V measure_mu
  B_G B_X base_G base_X measurable_V measurable_mu S open_S.
have horizontal : measure_almost_everywhere mu [set a : X |
  measure_almost_everywhere ambient (product_horizontal_section (~` S) a)].
  apply: (measure_almost_everywhere_mono measure_mu _ radial)=> a good_a.
  have sections : ~` product_horizontal_section (~` S) a =
      [set z : GB | F z.1 a] `\` [set z : GB | plane z a].
    apply/seteqP; split=> z.
    - change (~ ~ S (z,a) -> S (z,a)); exact: contrapT.
    - by move=> good bad; exact: bad good.
  change (ambient (~` product_horizontal_section (~` S) a) = 0%E).
  by rewrite sections.
have null_S : product_measure measure_V measure_mu S = 0%E.
  have joint := @product_almost_everywhere_from_horizontal_sections R GB X ambient mu
    measure_V measure_mu (~` S) sigma_V sigma_mu (measure_measurable_complement meas_S) horizontal.
  by move: joint; rewrite /measure_almost_everywhere setCK.
exact: (@product_null_vertical_sections R GB X ambient mu measure_V measure_mu S null_S).
Qed.

Theorem allard_5_3_ellipsoid_planes_through_origin :
  allard_local_varifold V -> measure_support mu (0:X) ->
  measure_almost_everywhere ambient [set z : GB |
    measure_almost_everywhere_on mu (F z.1) (plane z)] ->
  measure_almost_everywhere_on ambient (pi @^-1` U) [set z : GB |
    plane z 0 /\ measure_almost_everywhere_on mu (F z.1) (plane z)].
Proof.
move=> is_V support_0 planes.
have measure_V := measure_pushforward_is_measure inc is_V.1.
apply/measure_almost_everywhere_on_implication.
apply: (measure_almost_everywhere_mono measure_V _ planes)=> z plane_ae in_U.
split=> //; apply: contrapT => not_plane.
pose A := F z.1 `\` plane z.
have open_A : open A := openI (@allard_5_3_ellipsoid_open R n r z.1)
  (closed_openC (@allard_5_3_affine_plane_closed R n k z)).
have in_A : A 0 by split; first exact: allard_5_3_ellipsoid_centre.
have positive := (measure_support_positive_neighborhood (allard_local_weight_is_measure is_V)
  (measure_support_specification mu) (0:X)).1 support_0 A open_A in_A.
change (mu A = 0%E) in plane_ae.
change (is_true ((0 < mu A)%E)) in positive.
by move: positive; rewrite plane_ae ltxx.
Qed.

End StationaryEllipsoidFubini.
