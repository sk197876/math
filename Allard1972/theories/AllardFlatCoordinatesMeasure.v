(** Allard (1972), proof of 4.6(3), p. 438.
    A measure carried by a linear plane is transported
    by the tangential coordinate map. Properness on the
    plane gives a Radon measure on the coordinate space,
    and the isometry transports its constant density. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness Hom EuclideanHomOperator HomOperatorNorm HomSpaceTopology RealNormUP NormMetric
  NormMetricScaleContinuity EuclideanDistributionMeasureContext FiniteNormEquivalence FiniteCoordinates
  IsotropyGroupTopology MeasureUP MeasureBasic MeasurePushforward MeasureAlmostUP MeasureAlmostBasic
  RadonMeasureUP RadonProperPushforward RadonCarriedProperPushforward HausdorffMeasure HausdorffIsometricEmbedding
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner EuclideanHausdorffLebesgue.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatCoordinatesMeasure.
Variables (R : realType) (n k : nat).
Local Notation IP j := (@euclidean_inner_productP R j).
Local Notation E j := (R_n R j).
Local Notation N j := (inner_norm (IP j)).
Local Notation hN j := (inner_norm_real_norm (IP j)).
Local Notation X j := (inner_metric_space (IP j)).
Local Notation F j := (real_norm_metric_space (hN j)).

Lemma allard_flat_coordinate_lebesgue_radon :
  @is_radon_measure R (F k) (@euclidean_lebesgue_measure R k).
Proof.
pose L := @euclidean_lebesgue_measure R k.
pose i := (fun x : X k => (x : F k)).
have local_F := @finite_norm_locally_compact R (E k) k
  (@coordinate_basis R k) (@coordinate_basisP R k) (N k) (hN k).
change (is_radon_measure (measure_pushforward i L)).
apply: (@proper_continuous_radon_pushforward R (X k) (F k) L
  (@euclidean_lebesgue_is_measure R k) (@euclidean_lebesgue_radon R k) i
  (@metric_hausdorff R (F k)) local_F (@euclidean_distribution_inner_to_norm R k)).
move=> C compact_C.
have image : i @^-1` C = (fun x : F k => (x : X k)) @` C.
  by apply/seteqP; split=> x; [move=> hx; exists x | move=> [y hy <-]].
rewrite image.
exact: (continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R k)) compact_C).
Qed.

Variables (s : {linear E k -> E n}) (a : {linear E n -> E k}).
Hypothesis inverse : cancel s a.
Hypothesis isometry : forall x y : X k, mdist (s x : X n) (s y) = mdist x y.
Local Notation plane := [set x : X n | s (a x) = x].
Variable mu : set (X n) -> \bar R.
Local Notation rho := (measure_pushforward (a : X n -> F k) mu).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation H := (@hausdorff_measure R (X n) k).

Lemma allard_flat_coordinate_embedding_continuous : continuous (s : F k -> X n).
Proof.
apply: (@metric_fixed_lipschitz_continuous R (F k) (X n) _ 1 ler01)=> u v.
by rewrite isometry mul1r inner_metric_distanceE real_norm_metric_distanceE.
Qed.

Lemma allard_flat_coordinate_map_continuous : continuous (a : X n -> F k).
Proof.
pose A := hom_of_linear a.
have C0 : 0 <= euclidean_operator_norm A := hom_operator_norm_nonnegative _ _ _ A.
apply: (@metric_fixed_lipschitz_continuous R (X n) (F k) _ (euclidean_operator_norm A) C0)=> u v.
rewrite inner_metric_distanceE real_norm_metric_distanceE -linearB.
exact: (hom_operator_norm_bound _ _ _ A (u-v)).
Qed.

Theorem allard_flat_coordinate_radon :
  is_measure mu -> is_radon_measure mu -> measure_almost_everywhere mu plane ->
  is_radon_measure rho.
Proof.
move=> measure_mu radon_mu carried.
apply: (@carried_proper_radon_pushforward R (X n) (F k) mu measure_mu radon_mu
  plane carried (a : X n -> F k)
  allard_flat_coordinate_map_continuous
  (@metric_hausdorff R (F k))
  (@finite_norm_locally_compact R (E k) k (@coordinate_basis R k) (@coordinate_basisP R k) (N k) (hN k))).
move=> C compact_C.
have compact_image : compact ((s : F k -> X n) @` C).
  exact: (continuous_compact (continuous_subspaceT allard_flat_coordinate_embedding_continuous) compact_C).
have within : (s : F k -> X n) @` C `<=` plane.
  by move=> x [y _ <-]; change (s (a (s y)) = s y); rewrite inverse.
have preimage : (fun x : set_type plane => a (set_val x)) @^-1` C =
    set_val @^-1` ((s : F k -> X n) @` C).
  apply/seteqP; split=> x.
  - move=> Cx; exists (a (set_val x))=> //; exact: set_valP x.
  - move=> [y Cy equal]; have same := congr1 a equal.
    by rewrite inverse in same; change (C (a (set_val x))); rewrite -same.
rewrite preimage.
exact: (@set_type_compact_preimage (X n) plane _ compact_image within).
Qed.

Theorem allard_flat_coordinate_weight (G : set (X n)) (c : R) :
  is_measure mu -> measure_almost_everywhere mu plane ->
  (forall B : set (F k), B `<=` s @^-1` G -> rho B = (c%:E * L B)%E) ->
  forall A, A `<=` G -> mu A = (c%:E * H (plane `&` A))%E.
Proof.
move=> measure_mu carried mass A A_G.
have restriction B : mu B = mu (plane `&` B).
  exact: (carried_measure_intersection_value measure_mu carried B).
pose B := (s : F k -> X n) @^-1` A.
have preimage : plane `&` ((a : X n -> F k) @^-1` B) = plane `&` A.
  apply/seteqP; split=> x; move=> [Hx inside]; split=> //;
    change (s (a x) = x) in Hx.
  - change (A (s (a x))) in inside; by rewrite Hx in inside.
  - by change (A (s (a x))); rewrite Hx.
have rho_A : rho B = mu A.
  by rewrite /measure_pushforward (restriction (_ @^-1` B)) preimage -restriction.
have image : (s : X k -> X n) @` B = plane `&` A.
  apply/seteqP; split=> x.
  - move=> [y By <-]; split; last exact: By.
    by change (s (a (s y)) = s y); rewrite inverse.
  - by move=> [plane_x Ax]; exists (a x); [change (A (s (a x))); rewrite plane_x |].
have measure_image : H (plane `&` A) = L B.
  rewrite -image (@hausdorff_isometric_embedding_invariance R (X k) (X n)
    (s : X k -> X n) (a : X n -> X k) inverse isometry k).
  by rewrite (euclidean_hausdorff_spherical_lebesgue _).1.
rewrite -rho_A measure_image.
exact: (mass B (fun x hx => A_G _ hx)).
Qed.

End FlatCoordinatesMeasure.
