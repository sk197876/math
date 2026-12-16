(** Menne (2010), proof of Lemma 3.15(6), pp. 397–398.
    Every horizontal plane over an atom of S is contained in the
    support of P. A ball on that horizontal slice has positive
    Hausdorff measure and the weight is the atom's multiplicity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricClosedBalls CoveringFamilyUP HausdorffMeasure EuclideanHausdorffLebesgue
  HausdorffIsometricEmbedding EuclideanLebesgueDimensions EuclideanClosedBallVolume EuclideanNoncenteredVitali
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureSupportUP MeasureSupport
  MeasureDensity MeasureDensityBounds MeasureSubsetIntegral MeasureSubsetConstantIntegral
  MeasureIntegralBounds MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialZeroExtension PartialExtendedOrderLoci SummableRealFunctionUP ExtendedRealOrderTopology
  LipschitzUP LipschitzMeasurableImages BorelRegularMeasureUP TopologicalBorel.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PlaneSupport.
Variables (R : realType) (n m Q : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (n+m))).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation HK := (@hausdorff_measure R X n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Variables (p : Hom (R_n R (n+m)) (R_n R n)) (q : Hom (R_n R (n+m)) (R_n R m)).
Variable join : Y -> Z -> X.
Hypotheses (split_p : forall a b, p (join a b) = a) (split_q : forall a b, q (join a b) = b)
  (join_cancel : forall x : X, join (p x) (q x) = x)
  (isometry : forall b (a a' : Y), mdist (join a b) (join a' b) = mdist a a').
Variable S : menne_multiple_point_space Z Q.
Local Notation f := (fun x : X => ((menne_multiplicity S (q x : Z))%:R : R)).
Local Notation P := (menne_qvalued_plane q S).

(** The support inclusion used when a point in the full fibre is
    compared to the atom paired with it in the optimal matching. *)
Lemma menne_qvalued_plane_atom_support (x : X) :
  menne_qpoint_support S (q x : Z) -> measure_support P x.
Proof.
move=> atom.
apply: (measure_support_neighborhood_law (measure_support_specification P) x).2.
move=> O open_O xO.
have [r r0 small] := (metricType_numDomainType.nbhs_mdistP x O).1 (open_nbhs_nbhs (conj open_O xO)).
pose B := metric_closed_ball (p x : Y) (r/2).
pose J y := join y (q x).
pose C := J @` B.
have rhalf0 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
have rhalf : r/2 < r by rewrite ltr_pdivrMr ?ltr0n //; lra.
have C_O : C `<=` O.
  move=> z [y By <-].
  have near : mdist x (J y) < r.
    by rewrite /J -{1}(join_cancel x) isometry; exact: le_lt_trans By rhalf.
  exact: small (J y) near.
have inv_J : cancel J (fun z : X => (p z : Y)) by move=> y; exact: split_p.
have J_isometry y z : mdist (J y) (J z) = mdist y z := isometry _ y z.
have volume : HK C = Leb B.
  rewrite /C (@hausdorff_isometric_embedding_invariance R Y X J
    (fun z : X => (p z : Y)) inv_J J_isometry).
  exact: (euclidean_hausdorff_spherical_lebesgue B).1.
have meas_B : measure_measurable Leb B.
  apply: (@borel_regular_borel_measurable R Y Leb (euclidean_lebesgue_is_measure R n)
    (euclidean_lebesgue_borel_regular R n)).
  exact/closed_borel_set/metric_closed_ball_closed.
have lip_J : is_metric_lipschitz setT J.
  exists 1; split; first exact: ltr01.
  by split; first exact: ler01; move=> y z _ _; rewrite J_isometry mul1r.
have meas_C := euclidean_lipschitz_measurable_image lip_J meas_B.
have measure_H := @hausdorff_measure_is_measure R X n.
pose c := ((menne_multiplicity S (q x : Z))%:R : R).
have c0 : 0 < c by rewrite /c ltr0n.
have const_C z : C z -> f z = c.
  by move=> [y By <-]; rewrite /J /c split_q.
have h_int : is_measure_subset_integral HK C (real_total_integrand f) (c%:E * HK C)%E.
  have coeff0 : (0 <= c%:E)%E by rewrite lee_fin ltW.
  have constant := @measure_nonnegative_constant_subset_integral R X HK C c%:E
    measure_H meas_C coeff0.
  apply: (measure_integral_graph_equivalent _ constant)=> z w.
  case: (pselect (C z))=> hz.
  - by rewrite !(partial_function_zero_extension_on _ _ _ hz)
      real_total_integrand_graph const_C.
  - by rewrite !(partial_function_zero_extension_off _ _ _ hz).
have law := measure_with_density_laws HK (real_total_integrand f).
have weight_C : P C = (c%:E * HK C)%E.
  rewrite /menne_qvalued_plane law /measure_subset_upper_integral.
  exact: (measure_upper_integral_unique (measure_upper_integral_specification _ _) h_int.2.1).
have positive_C : (0 < P C)%E.
  have Lpos := @euclidean_closed_ball_positive R n (p x : Y) (r/2) rhalf0.
  have cpos : (0 < c%:E)%E by rewrite lte_fin.
  by rewrite weight_C volume; exact: mule_gt0 cpos Lpos.
have nonnegative : measure_almost_everywhere HK (partial_extended_nonnegative_locus (real_total_integrand f)).
  apply: (measure_almost_everywhere_mono measure_H _ (measure_almost_everywhere_true measure_H))=> z _.
  exists (f z)%:E; split; first by apply/real_total_integrand_graph.
  by rewrite lee_fin ler0n.
have C_mass := measure_density_monotone measure_H law nonnegative C_O.
change (is_true (P C <= P O)%E) in C_mass.
by move=> O0; move: (lt_le_trans positive_C C_mass); rewrite O0 ltxx.
Qed.

End PlaneSupport.
