(** Santilli (2019), proof of Theorems 5.4 and 5.6, pp. 1043–1045,
    used in Kolasiński, Theorem 10.8. Preserve the same
    fixed Hölder exponent through the chart cover. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct EuclideanRectangularAdjoint
  InnerMetric InnerNorm CoveringFamilyUP MetricPairDistance RealMetricBackground TopologicalProductMaps NormMetricScaleContinuity
  LipschitzUP LipschitzBasic MetricClosedBalls FiniteHausdorffMeasurableImage EuclideanHausdorffLebesgue EuclideanLebesgueDimensions
  HausdorffMeasure HausdorffClosedCoverAgreement MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostUP
  BorelRegularMeasureUP TopologicalBorel FiniteInnerSmoothSubmanifoldUP.
From Allard Require Import AllardGrassmann.
From Menne2012 Require Import ProjectionPairGeometry.
From Santilli2019d Require Import ApproximateSetDifferentiability.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame SupportRectifiability ComparisonHolderFiniteChart.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHolderChartIntersection.
Variables (R : realType) (m l k : nat).
Variable alpha : R.
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation H := (@hausdorff_measure R (X n) m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables (T : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (A : set (X n)) (D : set (X m)) (g : X m -> X l) (L : R).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation w := (fun x : X m => (j x+i (g x) : X n)).
Local Notation chart := (w @` D).
Local Notation intersection := (A `&` chart).
Local Notation holder := (fun B => @mk2_is_holder_submanifold R n m B k alpha).

Theorem mk2_10_8_holder_cover_chart_intersection :
  (0 < m)%N -> (0 < l)%N -> mk2_8_2_projections T p q -> open D -> is_metric_lipschitz_bound setT g L ->
  0 < alpha < 1 -> measure_measurable H A -> (H A < +oo)%E ->
  (measure_almost_everywhere_on H A
    [set z | @santilli_3_8_at_dimension R n m k alpha A z]) ->
  @mk2_has_countable_manifold_cover R n m holder intersection.
Proof.
move=> m0 l0 frame open_D lip_g alpha_range measured_A finite_A approx_A.
have [_ [_ [_ [decomposition [pj [qi [pi0 [qj0 _]]]]]]]] := mk2_9_2_comparison_frame frame.
have p_w x : p (w x) = x by rewrite (linD (hom_linear p)) pj pi0 addr0.
have q_w x : q (w x) = g x.
  by rewrite (linD (hom_linear q)) qj0 qi add0r.
pose projected := (fun z : X n => (p z : X m)).
pose normal := (fun z : X n => (q z : X l)).
have contract := menne_projection_contract (mk2_8_2_projections_menne frame).
have lip_p : is_metric_lipschitz_bound setT projected 1.
  split; first exact ler01.
  by move=> x y _ _; rewrite !inner_metric_distanceE mul1r -(linB (hom_linear p)); exact: (contract (x-y)).1.
have lip_q : is_metric_lipschitz_bound setT normal 1.
  split; first exact ler01.
  by move=> x y _ _; rewrite !inner_metric_distanceE mul1r -(linB (hom_linear q)); exact: (contract (x-y)).2.
have continuous_p : continuous projected := @metric_fixed_lipschitz_continuous R (X n) (X m) projected 1 ler01
  (fun x y => lip_p.2 x y I I).
have continuous_q : continuous normal := @metric_fixed_lipschitz_continuous R (X n) (X l) normal 1 ler01
  (fun x y => lip_q.2 x y I I).
have continuous_g : continuous g := @metric_fixed_lipschitz_continuous R (X m) (X l) g L lip_g.1
  (fun x y => lip_g.2 x y I I).
have continuous_gp : continuous (fun z => g (projected z)) by move=> z; exact: continuous_comp (continuous_p z) (continuous_g (projected z)).
pose distance z : real_line_metric R := mdist (normal z) (g (projected z)).
have continuous_pair : continuous (fun z => (normal z, g (projected z))) := topological_pair_continuous continuous_q continuous_gp.
have continuous_dist : continuous distance.
  move=> z; exact: continuous_comp (continuous_pair z) (@metric_pair_distance_continuous R (X l) (normal z,g (projected z))).
pose matching := distance @^-1` [set (0:real_line_metric R)].
have zero_closed : closed [set (0:real_line_metric R)].
  exact: (compact_closed (@metric_hausdorff R (real_line_metric R)) (@compact_set1 (real_line_metric R) 0)).
have matching_closed : closed matching := (continuous_closedP distance).1 continuous_dist _ zero_closed.
have matching_eq z : matching z <-> q z = g (p z).
  rewrite /matching /= /distance /normal /projected inner_metric_distanceE.
  split; first by move/eqP; rewrite inner_norm_eq0 subr_eq0=> /eqP.
  by move=> ->; rewrite subrr inner_norm0.
have chart_eq : chart = (projected @^-1` D) `&` matching.
  apply/seteqP; split=> z.
  - by move=> [x Dx <-]; split; [change (D (p (w x))); rewrite p_w|apply/matching_eq; rewrite p_w q_w].
  move=> [Dz match_z]; exists (p z); first exact Dz.
  by rewrite -((matching_eq z).1 match_z) -decomposition.
have open_pD : open (projected @^-1` D).
  exact: (@open_comp (X n) (X m) projected D (fun z _ => continuous_p z) open_D).
have measure_H := @hausdorff_measure_is_measure R (X n) m.
have borel_H F := @borel_regular_borel_measurable R (X n) H measure_H (@hausdorff_measure_borel_regular R (X n) m) F.
have measured_chart : measure_measurable H chart.
  rewrite chart_eq.
  exact: (@measure_measurable_intersection R (X n) H measure_H _ _
    (borel_H _ (open_borel_set open_pD)) (borel_H _ (closed_borel_set matching_closed))).
have measured_intersection := measure_measurable_intersection measure_H measured_A measured_chart.
have sub_A : intersection `<=` A by move=> z [Az _].
have finite_intersection := le_lt_trans (measure_mono measure_H sub_A) finite_A.
pose base := projected @` intersection.
have measured_base : measure_measurable Leb base.
  have value : @hausdorff_measure R (X m) m = Leb.
    by apply: funext=> B; exact: (@euclidean_hausdorff_spherical_lebesgue R m B).1.
  rewrite -value.
  exact: (@finite_hausdorff_lipschitz_measurable_image R n m m projected intersection
    (metric_lipschitz_of_bound lip_p) measured_intersection finite_intersection).
have section_eq : w @` base = intersection.
  apply/seteqP; split=> z.
  - move=> [x [y [Ay [v Dv graph_y]] projected_y] graph_z].
    have x_v : x = v by rewrite -projected_y -graph_y /projected p_w.
    rewrite -graph_z x_v; split; first by rewrite graph_y.
    by exists v.
  move=> [Az [v Dv value]].
  exists v=> //; exists z; first by split; [|exists v].
  by rewrite -value; exact: p_w.
rewrite -section_eq.
exact: (@mk2_10_8_finite_holder_chart_cover R m l k alpha T p q A base g L m0 l0 frame alpha_range measured_A finite_A measured_base
  lip_g (ltac:(by rewrite section_eq)) approx_A).
Qed.

End ComparisonHolderChartIntersection.
