(** Giusti (2003), Theorem 2.10, p. 54.
    Apply Lebesgue differentiation to the averages of the dyadic cubes.
    The absolute error on a containing ball controls the dyadic mean
    with a fixed mass ratio. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanClosedBallVolume EuclideanBallVolume
  EuclideanApproximateContext EuclideanCubeRadius CenteredBallRelations MetricClosedBalls
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureSubsetIntegral
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialFunctionPostcomposition
  MeasureIntegralGraphEquivalence RealSubsetIntegralGraph SummableRealFunctionUP
  SummableRealArithmetic RealTotalMeasurabilityProjection
  RealMetricBackground RealLineSeparability ExtendedRealOrderTopology
  MeasurableDistanceTo MeasureLebesgueSet MetricLebesguePoints LebesguePointBallMeans
  BorelRegularMeasureUP TopologicalBorel.
From Giusti2003 Require Import CalderonZygmundCubes CalderonZygmundCubeVolume
  CalderonZygmundCubeRadius CalderonZygmundCellMeans CalderonZygmundMeanError.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DyadicDifferentiation.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation I := {ffun 'I_n -> nat}.
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation V := (@centered_closed_ball_relation R E).
Variables (corner : R_n R n) (side : R).
Hypothesis hSide : 0 < side.
Local Notation w := (giusti_calderon_zygmund_side side).
Local Notation C := (giusti_calderon_zygmund_cube corner side).
Variable g : E -> R.
Hypotheses (hG : is_measure_summable Leb (real_total_integrand g))
  (hg : forall x, 0 <= g x).
Local Notation G := (partial_function_total (g : E -> real_line_metric R)).
Local Notation J A := (giusti_calderon_zygmund_integral Leb g A).
Local Notation mean A := (giusti_calderon_zygmund_mean Leb g A).
Local Notation mass r := (euclidean_unit_ball_volume R n*r^+n).

Lemma giusti_2_10_real_distance_subset_graph (A : set E) (a : R) x z :
  partial_function_graph (partial_function_zero_extension (0 : extended_real_line R) A
    (partial_distance_to G (a : real_line_metric R))) x z <->
  partial_function_graph (partial_function_zero_extension (0 : extended_real_line R) A
    (real_total_integrand (fun y => `|g y-a|))) x z.
Proof.
rewrite !partial_function_zero_extension_graph.
have e : partial_function_graph (partial_distance_to G (a : real_line_metric R)) x z <->
    partial_function_graph (real_total_integrand (fun y => `|g y-a|)) x z.
  rewrite real_total_integrand_graph /partial_distance_to.
  change ((exists t : real_line_metric R, g x=t /\ (mdist t (a : real_line_metric R))%:E=z) <->
      (`|g x-a|)%:E=z).
  split; first by move=> [t [<- ht]]; move: ht; rewrite real_line_metric_distanceE.
  by move=> he; exists (g x); split=> //; rewrite real_line_metric_distanceE.
by rewrite e.
Qed.

Lemma giusti_2_10_ball_absolute_integral (x : E) (r : R) :
  0 < r ->
  exists b : R, is_measure_subset_integral Leb (metric_closed_ball x r)
    (partial_distance_to G (g x : real_line_metric R)) b%:E.
Proof.
move=> hr; pose A := metric_closed_ball x r.
have hA : measure_measurable Leb A.
  apply: (borel_regular_borel_measurable hLeb (euclidean_lebesgue_borel_regular R n)).
  apply: closed_borel_set; exact: metric_closed_ball_closed.
have hMass : Leb A = (mass r)%:E by rewrite /A euclidean_closed_ball_normalized_volume ?ltW.
have hi := @giusti_2_10_cutoff_integral R E Leb hLeb g hG A hA.
have hc := @giusti_2_10_cutoff_constant_integral R E Leb hLeb A (mass r) (g x)
  hA hMass (hg x).
have hS := @real_total_integral_subtract R E Leb hLeb _ _ _ _ hi hc.
have [b hb] := @summable_real_absolute R E Leb hLeb _ (ex_intro _ (J A-g x*mass r)%R hS).
have e : (fun y => `|giusti_calderon_zygmund_cutoff g A y -
    giusti_calderon_zygmund_cutoff (fun _ : E => g x) A y|) =
    giusti_calderon_zygmund_cutoff (fun y => `|g y-g x|) A.
  by apply: funext=> y; rewrite /giusti_calderon_zygmund_cutoff; case: (pselect (A y))=> hY; rewrite ?subrr ?normr0.
rewrite e in hb.
have hB := (@real_subset_integral_total R E Leb A (fun y => `|g y-g x|)
  (giusti_calderon_zygmund_cutoff (fun y => `|g y-g x|) A) b%:E
  (fun y => @giusti_2_10_cutoff_on R E (fun y => `|g y-g x|) A y)
  (fun y => @giusti_2_10_cutoff_off R E (fun y => `|g y-g x|) A y)).2 hb.
exists b; apply: (measure_integral_graph_equivalent _ hB)=> y z.
exact: iff_sym (giusti_2_10_real_distance_subset_graph A (g x) y z).
Qed.

Lemma giusti_2_10_lebesgue_points :
  measure_almost_everywhere Leb (measure_lebesgue_set Leb V G).
Proof.
have [a ha] := hG.
have hM := real_total_measurability_projection hLeb ha.1.
have [D [hCount hDense]] := real_line_countable_dense R.
apply: (@metric_lebesgue_points_almost_everywhere R E (real_line_metric R) Leb V
  G 0 D (euclidean_approximate_context R n) hM hCount hDense).
move=> A _ hA; exists (J A).
have hAInt := @giusti_2_10_integral_on_cell R E Leb hLeb g hG A hA.
apply: (measure_integral_graph_equivalent _ hAInt)=> y z.
rewrite (giusti_2_10_real_distance_subset_graph A 0).
have -> : (fun x => `|g x-0|) = g by apply: funext=> x; rewrite subr0 ger0_norm.
exact: iff_refl _.
Qed.

Theorem giusti_2_10_dyadic_means_converge :
  measure_almost_everywhere Leb [set x |
    giusti_calderon_zygmund_domain corner side x ->
    forall eps, 0 < eps -> exists K : nat, forall k (i : I),
      (K <= k)%N -> C k i x -> `|mean (C k i)-g x| < eps].
Proof.
apply: (measure_almost_everywhere_mono hLeb _ giusti_2_10_lebesgue_points).
move=> x hx _ eps he.
pose c := @giusti_2_10_cube_ball_ratio R n.
have hc : 0 < c := @giusti_2_10_cube_ball_ratio_positive R n.
have he' : 0 < eps/c := divr_gt0 he hc.
have hVol r (hr : 0 < r) := @euclidean_closed_ball_normalized_volume R n x r (ltW hr).
have hMass r (hr : 0 < r) : 0 < mass r :=
  mulr_gt0 (euclidean_unit_ball_volumeE R n).2 (exprn_gt0 n hr).
have hBall r (hr : 0 < r) : V x (metric_closed_ball x r) by exists r; split.
have [d [hd hSmall]] := @lebesgue_point_ball_mean_small R E (real_line_metric R) Leb V
  (g : E -> real_line_metric R) x (fun r => mass r) hBall hVol hMass
  (fun r hr => @giusti_2_10_ball_absolute_integral x r hr) hx _ he'.
have [K hK] := @giusti_2_10_cube_radius_small R n side d hd.
exists K=> k i hk hXi.
pose r := @giusti_2_10_cube_radius R n side k.
have hr : 0 < r := @giusti_2_10_cube_radius_positive R n side hSide k.
have [bi [hI hBi]] := hSmall r hr (hK k hk).
pose A := C k i.
pose B := metric_closed_ball x r.
have hIn : A `<=` B := @giusti_2_10_cube_radius_contains R n corner side hSide k i x hXi.
have hAi : (forall j, (i j < 2^k)%N) := hXi.1.
have [hA hAvol] := @giusti_2_10_cell_volume R n corner side hSide k i hAi.
have hApos := exprn_gt0 n (giusti_calderon_zygmund_side_positive hSide k).
have hI' : is_measure_subset_integral Leb B (real_total_integrand (fun y => `|g y-g x|)) bi%:E.
  apply: (measure_integral_graph_equivalent _ hI)=> y z.
  exact: giusti_2_10_real_distance_subset_graph.
apply: le_lt_trans (@giusti_2_10_mean_error_bound R E Leb hLeb g hG A B
  ((w k)^+n) (g x) bi hA hIn hAvol hApos (hg x) hI') _.
have e := @giusti_2_10_cube_ball_volume R n side hSide k x.
have em : mass r = c*(w k)^+n.
  apply: EFin_inj.
  exact: (eq_trans (esym (hVol r hr)) e).
have hCp := mulr_gt0 hc hApos.
rewrite em ltr_pdivrMr in hBi; last exact hCp.
rewrite ltr_pdivrMr //.
by move: hBi; rewrite mulrA divfK ?lt0r_neq0.
Qed.
End DyadicDifferentiation.
