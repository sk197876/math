(** Kolasiński, Lemma 10.13(1), under eq:comparison-smooth:difference.
    Recenter on the actual point of A and express the final height
    through distance to the affine polynomial graph. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanRectangularAdjoint
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP ContinuousMultilinearSealed ContinuousMultilinearNorm
  NormClassOneUP NormDifferentialUP NormHigherDifferentialUP CoveringFamilyUP MetricClosedBalls MetricSetDistanceUP
  MetricDensities HausdorffMeasure HausdorffClosedCoverAgreement MeasureUP MeasureBasic MeasureRestriction
  MeasureFiniteClosure BorelRegularMeasureUP TopologicalBorel MeasureSubsetIntegral MeasureIntegralUniqueness MeasureIntegralBounds
  MeasureIntegralGraphEquivalence PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition PartialZeroExtension
  ExtendedRealOrderTopology PositiveRadiusLimits PositiveRadiusLimitBounds SummableRealFunctionUP PolynomialFunctions PolynomialRepresentations.
From Allard Require Import AllardGrassmann.
From Santilli2019d Require Import ApproximateSetDifferentiability.
From MK2 Require Import Section8LemmaSetting ComparisonDyadicPoint ComparisonDyadicTranslation ComparisonDyadicMassBound
  ComparisonDyadicInitialBound ComparisonDyadicDistance.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicAtPoint.
Variables (R : realType) (m l k : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation H := (@hausdorff_measure R (X n) m).
Local Notation Z j := (@ContinuousMultilinear.space R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ZN j := (@ContinuousMultilinear.norm R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation hZ j := (@ContinuousMultilinear.laws R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Variables (T : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis dim : (m <= n)%N.
Variables (A : set (X n)) (a : X n) (v : nat -> E m -> E l) (r M : R).
Variable D : nat -> forall j, E m -> Z j.
Local Notation s b := (((2:R)^-1)^+b*r).
Local Notation U b := (@metric_open_ball R (X m) (0:X m) (2*s b)).
Local Notation cut t := (A `&` @metric_closed_ball R (X n) a t).
Local Notation centre := (fun z : X n => (z-a : X n)).
Local Notation A0 := (centre @` A).
Local Notation cut0 t := (A0 `&` @metric_closed_ball R (X n) (0:X n) t).
Local Notation err g := (fun z : X n => N l (q z-g (p z))).
Local Notation exponent := (m+2*k.+1)%N.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation graph P := ((fun x : X m => (a+j x+i (P x) : X n)) @` setT).
Local Notation graph0 P := ((fun x : X m => (j x+i (P x) : X n)) @` setT).
Local Notation square h := (real_total_integrand (fun z => (h z)^+2)).

Theorem mk2_10_13_comparison_dyadic_at_point :
  (0 < m)%N -> (0 < k)%N -> 0 < r <= 1 -> 0 <= M -> mk2_8_2_projections T p q ->
  measure_measurable H A -> (H (cut r) < +oo)%E ->
  (upper_metric_density m (measure_restrict H A) a < +oo)%E ->
  (exists P1, @santilli_3_8_candidate R n m T dim A a 1 0 P1) ->
  (forall b, exists w : R,
    is_measure_subset_integral H (cut (s b)) (square (fun z => err (v b) (centre z))) w%:E /\ w <= M*(s b)^+exponent) ->
  (forall b j, (j <= k.+1)%N -> forall x, U b x ->
    has_norm_higher_differential (N m) (fun d => ev d) (fun d => ZN d) (U b) (v b) j x (D b j x)) ->
  (forall b, norm_class_zero (N m) (ZN k.+1) (U b) (D b k.+1)) ->
  (forall b j, (j <= k.+1)%N -> forall x, N m x <= s b/4 ->
    (s b)^+j * ZN j (D b.+1 j x-D b j x) <= M*(s b)^+k.+2) ->
  exists (P : PolynomialFunction (E m) (E l)) (distance : X n -> R),
    (polynomial_degree P <= k)%N /\ P 0 = 0 /\ has_norm_differential (N m) (N l) setT P 0 0 /\
    is_metric_set_distance (graph P) distance /\
    (positive_radius_upper_limit (fun rho : R => (rho^-exponent)%:E *
      measure_subset_upper_integral H (cut rho) (square distance)) < +oo)%E /\
    forall alpha, 0 < alpha < 1 -> exists F, @santilli_3_8_candidate R n m T dim A a k alpha F.
Proof.
move=> m0 k0 /[dup] radius /andP[r0 r1] M0 frame measured_A finite_A density [P1 first] height smooth continuous_top increment.
have [measured_shift [mass_shift integral_shift]] := @mk2_10_13_comparison_cut_translation R n m A a.
have measured_A0 := measured_shift measured_A.
have measure_H := @hausdorff_measure_is_measure R (X n) m.
have regular_H := @hausdorff_measure_borel_regular R (X n) m.
have borel_H F := @borel_regular_borel_measurable R (X n) H measure_H regular_H F.
have measure_cut := measure_restrict_is_measure measure_H A.
have [K [K0 mass]] := @mk2_10_13_comparison_ball_mass_bound R (X n) (measure_restrict H A) m a r
  measure_cut finite_A density.
have mass0 rho : 0 < rho <= r -> (H (cut0 rho) <= (K*rho^+m)%:E)%E.
  by rewrite mass_shift; exact: mass.
have h_cont : norm_class_zero (N m) (ZN k.+1) (@metric_open_ball R (X m) (0:X m) (2*r)) (D 0%N k.+1).
  by have h := continuous_top 0%N; rewrite expr0 mul1r in h.
have [B [B0 bound]] := @mk2_10_13_comparison_initial_differential_bound R m (Z k.+1) (ZN k.+1)
  (continuous_multilinear_norm_is_norm (hN l) (hZ k.+1)) (D 0%N k.+1) r r0 h_cont.
have [ _ _ _ cylinder _ ] := first.
have transfer t (h : X n -> R) w :
    is_measure_subset_integral H (cut0 t) (square h) w <->
    is_measure_subset_integral H (cut t) (square (fun z => h (centre z))) w.
  rewrite (integral_shift t (square h) w) /is_measure_subset_integral.
  have equal z b : partial_function_graph (partial_function_precompose centre (square h)) z b <->
      partial_function_graph (square (fun x => h (centre x))) z b.
    change (partial_function_graph (square h) (centre z) b <->
      partial_function_graph (square (fun x => h (centre x))) z b).
    by rewrite !real_total_integrand_graph.
  have shifted z b : partial_function_graph (partial_function_zero_extension 0%E (cut t) (partial_function_precompose centre (square h))) z b <->
      partial_function_graph (partial_function_zero_extension 0%E (cut t) (square (fun x => h (centre x)))) z b.
    by rewrite !partial_function_zero_extension_graph equal.
  split; first exact: (measure_integral_graph_equivalent shifted).
  exact: (measure_integral_graph_equivalent (fun z b => iff_sym (shifted z b))).
have height0 b : exists w : R, is_measure_subset_integral H (cut0 (s b)) (square (err (v b))) w%:E /\ w <= M*(s b)^+exponent.
  have [w [h w_le]] := height b.
  exists w; split; last exact w_le.
  exact: (transfer (s b) (err (v b)) w%:E).2 h.
have [P [C [d [degree [P0 [DP [C0 [d0 [Pheight models]]]]]]]]] :=
  @mk2_10_13_comparison_dyadic_point_at_origin R m l k T p q dim A0 v r M B K D
    k0 radius M0 B0 K0 frame measured_A0 cylinder mass0 height0 smooth continuous_top bound increment.
pose rho0 := Num.min d r.
have rho0_positive : 0 < rho0 by rewrite /rho0 lt_min d0 r0.
have small rho : 0 < rho < rho0 -> 0 < rho < d /\ 0 < rho <= r.
  move=> /andP[rho_pos rho_small].
  move: rho_small; rewrite /rho0 lt_min=> /andP[rd rr].
  by split; rewrite rho_pos ?ltW.
have distance_height rho : 0 < rho < rho0 -> measure_measurable H (cut0 rho) /\ (H (cut0 rho) < +oo)%E /\
    exists w : R, is_measure_subset_integral H (cut0 rho) (square (err P)) w%:E /\ w <= C*rho^+exponent.
  move=> /small[rd rr].
  split.
  - have hclosed := @metric_closed_ball_closed R (X n) 0 rho.
    exact: (@measure_measurable_intersection R (X n) H measure_H A0 _ measured_A0 (borel_H _ (closed_borel_set hclosed))).
  split; last exact: Pheight rho rd.
  exact: le_lt_trans (mass0 rho rr) (ltry _).
have [distance [distance_laws [distance_integral _]]] := @mk2_10_13_comparison_graph_distance_limsup R m l T p q
  P A0 H C rho0 exponent frame P0 measure_H borel_H rho0_positive distance_height.
pose dist z := distance (centre z).
exists P, dist; split; first exact degree.
split; first exact P0.
split; first exact DP.
have centre_graph z : graph P z <-> graph0 P (centre z).
  split.
  - move=> [x _ <-]; exists x=> //.
    by rewrite -[a+j x+i (P x)]addrA (addrC a (j x+i (P x))) addrK.
  move=> [x _ same]; exists x=> //.
  have restored := congr1 (fun w : X n => a+w) same.
  by rewrite (addrC a (z-a)) subrK addrA in restored.
have shift_dist x y : mdist (centre x) (centre y) = mdist x y.
  by rewrite !inner_metric_distanceE opprB addrA subrK.
split.
- constructor.
  + move=> x y Gy; rewrite /dist -[leRHS]shift_dist.
    exact: (@metric_set_distance_lower R (X n) (graph0 P) distance distance_laws (centre x) (centre y) ((centre_graph y).1 Gy)).
  move=> x t lower.
  apply: (@metric_set_distance_greatest R (X n) (graph0 P) distance distance_laws (centre x) t)=> y Gy.
  have original : centre (y+a) = y := addrK a y.
  have member : graph P (y+a) by apply/centre_graph; rewrite original.
  by rewrite -[y]original shift_dist; exact: lower _ member.
split.
- apply: le_lt_trans _ (ltry C).
  apply: (@positive_radius_upper_eventual_bound R _ C%:E rho0 rho0_positive)=> rho /[dup] near /andP[rho_pos _].
  have [w [I_w w_le]] := distance_integral rho near.
  have shifted := (transfer rho distance w%:E).1 I_w.
  have value : measure_subset_upper_integral H (cut rho) (square dist) = w%:E :=
    measure_upper_integral_unique (measure_upper_integral_specification _ _) shifted.2.1.
  rewrite value -EFinM lee_fin.
  have power_positive : 0 < rho^+exponent := exprn_gt0 exponent rho_pos.
  have inverse0 : 0 <= rho^-exponent by rewrite invr_ge0 ltW.
  have upper := ler_wpM2l inverse0 w_le.
  by rewrite [(_^-1)*(C*_)]mulrCA mulVf ?gt_eqF // mulr1 in upper.
move=> alpha alpha_range.
have [F model] := models alpha alpha_range.
exists F; move: model; rewrite /santilli_3_8_candidate.
have same : (fun z : X n => z-0) @` A0 = A0.
  apply/seteqP; split=> z.
  - by move=> [y Ay <-]; rewrite subr0.
  by move=> Az; exists z; last rewrite subr0.
by rewrite same.
Qed.

End ComparisonDyadicAtPoint.
