(** Federer (1969), 5.2.6, pp. 540–541. The square
    norm of the matrix gradient in the corollary is
    the order-one jet norm in the preceding theorem. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanStiefelInnerSplitting HomInnerCoordinates
  EuclideanLebesgueDimensions InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormDifferentialUP NormRegularity NormHigherDifferentialFirst ContinuousMultilinearSealed
  ContinuousMultilinearOne MultilinearSuccessorArguments CurrentMapDifferential
  SobolevHilbertDifferential EllipticIteratedHilbertSquares EllipticCoordinateWordDerivatives
  EllipticJetFields EllipticJetBallNorm EllipticTestGradient EllipticLocalMeasurability
  CoveringFamilyUP MetricClosedBalls BorelRegularMeasureUP MeasureRestriction
  MeasureIntegralUniqueness RealSubsetIntegralAgreement RestrictedIntegralIdentity
  SummableRealFunctionUP PartialFunctionBasic ExtendedPositivePower ExtendedPositivePowerOrder
  EllipticL2 EllipticL2SquaredIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticGradientJetNorm.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation Z := (fun q => @ContinuousMultilinear.space R q X Y NX NY GX GY).
Local Notation ev := (fun q => @ContinuousMultilinear.evaluation R q X Y NX NY GX GY).
Local Notation ZN := (fun q => @ContinuousMultilinear.norm R q X Y NX NY GX GY).
Local Notation hZ := (fun q => @ContinuousMultilinear.laws R q X Y NX NY GX GY).
Local Notation e := (@coordinate_basis R m).
Variables (U : set X) (f : X -> Y).
Hypothesis hf : norm_class_all_orders GX GY U f.
Local Notation J q := (@elliptic_jet R m k U f q).
Local Notation L q := (@elliptic_jet_ball_length R m k U f q).
Local Notation Df := (@current_map_differential R m k U f).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).

(** Source for [elliptic_first_jet_length_gradient]: the
    norms of Df in the first inequalities of Federer
    5.2.5, pp. 538–539, and 5.2.6, p. 540, agree by
    the degree-one case of 1.10.6, p. 49. *)
Lemma elliptic_first_jet_length_gradient x :
  U x -> L 1%N x = NH (Df x).
Proof.
move=> hx.
have hF := @elliptic_jet_actual R m k U f 1%N x hf hx.
have hD := (@norm_higher_differential_first R X Y NX NY GX GY Z ev ZN hZ U f x (J 1%N x)).1 hF.
have hD0 := @current_map_differential_unique R m k U f x _ hD.
have hBasis i : Df x (e i) = ev 1%N [ffun j : 'I_1 => e i] (J 1%N x) by rewrite hD0.
have hSquare : (L 1%N x)^+2 = (NH (Df x))^+2.
  have hFact : (1:R) = (1`!%:R) by rewrite factS fact0 muln1.
  rewrite /elliptic_jet_ball_length
    -(mul1r ((sobolev_hilbert_differential_length hY e (ev 1%N) (J 1%N x))^+2))
    hFact elliptic_hilbert_differential_length_factorial_square
    elliptic_coordinate_words_successor_sum inner_norm_sqr /euclidean_hom_inner_product.
  rewrite (@hom_inner_orthonormal_sum R X Y _ _ hX hY
    m e (@coordinate_basisP R m) m e (@coordinate_basisP R m)
    (@euclidean_coordinate_orthonormal_family R m)).
  have empty_m : forall (w u : {ffun 'I_0 -> 'I_m}), w = u.
    by move=> w u; apply/ffunP=> j; move: (ltn_ord j); rewrite ltn0.
  have hWords (w : {ffun 'I_0 -> 'I_m}) i :
      [ffun j => e (multilinear_successor_arguments w i j)] = [ffun j : 'I_1 => e i].
    rewrite -elliptic_basis_arguments_successor multilinear_successor_zero_arguments.
    reflexivity.
  have hSum (w : {ffun 'I_0 -> 'I_m}) :
      (\sum_(j < m) (NY (ev 1%N [ffun a => e (multilinear_successor_arguments w j a)] (J 1%N x)))^+2) =
      \sum_(j < m) euclidean_inner_product (Df x (e j)) (Df x (e j)).
    by apply: eq_bigr=> j _; rewrite hWords -hBasis inner_norm_sqr.
  have hVoid (j : 'I_0) : False by move: (ltn_ord j); rewrite ltn0.
  pose w := [ffun j : 'I_0 => False_rect 'I_m (hVoid j)].
  rewrite (bigD1 w) //= hSum [X in _+X]big1 ?addr0 //.
  by move=> u; rewrite (empty_m u w) eqxx.
have h0 : 0 <= L 1%N x := sqrtr_ge0 _.
have h1 := inner_norm_nonnegative hH (Df x).
apply/eqP; by rewrite eq_le -(ler_sqr h0 h1) -(ler_sqr h1 h0) hSquare lexx.
Qed.

(** Source for [elliptic_first_jet_ball_gradient_norm]:
    the local norms of the actual first differential
    in Federer 5.2.5 and 5.2.6 agree over each original
    ball. Both forms use the same Lebesgue measure. *)
Lemma elliptic_first_jet_ball_gradient_norm (b : T) r :
  metric_open_ball b r `<=` [set x : T | U x] ->
  @elliptic_jet_ball_l2_norm R m k U f 1%N b r =
  elliptic_ball_l2_norm b r (partial_function_total
    (fun x : T => (Df x : inner_metric_space hH))).
Proof.
move=> hBU.
pose B := metric_open_ball b r.
pose F := fun x : T => (Df x : inner_metric_space hH).
pose nu := measure_restrict mu B.
have hn := measure_restrict_is_measure hm B.
have hM := @elliptic_restricted_continuous_field_measurable R m H _
  hH U B Df hBU (elliptic_gradient_hilbert_continuous (hf 1%N)).
have hD0 := elliptic_l2_norm_nonnegative hn hM.
have hI := @elliptic_total_l2_squared_integral R T nu H _ hH F hn hM.
have hB := borel_regular_open_measurable (euclidean_lebesgue_borel_regular R m)
  (@metric_open_ball_open R T b r).
have hD := (@restricted_integral_zero_extension_iff R T mu hm B _ _ hB).1 hI.
have [hJ0 hJ] := @elliptic_jet_ball_subset_square_integral R m k U f hf 1%N b r hBU.
have hJ' := @real_subset_integral_agreement R T mu B (fun x => (L 1%N x)^+2)
  (fun x => (NH (Df x))^+2) _ (fun x hx => congr1 (fun a : R => a^+2)
    (@elliptic_first_jet_length_gradient x (hBU x hx))) hJ.
have hEq := measure_integral_unique hJ' hD.
have hTwo : (0 < (2:R)) by rewrite ltr0n.
apply/eqP; rewrite eq_le.
by rewrite -(@extended_positive_power_order_embedding R _ _ 2 hJ0 hD0 hTwo)
  -(@extended_positive_power_order_embedding R _ _ 2 hD0 hJ0 hTwo) hEq lexx.
Qed.
End EllipticGradientJetNorm.
