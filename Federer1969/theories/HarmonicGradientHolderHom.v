(** Federer (1969), 5.2.5, p. 538, third inequality, for p = 1.
    The Hölder estimate for the differential Df of a harmonic map,
    with Df regarded as a field in Hom(R^m, R^(n-m)) with the inner
    product of 1.7.9 and its square norm |Df|_{b,rho} of 5.2.1. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanStiefelInnerSplitting
  HomInnerCoordinates InnerNorm InnerMetric InnerProductUP
  HilbertFormCompactness RealNormUP NormDifferentialUP NormRegularity
  NormHigherDifferentialFirst ContinuousMultilinearSealed
  MultilinearSuccessorArguments CurrentMapDifferential SymmetricForms
  SymmetricOperatorNorm SobolevHilbertDifferential
  EllipticIteratedHilbertSquares EllipticCoordinateWordDerivatives
  EllipticJetFields EllipticJetBallNorm CoveringFamilyUP MetricClosedBalls
  PartialFunctionUP PartialFunctionBasic RealPower HolderConstant EllipticL2
  EllipticSystemForms ConstantEllipticHarmonic HarmonicHolderCoefficients
  EllipticGradientJetNorm HarmonicHolderLength.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HarmonicGradientHolderHom.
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
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation Z := (fun q => @ContinuousMultilinear.space R q X Y NX NY GX GY).
Local Notation ev :=
  (fun q => @ContinuousMultilinear.evaluation R q X Y NX NY GX GY).
Local Notation ZN := (fun q => @ContinuousMultilinear.norm R q X Y NX NY GX GY).
Local Notation hZ := (fun q => @ContinuousMultilinear.laws R q X Y NX NY GX GY).
Local Notation e := (@coordinate_basis R m).
Local Notation length := (sobolev_hilbert_differential_length hY e (ev 1%N)).

(** Source for [first_order_length_hom]: Federer 1.10.6, p. 49,
    in degree one. The normalized Hilbert length of a linear map
    given by its values on the coordinate basis is the norm of
    the inner product of 1.7.9. *)
Lemma first_order_length_hom (z : Z 1%N) (u : H) :
  (forall i, u (e i) = ev 1%N [ffun j : 'I_1 => e i] z) -> length z = NH u.
Proof.
move=> hBasis.
have hSquare : (length z)^+2 = (NH u)^+2.
  have hFact : (1:R) = (1`!%:R) by rewrite factS fact0 muln1.
  rewrite -(mul1r ((length z)^+2)) hFact
    elliptic_hilbert_differential_length_factorial_square
    elliptic_coordinate_words_successor_sum inner_norm_sqr
    /euclidean_hom_inner_product.
  rewrite (@hom_inner_orthonormal_sum R X Y _ _ hX hY
    m e (@coordinate_basisP R m) m e (@coordinate_basisP R m)
    (@euclidean_coordinate_orthonormal_family R m)).
  have empty_m : forall (w v : {ffun 'I_0 -> 'I_m}), w = v.
    by move=> w v; apply/ffunP=> j; move: (ltn_ord j); rewrite ltn0.
  have hWords (w : {ffun 'I_0 -> 'I_m}) i :
      [ffun j => e (multilinear_successor_arguments w i j)] =
      [ffun j : 'I_1 => e i].
    rewrite -elliptic_basis_arguments_successor
      multilinear_successor_zero_arguments.
    reflexivity.
  have hSum (w : {ffun 'I_0 -> 'I_m}) :
      (\sum_(j < m) (NY (ev 1%N
        [ffun a => e (multilinear_successor_arguments w j a)] z))^+2) =
      \sum_(j < m) euclidean_inner_product (u (e j)) (u (e j)).
    by apply: eq_bigr=> j _; rewrite hWords -hBasis inner_norm_sqr.
  have hVoid (j : 'I_0) : False by move: (ltn_ord j); rewrite ltn0.
  pose w := [ffun j : 'I_0 => False_rect 'I_m (hVoid j)].
  rewrite (bigD1 w) //= hSum [X in _+X]big1 ?addr0 //.
  by move=> v; rewrite (empty_m v w) eqxx.
have h0 : 0 <= length z := sqrtr_ge0 _.
have h1 := inner_norm_nonnegative hH u.
apply/eqP; by rewrite eq_le -(ler_sqr h0 h1) -(ler_sqr h1 h0) hSquare lexx.
Qed.

(** Source for [hom_difference_value]: Federer 1.4.1, p. 25,
    the vector space operations on Hom(V,W) act pointwise. *)
Lemma hom_difference_value (L K : H) v : (L - K) v = L v - K v.
Proof.
have -> : L - K = L + (-1) *: K by rewrite scaleN1r.
by rewrite hom_addE hom_scaleE scaleN1r.
Qed.

Variables (U : set X) (A : S_m H R^o 2) (f : X -> Y) (c M : R) (b : T).
Local Notation J := (@elliptic_jet R m k U f 1%N).
Local Notation Df := (@current_map_differential R m k U f).

(** Source for [first_jet_basis_values]: Federer 3.1.11,
    pp. 219–221, in degree one: the first jet of a smooth map
    evaluated on a basis vector is its differential there. *)
Lemma first_jet_basis_values x i :
  norm_class_all_orders GX GY U f -> U x ->
  Df x (e i) = ev 1%N [ffun j : 'I_1 => e i] (J x).
Proof.
move=> hf hx.
have hF := @elliptic_jet_actual R m k U f 1%N x hf hx.
have hD := (@norm_higher_differential_first R X Y NX NY GX GY Z ev ZN hZ
  U f x (J x)).1 hF.
by rewrite (@current_map_differential_unique R m k U f x _ hD).
Qed.

(** Source for [harmonic_gradient_holder_bound]: the third
    inequality of Federer 5.2.5, p. 538, with p = 1, for the
    field Df with values in Hom(R^m, R^(n-m)). *)
Theorem harmonic_gradient_holder_bound (N : nat) (r rho delta : R) :
  (m < N.+1+N.+1)%N ->
  (0 < r) -> (r < rho) -> 0 < delta -> delta <= 1 -> c <= M ->
  (symmetric_operator_norm GH.1 (fun a : R^o => (`|a|)%R) A <= M%:E)%E ->
  is_strong_ellipticity_bound A c -> is_constant_elliptic_harmonic U A f ->
  metric_open_ball b rho `<=` [set x : T | U x] ->
  (holder_constant (metric_closed_ball b r) (Df : T -> TH) delta <=
    ((2 * harmonic_holder_prefactor m N.+1 (Num.sqrt (M/c)) *
      real_power (rho-r) (- (m%:R/2)-delta))%:E *
      elliptic_ball_l2_norm b rho
        (partial_function_total (fun x : T => (Df x : TH)))))%E.
Proof.
move=> hN hr hrR hd hd1 hcM hM hStrong hf hBU.
have [B [hB [hL hH]]] := @harmonic_derivative_holder_length_bound R m k U A f
  c M b N 1%N r rho delta hN hr hrR hd hd1 hcM hM hStrong hf hBU.
rewrite (@elliptic_first_jet_ball_gradient_norm R m k U f hf.1 b rho hBU)
  in hH.
set K := (_ * _)%E in hH *.
have hDist x y : metric_closed_ball b r x -> metric_closed_ball b r y ->
    mdist (J x : inner_metric_space hB) (J y) = mdist (Df x : TH) (Df y).
  move=> hx hy.
  have hxU : U x := hBU x (le_lt_trans hx hrR).
  have hyU : U y := hBU y (le_lt_trans hy hrR).
  rewrite !inner_metric_distanceE hL.
  apply: first_order_length_hom=> i.
  rewrite !hom_difference_value (first_jet_basis_values i hf.1 hxU)
    (first_jet_basis_values i hf.1 hyU).
  by rewrite linearB.
case hK : K=> [a| |]; last 2 first.
- exact: leey.
- move: hH; rewrite hK leeNy_eq=> hH.
  have h0 := holder_constant_nonnegative (metric_closed_ball b r)
    (J : T -> inner_metric_space hB) delta.
  by move: h0; rewrite (eqP hH).
rewrite hK in hH.
apply: holder_constant_least_finite.
have [ha hBound] := holder_constant_finite_bound hH.
split=> // x y hx hy.
by rewrite -(hDist x y hx hy); exact: hBound.
Qed.
End HarmonicGradientHolderHom.
