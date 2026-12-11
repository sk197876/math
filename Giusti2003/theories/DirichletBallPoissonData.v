(** Giusti (2003), section 10.4, (10.61)–(10.63). Choose the
    quadratic solution and its weak Hessian together so that the
    interpolation endpoints refer to the same actual operator. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  EuclideanCoordinateMetric FiniteCoordinates FieldCoordinateFunctional Hom NormDifferentialUP
  CoveringFamilyUP EllipticInwardBalls MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP
  ExtendedRealOrderLimit EllipticSystemForms CurrentMapDifferential ClassOneWeakHarmonic MeasureIntegralUniqueness.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import DirichletGradientAssembly BoundaryTangentialGradientMoment BoundaryScalarProjectionMoment.
From Giusti2003 Require Import DirichletBallQuadraticHessian.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletBallPoissonData.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation e := (@coordinate_basis R m).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ball := [set x : E | `|x| < 1].
Local Notation nu := (measure_restrict Leb ball).
Local Notation hn := (measure_restrict_is_measure hLeb ball).
Local Notation I f a := (is_measure_integral nu (real_total_integrand f) a%:E).
Local Notation M V f := (is_measure_measurable_function nu (partial_function_total (f : E -> V))).
Local Notation LY := (total_scalar_lp nu (2:R)%:E).
Local Notation D f := (@current_map_differential R m k ball f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation SY f := (fun x => (NY (f x))^+2).
Local Notation SH f := (fun x => (NH (f x))^+2).
Local Notation Hessian := ('I_m -> 'I_m -> 'I_k -> X -> R).
Local Notation total W := (fun x => \sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x)^+2).

Variable hB : forall x, ball x -> norm_domain_interior NX ball x.
Variables K H0 : R.

Record giusti_10_63_poisson_data (g : X -> Y) := GiustiPoissonData {
  poisson_value : X -> Y;
  poisson_gradient : X -> H;
  poisson_hessian : Hessian;
  poisson_test : nat -> X -> Y;
  poisson_value_moment : R;
  poisson_gradient_moment : R;
  poisson_load_moment : R;
  poisson_hessian_moment : R;
  poisson_value_error : nat -> R;
  poisson_gradient_error : nat -> R;
  poisson_value_quadratic : M YT poisson_value /\ I (SY poisson_value) poisson_value_moment;
  poisson_gradient_quadratic : M HT poisson_gradient /\ I (SH poisson_gradient) poisson_gradient_moment;
  poisson_load_quadratic : I (SY g) poisson_load_moment;
  poisson_second_quadratic : I (total poisson_hessian) poisson_hessian_moment;
  poisson_first_derivative : forall i j, @has_weak_derivative R m ball hB 1%N
    (gt_one_coordinate_multiindex i) (fun x => poisson_value x j) (fun x => poisson_gradient x (e i) j);
  poisson_second_derivative : forall i l j, LY (poisson_hessian i l j) /\
    @has_weak_derivative R m ball hB 1%N (gt_one_coordinate_multiindex i)
      (fun x => poisson_gradient x (e l) j) (poisson_hessian i l j);
  poisson_equation : forall phi, is_elliptic_system_test ball phi -> exists s : R,
    I (fun x => dotH (poisson_gradient x) (D phi x)) s /\ I (fun x => -dotY (g x) (phi x)) s;
  poisson_smooth_test : forall j, is_elliptic_system_test ball (poisson_test j);
  poisson_value_convergence : forall j, M YT (fun x => poisson_test j x-poisson_value x) /\
    I (SY (fun x => poisson_test j x-poisson_value x)) (poisson_value_error j);
  poisson_gradient_convergence : forall j, M HT (fun x => D (poisson_test j) x-poisson_gradient x) /\
    I (SH (fun x => D (poisson_test j) x-poisson_gradient x)) (poisson_gradient_error j);
  poisson_convergence : Lim poisson_value_error /\ Lim poisson_gradient_error;
  poisson_hessian_bound : 0 <= poisson_hessian_moment <= K*poisson_load_moment;
  poisson_energy_bound : poisson_value_moment+poisson_gradient_moment+poisson_load_moment <=
    H0*poisson_load_moment
}.
End DirichletBallPoissonData.

Section PoissonDataExistence.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ball := [set x : E | `|x| < 1].
Local Notation nu := (measure_restrict Leb ball).
Local Notation hn := (measure_restrict_is_measure hLeb ball).
Local Notation I f a := (is_measure_integral nu (real_total_integrand f) a%:E).
Local Notation M f := (is_measure_measurable_function nu (partial_function_total (f : E -> YT))).
Local Notation LY := (total_scalar_lp nu (2:R)%:E).
Local Notation Ltwo g := (exists a, I (fun x => (NY (g x))^+2) a).

Lemma giusti_10_63_volume_load_coordinate_quadratic (g : E -> Y) : M g -> Ltwo g ->
  forall j : 'I_k, LY (fun x => g x j).
Proof.
move=> hG [a ha] j.
have hProjection x : `|g x j| <= NY (g x) := @euclidean_coordinate_norm_bound R k j (g x).
have [q [_ [_ hq]]] := @giusti_10_3_scalar_projection_square R E Y (@euclidean_inner_product R k) hY
  nu hn (@field_coordinate_functional R k j) (hom_linear _) (@euclidean_coordinate_norm_bound R k j) g a hG ha.
exact: hq.
Qed.

Theorem giusti_10_63_ball_poisson_data :
  exists K H0 (hB : forall x, ball x -> norm_domain_interior NX ball x), 0 <= K /\ 0 <= H0 /\
  forall (g : X -> Y), (forall j : 'I_k, LY (fun x => g x j)) ->
    inhabited (@giusti_10_63_poisson_data R n k hB K H0 g).
Proof.
have [K [H0 [hB [hK [hH0 h]]]]] := @giusti_10_63_ball_laplace_quadratic_estimate_with_energy R n k 1 ltr01.
exists K,H0,hB; split=> //; split=> // g hG.
destruct (h g hG) as
  (u & F & theta & W & hu & hF & hDu & hEq & hTest & (a_j & b_j & ha & hb & hLim) & hW &
   a & b & c & B & ha0 & hb0 & hc & hB0 & hBound & hEnergy).
constructor.
exact: (@GiustiPoissonData R n k hB K H0 g u F W theta a b c B a_j b_j (conj hu ha0) (conj hF hb0)
  hc hB0 hDu hW hEq hTest ha hb hLim hBound hEnergy).
Qed.
End PoissonDataExistence.
