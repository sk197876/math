(** MK2, Lemma 6.11, p. 18. The zero-trace Laplace
    equation with zero right-hand side has zero gradient.
    Use the compact approximants to test the equation by the solution. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness
  RealNormUP NormMetric NormDifferentialUP FiniteCoordinates Hom Bilinear InnerProductUP CurrentMapDifferential EllipticSystemForms
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic LatticeL1ApproximationLaws PartialFunctionBasic MeasurableFunctionUP MeasurableTotalBasic
  TotalScalarLpUP ExtendedRealOrderLimit.
From GT2001 Require Import SobolevSpaces WeakDerivative SobolevTraceGradientApproximation SobolevGradientLength.
From Giusti2003 Require Import DirichletVolumeGradientLinearity DirichletEuclideanMeasurability.
From MK2 Require Import DirichletGradientLength DirichletQuadraticApproximation DirichletVectorTraceTests.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletLaplaceKernel.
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
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation e := (@coordinate_basis R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x) (hUM : measure_measurable Leb U).
Variables p mass : R.
Hypotheses (hp : 2 <= p) (hMass : 0 <= mass).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Hypothesis hVol : mu setT=mass%:E.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation D phi := (@current_map_differential R m k U phi).
Local Notation Tr := (@in_zero_trace_sobolev_space R m U hU 1%N p).
Local Notation J := [the finType of ('I_m * 'I_k)%type].

Theorem mk2_6_11_laplace_zero_load_gradient (u : X -> Y) (F : X -> H) :
  (forall j, L (fun x => u x j) /\ Tr (fun x => u x j)) ->
  (forall i j, L (fun x => F x (e i) j) /\ has_weak_derivative hU (gt_one_coordinate_multiindex i)
      (fun x => u x j) (fun x => F x (e i) j)) ->
  (forall theta, is_elliptic_system_test U theta -> I (fun x => dotH (F x) (D theta x)) 0) ->
  measure_almost_everywhere mu [set x : E | F x=0].
Proof.
move=> hu hF hEq.
have [phi [a [b [hTest [ha [hb [ha0 hb0]]]]]]] :=
  @mk2_6_11_quadratic_compact_tests_of_trace R m k U hU hUM p mass hp hMass hVol u F hu hF.
have hp1 : 1 <= p := le_trans (ler1n R 2) hp.
have hLu := @gt_sobolev_gradient_length_lp R E k mu hm p hp1 u (fun j => (hu j).1).
have [hLF _] := @mk2_6_11_hilbert_gradient_norm_from_coordinates R m k mu hm p hp1 F (fun q : J => (hF q.1 q.2).1).
have [C [hC hB]] := @mk2_6_11_quadratic_moment_bound R E mu hm p mass hp hMass hVol.
have [s [hs _]] := @hB _ hLu (fun _ => inner_norm_nonnegative hY _).
have [t [ht _]] := @hB _ hLF (fun _ => inner_norm_nonnegative hH _).
have hMU := @giusti_10_61_euclidean_value_measurable R E k mu hm (u : E -> YT) (fun j => (hu j).1.2.1).
have hMF := @giusti_10_61_euclidean_gradient_measurable R E m k mu hm (F : E -> HT)
  (fun q : J => (hF q.1 q.2).1.2.1).
pose j1 := [the finType of 'I_1].
have hData : forall _ : j1, M YT (fun _ => (0:Y)) /\ I (fun x : X => (NY (0:Y))^+2) 0.
  move=> _; split; first exact: (@measurable_total_constant R E YT mu hm 0).
  rewrite inner_norm0 expr0n //; exact: (@real_total_zero_integral R E mu hm).
have hWeak (_ : j1) theta : is_elliptic_system_test U theta -> exists a : R,
    I (fun x => dotH (F x) (D theta x)) a /\ I (fun x => dotY (0:Y) (theta x)) a.
  move=> h; exists 0; split; first exact: hEq.
  under eq_fun do rewrite (bil0l (inner_bilinear hY)).
  exact: (@real_total_zero_integral R E mu hm).
have hZ := @giusti_10_61_volume_gradient_zero_combination R m k j1 U
  (fun _ => u) (fun _ _ => 0) (fun _ => F) (fun _ => phi)
  (fun _ => s) (fun _ => t) (fun _ => 0) (fun _ => a) (fun _ => b) (fun _ => 1)
  (fun _ => conj hMU hs) (fun _ => conj hMF ht) hData hWeak (fun _ => hTest)
  (fun _ => ha) (fun _ => hb) (fun _ => conj ha0 hb0) ltac:(by move=> x; rewrite big1 ?scaler0).
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hZ)=> x hx.
by move: hx; rewrite /= big_ord_recl big_ord0 scale1r addr0.
Qed.
End DirichletLaplaceKernel.
