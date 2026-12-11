(** Giusti (2003), section 10.4, and Gilbarg and Trudinger
    (2001), section 7.5. Pass from approximating vector tests to
    the coordinate zero-trace Sobolev families of the solution. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom FiniteCoordinates
  NormDifferentialUP Distributions DistributionIteratedDerivative SymmetricMonomialTuples
  CurrentMapDifferential EllipticSystemForms MeasureUP MeasureRestriction MeasureIntegralUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP ReciprocalSequenceLimits
  ExtendedRealOrderLimit.
From GT2001 Require Import SobolevSpaces WeakDerivative SobolevCompactTestDerivative
  SobolevCompactTestLp SobolevTraceGradientApproximation.
From GT2001 Require Import SobolevFirstOrderCoordinateTrace.
From Giusti2003 Require Import BoundaryVectorTestCoordinates DirichletVolumeFunctional DirichletTestGradientEmbedding.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletCoordinateTrace.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation e := (@coordinate_basis R m).
Local Notation d S f := (@current_map_differential R m k S f).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hDS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hDD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation diff := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU DS ev hDS DD hDD).
Local Notation wd i f g := (@has_weak_derivative R m U hU 1%N (gt_one_coordinate_multiindex i) f g).
Local Notation w i := (symmetric_monomial_tuple e (gt_one_coordinate_multiindex i)).
Variable p mass : R.
Hypotheses (hp : 1 < p) (hMass : 0 <= mass) (hFin : mu setT=mass%:E).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation Lim z := (extended_order_limit (fun i => (z i)%:E) 0).

Local Lemma giusti_10_63_coordinate_tests_from_vector (theta : X -> Y) :
  is_elliptic_system_test U theta -> exists psi : 'I_k -> DT,
    (forall j, tv (psi j) = fun x => theta x j) /\
    (forall i j, tv (diff (w i) (psi j)) = fun x => d setT theta x (e i) j).
Proof.
move=> ht.
have [phi [hv hg]] := @giusti_10_5_vector_test_coordinates R m k U hU theta ht.
exists phi; split.
- move=> j; apply: funext=> x.
  by move: (hv j x); rewrite giusti_10_61_test_valuesE.
move=> i j; apply: funext=> x.
by move: (hg i j x); rewrite giusti_10_15_dirichlet_test_gradient_representativeE.
Qed.

Theorem giusti_10_63_coordinate_zero_trace_from_vector_tests (u : X -> Y) (F : X -> H) :
  (forall j, L (fun x => u x j)) ->
  (forall i j, wd i (fun x => u x j) (fun x => F x (e i) j) /\ L (fun x => F x (e i) j)) ->
  (forall eps : R, 0 < eps -> exists theta,
    is_elliptic_system_test U theta /\
    (forall j, L (fun x => theta x j-u x j) /\ N (fun x => theta x j-u x j) < eps) /\
    (forall i j, L (fun x => d setT theta x (e i) j-F x (e i) j) /\
      N (fun x => d setT theta x (e i) j-F x (e i) j) < eps)) ->
  forall j, @in_zero_trace_sobolev_space R m U hU 1%N p (fun x => u x j).
Proof.
move=> hu hF hApprox.
pose eps i := ((i.+1%:R : R)^-1).
have he i : 0 < eps i by rewrite /eps invr_gt0 ltr0n.
have [theta ht] := choice (fun i => hApprox (eps i) (he i)).
have [psi hPsi] := choice (fun i => giusti_10_63_coordinate_tests_from_vector (ht i).1).
move=> j.
pose phi n := psi n j.
pose A n i := tv (diff (w i) (phi n)).
have hDt n i : wd i (tv (phi n)) (A n i) /\ L (A n i).
  split.
  - exact: (@gt_7_22_compact_test_coordinate_weak_derivative_lone R m U hU (phi n) i).
  exact: (@gt_7_24_smooth_test_lp R m U hU (diff (w i) (phi n)) p (ltW hp)).
have hN0 f : L f -> 0 <= N f.
  exact: (function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hm p%:E)).
have hVal : Lim (fun n => N (fun x => tv (phi n) x-u x j)).
  apply: reciprocal_natural_error_limit=> n.
  rewrite /phi (hPsi n).1.
  by rewrite ger0_norm; [exact: ltW ((ht n).2.1 j).2 | exact: hN0 ((ht n).2.1 j).1].
have hGrad i : Lim (fun n => N (fun x => A n i x-F x (e i) j)).
  apply: reciprocal_natural_error_limit=> n.
  rewrite /A /phi (hPsi n).2.
  by rewrite ger0_norm; [exact: ltW ((ht n).2.2 i j).2 | exact: hN0 ((ht n).2.2 i j).1].
exact: (@gt_7_22_zero_trace_from_coordinate_approximations R m U hU hUM p mass (fun x => u x j)
  (fun i x => F x (e i) j) phi A hp hMass hFin (hu j) (fun i => hF i j) hDt hVal hGrad).
Qed.
End DirichletCoordinateTrace.
