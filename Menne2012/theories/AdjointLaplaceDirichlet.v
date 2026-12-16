(** Menne (2012), Lemma 7.6, p. 41. The Laplace system on the
    unit ball in the finite exponent range above the dimension.
    The solution carries its weak second derivatives, the
    zero-trace property and the signed weak equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom FiniteCoordinates NormDifferentialUP
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  PartialFunctionBasic TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower.
From GT2001 Require Import SobolevSpaces WeakDerivative SobolevTraceGradientApproximation PotentialMorreyMollification.
From Giusti2003 Require Import DirichletBallPoissonData.
From Giusti2003 Require Import DirichletBallSobolevCoordinates.
From Menne2012 Require Import AdjointBallZeroTrace.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointLaplaceDirichlet.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation E := (inner_metric_space hX).
Local Notation YN := (real_norm_metric_space (inner_norm_real_norm hY)).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation B := [set x : E | `|x|<1].
Local Notation U := [set x : E | NX (x-(0:E))<1].
Local Notation hU := (@gt_ball_norm_domain_interior R m (0:E) 1).
Local Notation mu W := (measure_restrict Leb W).
Local Notation N p := (finite_total_scalar_lp_norm (mu B) p%:E).

Theorem menne_7_6_unit_ball_laplace_adjoint p :
  2 <= p -> m%:R < p ->
  exists K H0 C (hB : forall x, B x -> norm_domain_interior NX B x), 0 <= K /\ 0 <= H0 /\ 0 <= C /\
    forall (g : X -> Y) a, is_measure_measurable_function (mu B) (partial_function_total (g : E -> YN)) ->
    is_measure_integral (mu B) (real_total_integrand (fun x => real_power (NY (g x)) p)) a%:E ->
    exists P : @giusti_10_63_poisson_data R n k hB K H0 g,
      (forall j, @in_sobolev_space R m B hB 2%N p (fun x => poisson_value P x j) /\
        @in_zero_trace_sobolev_space R m B hB 1%N p (fun x => poisson_value P x j) /\
        N p (fun x => poisson_value P x j) <= C*real_power a p^-1) /\
      (forall i j, total_scalar_lp (mu B) p%:E (fun x => poisson_gradient P x (e i) j) /\
        N p (fun x => poisson_gradient P x (e i) j) <= C*real_power a p^-1) /\
      (forall i l j, total_scalar_lp (mu B) p%:E (poisson_hessian P i l j) /\
        N p (poisson_hessian P i l j) <= C*real_power a p^-1).
Proof.
move=> hp hm.
have [K [H0 [C [hB [hK [hH0 [hC hExist]]]]]]] :=
  @giusti_10_63_unit_ball_poisson_sobolev_coordinates R n k p hp hm.
exists K,H0,C,hB; split=> //; split=> //; split=> // g a hg ha.
have [P [hV [hF hW]]] := @hExist g a hg ha.
have eU : U=B.
  by apply/seteqP; split=> x; rewrite /= subr0 inner_norm_topologyE.
have hDomain (S T : set E) (hS : forall x, S x -> norm_domain_interior NX S x)
    (hT : forall x, T x -> norm_domain_interior NX T x)
    (Q : forall V : set E, (forall x, V x -> norm_domain_interior NX V x) -> Prop) :
    S=T -> Q S hS -> Q T hT.
  move=> e0; subst T.
  by have -> : hT=hS by apply: Prop_irrelevance.
have hWeak i (v w : X -> R) :
    @has_weak_derivative R m B hB 1%N (gt_one_coordinate_multiindex i) v w ->
    @has_weak_derivative R m U hU 1%N (gt_one_coordinate_multiindex i) v w.
  exact: (@hDomain B U hB hU
    (fun V h0 => @has_weak_derivative R m V h0 1%N (gt_one_coordinate_multiindex i) v w) (esym eU)).
pose u := poisson_value P.
pose F := poisson_gradient P.
pose W := poisson_hessian P.
have hTrace j : @in_zero_trace_sobolev_space R m B hB 1%N p (fun x => u x j).
  apply: (@hDomain U B hU hB (fun D hD => @in_zero_trace_sobolev_space R m D hD 1%N p (fun x => u x j)) eU).
  apply: (@menne_7_6_ball_dirichlet_coordinate_zero_trace R n k (0:E) 1 p
    u F W (poisson_test P) (poisson_value_moment P) (poisson_gradient_moment P)
    (poisson_value_error P) (poisson_gradient_error P) ltr01 hm).
  - by rewrite eU; exact: poisson_value_quadratic.
  - by rewrite eU; exact: poisson_gradient_quadratic.
  - move=> l; rewrite eU.
    have [D hD] := (hV l).1.
    exact: hD.1.
  - move=> i l; split.
    + exact: hWeak (poisson_first_derivative P i l).
    by rewrite eU; exact: (hF i l).1.
  - move=> i l j0; split.
    + exact: hWeak (poisson_second_derivative P i l j0).2.
    by rewrite eU; exact: (hW i l j0).1.
  - by rewrite eU; exact: poisson_smooth_test.
  - by rewrite eU; exact: poisson_value_convergence.
  - by rewrite eU; exact: poisson_gradient_convergence.
  - exact: (poisson_convergence P).1.
  exact: (poisson_convergence P).2.
exists P; split; last by split.
by move=> j; exact: (conj (hV j).1 (conj (hTrace j) (hV j).2)).
Qed.
End AdjointLaplaceDirichlet.
