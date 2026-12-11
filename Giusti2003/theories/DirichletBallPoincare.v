(** Giusti (2003), section 10.4, equation (10.62), p. 370.
    Specialise the test Poincaré bound to the ball with its actual
    volume. This supplies the coercive bound for the signed
    variational Dirichlet solution. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws MetricClosedBalls TopologicalBorel
  EuclideanLebesgueDimensions EuclideanBallVolume RealPower
  MeasureUP MeasureRestriction ModuleQuotient SubspaceCarrier Distributions.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields
  FiniteHilbertProduct DirichletTestPoincare DirichletVolumeFunctional DirichletTestGradientEmbedding.
From Giusti2003 Require Import DirichletVolumeSolution.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletBallPoincare.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation E := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Variable (a : E) (r : R).
Hypothesis hr : 0 < r.
Local Notation U := [set x : E | NX (x-a) < r].
Local Definition hU x (hx : U x) : norm_domain_interior NX U x :=
  @norm_open_ball_domain_interior R X NX GX a r x hx.
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation V := (subspace_space (@giusti_ltwo_subspace R E mu hm)).
Local Notation v := ((@euclidean_unit_ball_volume R n.+1) * r^+n.+1).
Local Notation rho := (real_power (v/(@euclidean_unit_ball_volume R n.+1)) ((n.+1)%:R)^-1).

Local Lemma giusti_10_62_ball_borel : borel_set U.
Proof.
apply: open_borel_set.
have eU : U = [set x : E | mdist a x < r].
  apply/seteqP; split=> x; by rewrite /= (metric_sym a x) inner_metric_distanceE.
rewrite eU.
exact: metric_open_ball_open.
Qed.

Local Lemma giusti_10_62_ball_volume : Leb U = v%:E.
Proof.
have eNorm : U = [set x : E | `|x-a| < r].
  apply/seteqP; split=> x; by rewrite /= inner_norm_topologyE.
by rewrite eNorm euclidean_ball_measure.
Qed.

Local Lemma giusti_10_62_ball_volume_positive : 0 < v.
Proof.
apply: mulr_gt0.
- exact: (@euclidean_unit_ball_volumeE R n.+1).2.
by rewrite exprn_gt0.
Qed.

Local Lemma giusti_10_62_ball_restricted_volume : mu setT = v%:E.
Proof. by rewrite /measure_restrict setIT giusti_10_62_ball_volume. Qed.

Definition giusti_10_61_signed_weak_solution_on_ball (g : {ffun 'I_k -> V}) :=
  @giusti_10_61_laplace_zero_trace_weak_solution R n.+1 k U hU g v rho
    (ltW giusti_10_62_ball_volume_positive) giusti_10_62_ball_restricted_volume
    (real_power_nonnegative _ _)
    (@giusti_10_62_poincare_on_actual_tests R n.+1 k U hU giusti_10_62_ball_borel v
      (ltn0Sn n) giusti_10_62_ball_volume_positive giusti_10_62_ball_volume).
End DirichletBallPoincare.
