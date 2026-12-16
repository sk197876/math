(** Kolasiński, Lemma 9.17. On the omitted part of the base,
    the squared Hilbert-Schmidt norm of D(g-v) is at most 4k
    because both maps have Lipschitz constant at most one. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import TensorUP Hom HomInner GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP NormDifferentialUP NormOpenDomainLaws FiniteCoordinates RealMetricBackground
  CriticalLocalDerivativeBound EuclideanHomOperator HomSpaceTopology EuclideanLebesgueDimensions
  MeasureUP MeasureSubsetIntegral MeasureIntegralUP PartialFunctionUP SummableRealFunctionUP SubsetIntegralUpperConstant.
From Allard Require Import AllardHomInnerProduct.
From MK2 Require Import Section8GradientL2.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayGradientOutsideGood.
Variables (R : realType) (k l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation HN d := (inner_norm_real_norm (IP d)).
Local Notation HS := (hom_norm (IP k) (IP l) (@coordinate_basisP R k)).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Variables (W B : set (X k)) (g v : E k -> E l).
Local Notation difference := (fun x : X k => g x-v x).
Local Notation energy := (@mk2_8_2_energy_density R k l difference).

Theorem mk2_9_17_gradient_error_outside_good (a : \bar R) :
  (0 < k)%N -> open W -> B `<=` W -> measure_measurable Leb B ->
  (forall x y, N l (g x-g y) <= N k (x-y)) ->
  (forall x y : X k, W x -> W y -> N l (v x-v y) <= N k (x-y)) ->
  is_measure_subset_integral Leb B (real_total_integrand energy) a ->
  (a <= (4*k%:R)%:E*Leb B)%E.
Proof.
move=> dim open_W inside measured_B lip_g lip_v integral.
have lip_difference x y : W x -> W y -> N l (difference x-difference y) <= 2*N k (x-y).
  move=> Wx Wy.
  have equal : difference x-difference y = (g x-g y)+ -(v x-v y).
    by rewrite /difference !opprB [v y-g y]addrC addrACA [(-v x+v y)]addrC.
  rewrite equal [2*N k (x-y)]mulr_natl mulr2n.
  have triangle := inner_norm_triangle (IP l) (g x-g y) (-(v x-v y)).
  rewrite inner_normN in triangle.
  exact: le_trans triangle (lerD (lip_g x y) (lip_v x y Wx Wy)).
have energy_bound x : B x -> energy x <= 4*k%:R.
  move=> Bx; rewrite /mk2_8_2_energy_density /mk2_8_2_gradient.
  case: pselect=> [exists_D|none]; last by rewrite /hom_norm inner_norm0 expr0n mulr_ge0 ?ler0n.
  pose D := proj1_sig (cid exists_D).
  have differential : has_norm_differential (N k) (N l) setT difference x D := proj2_sig (cid exists_D).
  have interior_W : norm_domain_interior (N k) W x.
    have near_W : nbhs (x : X k) W := open_nbhs_nbhs (conj open_W (inside x Bx)).
    have [r r0 small] := (metricType_numDomainType.nbhs_mdistP (x : X k) W).1 near_W.
    exists r; split=> // h size; apply: small.
    change (N k (x-(x+h)) < r).
    by rewrite opprD addrA subrr add0r inner_normN.
  have diff_bound := @critical_local_lipschitz_differential_bound R (E k) (E l) (N k) (N l)
    (HN k) (HN l) setT W difference x D 2 differential interior_W lip_difference.
  have op_D : @euclidean_operator_norm R k l D <= 2.
    exact: (@hom_operator_norm_least R (E k) (E l) _ _ (IP k) (IP l) k _
      (@coordinate_basisP R k) D 2 (ler0n R 2) diff_bound).
  have [ _ HS_D ] := allard_2_2_norm_comparison (IP k) (IP l) (@coordinate_basisP R k) D.
  have root0 : 0 <= Num.sqrt (k%:R : R) := sqrtr_ge0 _.
  have norm_bound := le_trans HS_D (ler_wpM2l root0 op_D).
  have squared := lerXn2r 2 (inner_norm_nonnegative _ _) (mulr_ge0 root0 (ler0n R 2)) norm_bound.
  rewrite exprMn sqr_sqrtr ?ler0n // in squared.
  have two_squared : (2:R)^+2 = 4 by rewrite expr2; ring.
  by move: squared; rewrite two_squared mulrC.
have positive : 0 < (4*k%:R:R) by rewrite mulr_gt0 ?ltr0n.
apply: (@subset_integral_positive_constant_upper_bound R (X k) Leb
  (euclidean_lebesgue_is_measure R k) B (real_total_integrand energy) a (4*k%:R)
  measured_B positive _ integral).
move=> x j Bx /real_total_integrand_graph hj.
by rewrite -hj lee_fin; exact: energy_bound.
Qed.

End DecayGradientOutsideGood.
