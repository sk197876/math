(** Kolasiński, Lemma 10.5, equation (jc:smallness).
    Use the two actual Hessian bounds on the ball of radius 2s to
    supply the coefficient hypothesis of the interior estimates. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerMetric InnerNormInequalities HilbertFormCompactness RealNormUP CoveringFamilyUP
  MetricClosedBalls InnerClosedBallConvex CurrentMapDifferential NormRegularity RegularityStatement
  ContinuousMultilinearSealed SymmetricForms SymmetricOperatorNorm EllipticSystemForms FrozenSystemStatements
  MeasureSubsetIntegral LebesgueScalarMeasure SummableRealFunctionUP RealPower.
From MK2 Require Import DecayJetSmallness DecayJetGradientLipschitz.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetComparisonSmallness.
Variables (R : realType) (m l : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R l).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation NH := (inner_norm HP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation GH := (inner_norm_real_norm HP).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 (fun z : R^o => `|z|) 2).
Local Notation D U v := (@current_map_differential R m l U v).
Local Notation jet U v := (@regularity_jet R m Y _ JP U v 2%N).
Local Notation len := (@ContinuousMultilinear.norm R 2%N X Y NX NY GX GY).
Local Notation K s := (@metric_closed_ball R T (0%R:T) (2*s)).
Variables (U V : set X) (v w : X -> Y) (Hess : H -> A) (B : X -> A).
Local Notation F := (D U v).
Local Notation G := (D V w).

Theorem mk2_10_5_comparison_coefficient_smallness (s C Lambda eps : R) :
  0 < s -> 0 <= C -> 0 <= Lambda -> C*Num.sqrt m%:R*Lambda <= eps ->
  K s `<=` U -> K s `<=` V ->
  norm_class GX GY U v 2%N -> norm_class GX GY V w 2%N ->
  (forall z, K s z -> len (jet U v z) <= Lambda/(32*s) /\ len (jet V w z) <= Lambda/(32*s)) ->
  (forall z z', (op (Hess z-Hess z')%R <= (C*NH (z-z'))%:E)%E) ->
  (forall x u z, is_measure_subset_integral (@lebesgue_scalar_measure R) `[0,1]
    (real_total_integrand (fun t => elliptic_form_value (Hess (G x+t*:(F x-G x))) u z))
       (elliptic_form_value (B x) u z)%:E) ->
  exists h, elliptic_coefficient_holder_bound (K s) B (1/2) h /\
    real_power (2*s) (1/2)*h <= eps.
Proof.
move=> s0 C0 Lambda0 small in_U in_V smooth_v smooth_w second hessian integral.
pose L := Num.sqrt m%:R*Lambda.
pose q := real_power (2*s) (1/2).
have two0 : 0 < 2*s by rewrite mulr_gt0 ?ltr0n.
have q0 : 0 < q := real_power_strictly_positive _ two0.
have L0 : 0 <= L := mulr_ge0 (sqrtr_ge0 _) Lambda0.
have CL : C*L <= eps by rewrite /L mulrA.
have e0 : 0 <= eps := le_trans (mulr_ge0 C0 L0) CL.
have Lsmall : 3*(L/8) <= L.
  have e : (3:R)*(L/8)=(3/8)*L by ring.
  rewrite e -[leRHS]mul1r.
  have ratio : (3/8 : R) <= 1 by rewrite ler_pdivrMr ?ltr0n // mul1r ler_nat.
  exact (@ler_wpM2r R L L0 _ _ ratio).
have convex := @inner_metric_closed_ball_convex R X _ IP (0:T) (2*s).
have a0 : 0 <= Lambda/(32*s) by rewrite divr_ge0 // mulr_ge0 ?ler0n ?ltW.
have Fbound x y Kx Ky := (@mk2_10_5_hilbert_gradient_bound_of_hessian R m l U (K s) v _
  smooth_v in_U convex a0 (fun z Kz => (second z Kz).1) x y Kx Ky).2.
have Gbound x y Kx Ky := (@mk2_10_5_hilbert_gradient_bound_of_hessian R m l V (K s) w _
  smooth_w in_V convex a0 (fun z Kz => (second z Kz).2) x y Kx Ky).2.
exists (eps/q); split; last by rewrite mulrCA mulfV ?mulr1 ?gt_eqF.
split; first exact (divr_ge0 e0 (ltW q0)).
move=> x y Kx Ky.
have Xcap (z : T) : K s z -> NX z <= 2*s.
  by rewrite /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN.
have Fx := Fbound x y Kx Ky.
have Gy := Gbound x y Kx Ky.
have change_factor : Num.sqrt m%:R*(Lambda/(32*s))=L/(32*s) by rewrite /L mulrA.
rewrite change_factor in Fx Gy.
have h := @mk2_10_5_globally_modified_hessian_scaled_holder R m l Hess B F G s L C L eps
  s0 L0 C0 Lsmall CL hessian integral x y (Xcap x Kx) (Xcap y Ky) Fx Gy.
rewrite inner_metric_distanceE.
have qE0 : (0 < q%:E)%E by rewrite lte_fin.
have qfin : q%:E \is a fin_num by [].
rewrite -(lee_pmul2l qfin qE0).
change (q%:E * op (B x-B y)%R <= q%:E * ((eps/q)*real_power (NX (x-y)) (1/2))%:E)%E.
have q_cancel : q*(eps/q)=eps by rewrite mulrCA mulfV ?mulr1 ?gt_eqF.
by rewrite -EFinM mulrA q_cancel; exact h.
Qed.

End DecayJetComparisonSmallness.
