(** Giusti (2003), section 8.4, p. 274, and Theorem 10.3, p. 352.
    The actual gradients of the smooth tangential tests converge
    to the field obtained by applying the same formula to the weak
    gradient and value representatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions InnerNorm EuclideanHomInnerCharts HilbertFormCompactness
  FiniteCoordinates RealNormUP NormMetric Hom NormClassOneUP NormHigherCurveDerivativeUP
  DifferenceQuotientBasics CurrentMapDifferential
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP MeasurableGraphEquivalence
  PartialFunctionBasic MeasurableNormPower RealPower RealPowerContinuity VectorDaniellHypotheses
  SummableRealFunctionUP ExtendedRealOrderLimit.
From Giusti2003 Require Import TangentialDifferenceTest TangentialDifferenceApproximation.
From Giusti2003 Require Import BoundaryCutoffApproximation TangentialTestGradient.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentialGradientClosure.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation hNH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation normal := (@coordinate_head R n).
Local Notation U := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation mu := (measure_restrict Leb U).
Local Notation hMu := (measure_restrict_is_measure hLeb U).
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Lim0 a := (extended_order_limit (fun j => (a j)%:E) 0).
Local Notation My f := (is_measure_measurable_function mu
  (partial_function_total (f : E -> real_norm_metric_space hNY))).
Local Notation Mh f := (is_measure_measurable_function mu
  (partial_function_total (f : E -> real_norm_metric_space hNH))).

Variables (e : X) (t : R).
Hypothesis hE : normal e = 0.
Hypotheses (hSepY : is_separable_normed_space hNY) (hSepH : is_separable_normed_space hNH).
Variables (zeta : X -> R^o) (J : X -> Hom X R^o) (L : R).
Hypothesis hJ : is_norm_class_one_field NX NS setT zeta J.
Hypotheses (hL : 0 <= L) (hZeta : forall x, `|zeta x| <= 1)
  (hBound : forall x q, `|J x q| <= L*NX q).
Local Notation d f := (difference_quotient_dir f e t).
Local Notation back f := (difference_quotient_dir f e (-t)).
Local Notation G v P := (fun x => (zeta x)^+2 *: P x+(2*zeta x)*:
  hom_comp (@scalar_coefficient_linear_map R Y (v x)) (J x)).
Local Notation test f := (giusti_10_3_tangential_test e zeta f t).

Local Lemma grad_cutoff_subtract (u v : X -> Y) (P Q : X -> H) x :
  G u P x-G v Q x = G (fun y => u y-v y) (fun y => P y-Q y) x.
Proof.
apply: hom_ext=> y.
have subE (F K : H) (q : X) : (F-K) q = F q-K q.
  have h : (F-K) q+K q = F q by rewrite -hom_addE subrK.
  by rewrite -h addrK.
rewrite subE !hom_addE !hom_scaleE !hom_compE !subE.
change ((zeta x)^+2 *: P x y+(2*zeta x)*:(J x y*:u x)-
    ((zeta x)^+2*:Q x y+(2*zeta x)*:(J x y*:v x)) =
  (zeta x)^+2*:(P x y-Q x y)+(2*zeta x)*:(J x y*:(u x-v x))).
by rewrite !scalerBr opprD addrACA.
Qed.

Theorem giusti_10_3_squared_cutoff_gradient_limit (u : X -> Y) (D : X -> H)
    (u_j : nat -> X -> Y) (D_j : nat -> X -> H) (a b : nat -> R) :
  (forall j, My (fun x => u_j j x-u x)) ->
  (forall j, Mh (fun x => D_j j x-D x)) ->
  (forall j, It (fun x => (NY (u_j j x-u x))^+2) (a j)) ->
  (forall j, It (fun x => (NH (D_j j x-D x))^+2) (b j)) ->
  (forall j, Mh (fun x => G (d (u_j j)) (d (D_j j)) x-G (d u) (d D) x)) ->
  Lim0 a -> Lim0 b ->
  exists c : nat -> R,
    (forall j, It (fun x => (NH (G (d (u_j j)) (d (D_j j)) x-G (d u) (d D) x))^+2) (c j)) /\ Lim0 c.
Proof.
move=> hU hD hA hB hM hAL hBL.
have [a' [ha' hAL']] := @giusti_10_3_tangential_difference_approximation R n Y NY hNY
  hSepY e hE t u u_j a hU hA hAL.
have [b' [hb' hBL']] := @giusti_10_3_tangential_difference_approximation R n H NH hNH
  hSepH e hE t D D_j b hD hB hBL.
pose f j x := d (u_j j) x-d u x.
pose p j x := d (D_j j) x-d D x.
have eG j : (fun x => G (d (u_j j)) (d (D_j j)) x-G (d u) (d D) x) = G (f j) (p j).
  by apply: funext=> x; rewrite grad_cutoff_subtract.
have hG j : Mh (G (f j) (p j)) by rewrite -eG; exact: hM.
have hSq j : is_measure_measurable_function mu
    (real_total_integrand (fun x => (NH (G (f j) (p j) x))^+2)).
  have h := @measurable_norm_positive_power R E H NH hNH mu hMu 2
    (partial_function_total (G (f j) (p j) : E -> real_norm_metric_space hNH)) (@ltr0n R 2) (hG j).
  apply: (@measurable_function_graph_equivalent R E _ mu _ _ _ h)=> x z.
  rewrite real_total_integrand_graph.
  pose y := G (f j) (p j) x.
  have eP := real_power_two (inner_norm_nonnegative hH y).
  split.
  - move=> [w [hw hz]]; change (y = w) in hw.
    by move: hz; rewrite -hw eP.
  move=> hz; exists y; split; first by [].
  by rewrite eP.
have [c [hc hCL]] := @giusti_10_3_squared_cutoff_gradient_approximation R n.+1 k E mu hMu
  zeta J L hL hZeta hBound f p b' a' hSq hb' ha' hBL' hAL'.
have hSub j : It (fun x => (NH (G (d (u_j j)) (d (D_j j)) x-G (d u) (d D) x))^+2) (c j).
  have eI : (fun x => (NH (G (d (u_j j)) (d (D_j j)) x-G (d u) (d D) x))^+2) =
      fun x => (NH (G (f j) (p j) x))^+2.
    apply: funext=> x.
    by rewrite (congr1 (fun F : X -> H => F x) (eG j)).
  by rewrite eI; exact: hc.
by exists c; split.
Qed.

Theorem giusti_10_3_tangential_gradient_closure (u : X -> Y) (D : X -> H)
    (u_j : nat -> X -> Y) (D_j : nat -> X -> H) (a b : nat -> R) :
  (forall j, is_norm_class_one_field NX NY setT (u_j j) (D_j j)) ->
  (forall j, My (fun x => u_j j x-u x)) ->
  (forall j, Mh (fun x => D_j j x-D x)) ->
  (forall j, It (fun x => (NY (u_j j x-u x))^+2) (a j)) ->
  (forall j, It (fun x => (NH (D_j j x-D x))^+2) (b j)) ->
  (forall j, Mh (fun x => G (d (u_j j)) (d (D_j j)) x-G (d u) (d D) x)) ->
  Lim0 a -> Lim0 b ->
  exists c : nat -> R,
    (forall j, It (fun x => (NH (@current_map_differential R n.+1 k setT (test (u_j j)) x-
      back (G (d u) (d D)) x))^+2) (c j)) /\ Lim0 c.
Proof.
move=> hSmooth hU hD hA hB hM hAL hBL.
have [c [hSub hCL]] := @giusti_10_3_squared_cutoff_gradient_limit u D u_j D_j a b
  hU hD hA hB hM hAL hBL.
have [d' [hd' hDL]] := @giusti_10_3_tangential_difference_approximation R n H NH hNH
  hSepH e hE (-t) (G (d u) (d D)) (fun j => G (d (u_j j)) (d (D_j j))) c hM hSub hCL.
exists d'; split=> // j.
have hEq : @current_map_differential R n.+1 k setT (test (u_j j)) =
    back (G (d (u_j j)) (d (D_j j))).
  by apply: funext=> x; exact: (@giusti_10_3_tangential_test_gradient R n k
    (u_j j) (D_j j) zeta J (hSmooth j) hJ e t x).
by rewrite hEq; exact: hd'.
Qed.
End TangentialGradientClosure.
