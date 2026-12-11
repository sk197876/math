(** Giusti (2003), Proposition 10.1, pp. 350–351, and (10.8).
    Integrate the pointwise product bound on the cutoff terms by
    Schwarz's inequality for the two actual quadratic moments. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealNormUP NormMetric InnerProductUP InnerMetric InnerNorm
  HilbertFormCompactness MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  EllipticL2 PartialNormProduct MeasureHolderNormProduct
  VectorDaniellPairingMeasurability RadialHolderExtensionPolar.
From Giusti2003 Require Import BoundaryEnergyPassage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryPairingSquareBound.
Variables (R : realType) (X : choiceType) (H : lmodType R).
Variable dot : H -> H -> R.
Hypothesis hDot : is_inner_product dot.
Local Notation N := (inner_norm hDot).
Local Notation G := (inner_norm_real_norm hDot).
Local Notation E := (inner_metric_space hDot).
Local Notation T := (real_norm_metric_space G).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Pt f := (partial_function_total (f : X -> T)).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : X -> E))).
Variables (P Q : X -> H) (f : X -> R).

Theorem giusti_10_1_pairing_from_square_moments (C a b : R) :
  0 <= C -> M P -> M Q ->
  I (fun x => (N (P x))^+2) a -> I (fun x => (N (Q x))^+2) b ->
  is_measure_measurable_function mu (real_total_integrand f) ->
  (forall x, `|f x| <= C*N (P x)*N (Q x)) ->
  exists c : R, I f c /\ `|c| <= C*Num.sqrt a*Num.sqrt b.
Proof.
move=> hC hP hQ hA hB hF hPt.
have nonneg (w : X -> H) s : I (fun x => (N (w x))^+2) s -> 0 <= s.
  move=> hs.
  have h := @total_integral_nonnegative R X mu _ _ hm (fun x => sqr_ge0 (N (w x))) hs.
  by rewrite lee_fin in h.
have h2 : (1:R) <= 2 by rewrite ler1n.
have hConj : ((2:R)^-1 + 2^-1 = 1).
  have e : (1+1:R) = 2 by ring.
  by rewrite -{1 2}[2^-1]mulr1 -mulrDr e mulVf ?pnatr_eq0.
have [d [_ [hd hdB]]] := @measure_holder_finite_norms R X H H N N G G mu hm 2 2
  (Num.sqrt a) (Num.sqrt b) (Pt P) (Pt Q) h2 h2 hConj
  (elliptic_inner_norm_measurable hm hP) (elliptic_inner_norm_measurable hm hQ)
  (giusti_quadratic_mean_norm hm (nonneg _ _ hA) hP hA)
  (giusti_quadratic_mean_norm hm (nonneg _ _ hB) hQ hB).
have hProd : I (fun x => N (P x)*N (Q x)) d.
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hd)=> x z.
  rewrite (@partial_norm_product_graph R X H H N N G G (Pt P) (Pt Q)) real_total_integrand_graph.
  split.
  - by move=> [p [q [<- [<- ->]]]].
  by move=> hz; exists (P x), (Q x).
have hMajor := @real_total_integral_scale R X mu hm _ d C hProd.
have hPoint x : `|f x| <= C*(N (P x)*N (Q x)) by rewrite mulrA.
have [c [hc hCB]] := @real_total_dominated_integral R X mu hm _ _ _ hF hMajor hPoint.
exists c; split=> //.
rewrite -mulrA.
exact: le_trans hCB (@ler_wpM2l R C hC _ _ hdB).
Qed.
End BoundaryPairingSquareBound.
