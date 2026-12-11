(** Giusti (2003), Proposition 10.1, p. 351, and Theorem 10.3,
    p. 352. The gradient of the squared-cutoff test is bounded
    by the gradient with one cutoff and the derivative of the
    cutoff multiplied by the difference quotient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import InnerProductUP InnerNorm InnerMetric Bilinear LinearBasis
  MeasureUP MeasureIntegralUP MeasurableFunctionUP PartialFunctionBasic
  SummableRealFunctionUP SummableRealArithmetic EllipticL2SquaredIntegral
  RadialHolderExtensionPolar VectorDaniellPairingMeasurability.
From Giusti2003 Require Import BoundaryPrincipalEnergy.
From Giusti2003 Require Import BoundaryVolumeLoad.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTestNorm.
Variables (R : realType) (X : choiceType) (H : lmodType R).
Variable dot : H -> H -> R.
Hypothesis hDot : is_inner_product dot.
Variables (k : nat) (basis : 'I_k -> H).
Hypothesis hBasis : is_basis basis.
Local Notation N := (inner_norm hDot).
Local Notation T := (inner_metric_space hDot).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable zeta : X -> R.
Variables P Z : X -> H.
Local Notation W := (giusti_10_1_cutoff_gradient zeta P Z).
Local Notation V := (giusti_10_1_squared_cutoff_gradient zeta P Z).
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : X -> T))).
Local Notation Sq f := (fun x => (N (f x))^+2).

Theorem giusti_10_1_squared_cutoff_test_square_bound a b :
  (forall x, `|zeta x| <= 1) -> M W -> M Z -> M V ->
  I (Sq W) a -> I (Sq Z) b ->
  exists c : R, I (Sq V) c /\ 0 <= c <= (Num.sqrt a+Num.sqrt b)^+2.
Proof.
move=> hZeta hW hZ hV ha hb.
have sq_nonnegative f s : I (Sq f) s -> 0 <= s.
  move=> hs.
  have h := @total_integral_nonnegative R X mu (Sq f) s%:E hm
    (fun x => sqr_ge0 (N (f x))) hs.
  by rewrite lee_fin in h.
have ha0 := sq_nonnegative _ _ ha.
have hb0 := sq_nonnegative _ _ hb.
have [r [hr hR]] := @giusti_10_1_volume_load_of_square_bound R X H dot hDot k basis hBasis
  mu hm W Z a b b hW hZ ha hb (lexx _).
pose S x := W x+Z x.
have square_sum (w z : H) : (N (w+z))^+2 = (N w)^+2+(N z)^+2+2*dot w z.
  rewrite !inner_norm_sqr (bilDl (inner_bilinear hDot)) !(bilDr (inner_bilinear hDot)).
  rewrite (inner_symmetric hDot z w); ring.
have eS : Sq S = fun x => Sq W x+Sq Z x+2*dot (W x) (Z x).
  by apply: funext=> x; exact: square_sum.
have hs : I (Sq S) (a+b+2*r).
  rewrite eS; exact: (real_total_integral_add hm (real_total_integral_add hm ha hb)
    (@real_total_integral_scale R X mu hm _ _ 2 hr)).
have hVM := (@elliptic_total_l2_squared_integral R X mu H dot hDot V hm hV).1.
have hDom x : `|Sq V x| <= Sq S x.
  have eV : V x = zeta x*:S x.
    have e : (2:R)*zeta x = zeta x+zeta x by ring.
    by rewrite /giusti_10_1_squared_cutoff_gradient /giusti_10_1_cutoff_gradient /S
      !scalerDr scalerA expr2 e scalerDl addrA.
  rewrite ger0_norm ?sqr_ge0 // eV inner_normZ exprMn.
  have hU : `|zeta x| ^+2 <= (1:R)^+2.
    by rewrite (ler_sqr (normr_ge0 (zeta x)) (@ler01 R)); exact: hZeta.
  rewrite expr1n in hU.
  have h := @ler_wpM2r R _ (sqr_ge0 (N (S x))) _ _ hU.
  by rewrite mul1r in h.
have [c [hc hC]] := @real_total_dominated_integral R X mu hm _ _ _ hVM hs hDom.
exists c; split=> //.
have hc0 := sq_nonnegative _ _ hc.
apply/andP; split=> //.
rewrite (ger0_norm hc0) in hC.
apply: le_trans hC _.
have hR' := le_trans (ler_norm r) hR.
rewrite expr2.
have ea := sqr_sqrtr ha0; have eb := sqr_sqrtr hb0.
rewrite expr2 in ea eb.
nra.
Qed.
End BoundaryTestNorm.
