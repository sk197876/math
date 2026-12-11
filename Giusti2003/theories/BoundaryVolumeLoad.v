(** Giusti (2003), Proposition 10.1, p. 351, and Theorem 10.3,
    p. 352. Quadratic bounds on the tangential test give the
    signed estimates for the volume and gradient loads. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import InnerProductUP InnerMetric InnerNorm
  LinearBasis MeasureUP MeasureIntegralUP
  PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP
  EllipticL2 EllipticL2PairingBound EllipticPairingGraphs RadialHolderExtensionPolar.
From Giusti2003 Require Import BoundaryEnergyPassage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section VolumeLoad.
Variables (R : realType) (X : choiceType) (V : lmodType R).
Variable dot : V -> V -> R.
Hypothesis hDot : is_inner_product dot.
Variables (k : nat) (basis : 'I_k -> V).
Hypothesis hBasis : is_basis basis.
Local Notation N := (inner_norm hDot).
Local Notation T := (inner_metric_space hDot).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation field f := (partial_function_total (f : X -> T)).
Local Notation M f := (is_measure_measurable_function mu (field f)).
Local Notation Sq f := (fun x => (N (f x))^+2).

Theorem giusti_10_1_volume_load_of_square_bound (g psi : X -> T) a b C :
  M g -> M psi -> I (Sq g) a -> I (Sq psi) b ->
  b <= C ->
  exists c : R, I (fun x => dot (g x) (psi x)) c /\
    `|c| <= Num.sqrt a*Num.sqrt C.
Proof.
move=> hg hpsi ha hb hBC.
have sq_nonnegative f s : I (Sq f) s -> 0 <= s.
  move=> hs.
  have h := @total_integral_nonnegative R X mu (Sq f) s%:E hm
    (fun x => sqr_ge0 (N (f x))) hs.
  by rewrite lee_fin in h.
have ha0 := sq_nonnegative _ _ ha.
have hb0 := sq_nonnegative _ _ hb.
have hC0 := le_trans hb0 hBC.
have hG : elliptic_l2_norm mu (field g) = (Num.sqrt a)%:E :=
  giusti_quadratic_mean_norm hm ha0 hg ha.
have hP : elliptic_l2_norm mu (field psi) = (Num.sqrt b)%:E :=
  giusti_quadratic_mean_norm hm hb0 hpsi hb.
have [r [hr hR]] := @elliptic_l2_pairing_bound R X V dot hDot k basis hBasis mu hm (field g) (field psi) _ _ hg hpsi hG hP.
exists r; split.
- exact: (@elliptic_total_pairing_integral_iff R X V dot mu g psi r%:E).1 hr.
apply: le_trans hR _.
apply: (@ler_wpM2l R (Num.sqrt a) (sqrtr_ge0 a)).
by rewrite -(ler_sqr (sqrtr_ge0 _) (sqrtr_ge0 _)) !sqr_sqrtr.
Qed.
End VolumeLoad.
