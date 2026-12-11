(** Giusti (2003), §10.4, pp. 369–370, from (10.61) to
    (10.62). Pass the signed volume load through quadratic
    convergence of the smooth tests used to test with the solution. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import InnerProductUP InnerMetric InnerNorm LinearBasis Bilinear
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness PartialFunctionBasic
  MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  ExtendedRealOrderLimit RealScalarOrderLimits RealErrorOrderLimit.
From Giusti2003 Require Import BoundaryVolumeLoad.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletVolumeLoadPassage.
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
Local Notation Lim z b := (extended_order_limit (fun j => (z j)%:E) (b%:E)).
Local Notation pair g psi := (fun x => dot (g x) (psi x)).

Theorem giusti_10_62_volume_load_passage (g psi : X -> V)
    (psi_j : nat -> X -> V) (a b : R) (err val : nat -> R) :
  M g -> M psi -> I (Sq g) a -> I (Sq psi) b ->
  (forall j, M (fun x => psi_j j x-psi x) /\ 0 <= err j /\
    I (Sq (fun x => psi_j j x-psi x)) (err j)) ->
  Lim err 0 ->
  (forall j, I (pair g (psi_j j)) (val j)) ->
  exists c : R, I (pair g psi) c /\ `|c| <= Num.sqrt a*Num.sqrt b /\ Lim val c.
Proof.
move=> hg hpsi hg2 hpsi2 hErr hLim hVal.
have [c [hc hC]] := @giusti_10_1_volume_load_of_square_bound R X V dot hDot k basis hBasis
  mu hm g psi a b b hg hpsi hg2 hpsi2 (lexx _).
exists c; split=> //; split=> //.
have hDiff j : `|val j-c| <= Num.sqrt a*Num.sqrt (err j).
  pose d x := psi_j j x-psi x.
  have [v [hv hvB]] := @giusti_10_1_volume_load_of_square_bound R X V dot hDot k basis hBasis
    mu hm g d a (err j) (err j) hg (hErr j).1 hg2 (hErr j).2.2 (lexx _).
  have hD := real_total_integral_subtract hm (hVal j) hc.
  have eD : (fun x => pair g (psi_j j) x-pair g psi x) = pair g d.
    by apply: funext=> x; rewrite /d (bilBr (inner_bilinear hDot)).
  rewrite eD in hD.
  by rewrite (EFin_inj (measure_integral_unique hD hv)).
apply: real_integral_error_comparison_limit hDiff _.
have hRoot : Lim (fun j => Num.sqrt (err j)) 0.
  apply: real_error_extended_order_limit=> epsilon hE.
  have hE2 : 0 < epsilon^+2 by rewrite exprn_gt0.
  have [J hJ] := @extended_finite_order_limit_error R err 0 _ hLim hE2.
  exists J=> j hj.
  have h := hJ j hj.
  rewrite subr0 (ger0_norm (hErr j).2.1) in h.
  rewrite subr0 (ger0_norm (sqrtr_ge0 _)) -(ltr_sqr (sqrtr_ge0 _) (ltW hE)).
  by rewrite sqr_sqrtr ?(hErr j).2.1.
by move: (real_scalar_order_limit (Num.sqrt a) hRoot); rewrite mulr0.
Qed.
End DirichletVolumeLoadPassage.
