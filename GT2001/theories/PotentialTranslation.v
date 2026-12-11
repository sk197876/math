(** Gilbarg and Trudinger (2001), Lemma 7.14, p. 161, (7.36).
    Express the smooth-test integral in the original coordinates and
    restrict it to the domain using zero extension of the derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanAffineSubsetIntegral PartialFunctionUP MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral PartialZeroExtension
  RealSubsetIntegralGraph SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TranslatePotential.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation T := (inner_metric_space hX).
Local Notation N := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Variables (U : set X) (Du : X -> Hom X R^o) (x : X).
Local Notation G := (fun z : T => Du (x+z) (-z) / (N z)^+n).
Local Notation F := (fun y : T => Du y (x-y) / (N (y-x))^+n).

Theorem gt_7_14_translate_potential_formula (a : R) :
  (forall y, ~ U y -> Du y = 0) ->
  is_measure_integral Leb (real_total_integrand G) a%:E ->
  is_measure_subset_integral Leb (U : set T) (real_total_integrand F) a%:E.
Proof.
move=> hOff hInt.
pose tau (z : X) := x+z.
pose W := tau @^-1` U.
have hW : tau @` W = U.
  apply/seteqP; split=> [y [z hz <-]|y hy]; first exact: hz.
  exists (y-x).
  - change (U (x+(y-x))); by rewrite addrC subrK.
  - change (x+(y-x)=y); by rewrite addrC subrK.
have hSub : is_measure_subset_integral Leb (W : set T) (real_total_integrand G) a%:E.
  apply: (@real_subset_integral_total R T Leb W G G a%:E (fun _ _ => erefl _) _).2 hInt.
  move=> z hz; by rewrite (hOff (x+z) hz) hom_zeroE mul0r.
rewrite -hW.
apply: (@euclidean_translation_subset_integral_iff R n x W (real_total_integrand F) a%:E).2.
apply: (measure_integral_graph_equivalent _ hSub)=> z v.
rewrite !partial_function_zero_extension_graph.
have e1 : x+z-x = z by rewrite (addrC x z) addrK.
have e2 : x-(x+z) = -z by rewrite opprD addrA subrr add0r.
change ((W z /\ partial_function_graph (real_total_integrand G) z v) \/ (~ W z /\ v = 0%E) <->
    (W z /\ partial_function_graph (real_total_integrand F) (x+z) v) \/ (~ W z /\ v = 0%E)).
by rewrite !real_total_integrand_graph e1 e2.
Qed.
End TranslatePotential.
