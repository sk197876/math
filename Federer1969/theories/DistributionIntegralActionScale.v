(** Federer (1969), 4.1.31(2), p. 390:
    compare bounded scalar normalizations of
    the local orientation densities. This
    supporting adapter applies the original
    integral homogeneity from 2.4.4(3), p. 82,
    to the abstract dual action already
    used in 4.1.5, pp. 349–350. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal.
From Federer Require Import Hom MeasureUP MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic DistributionIntegralFieldUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [distribution_integral_action_scaled]: the
    same scalar acts on the density
    and on its original test functional,
    supporting the overlap comparison of
    4.1.31(2), p. 390. Zero
    and negative scalars are retained. *)
Theorem distribution_integral_action_scaled (R : realType) (X : choiceType)
    (Y D E : lmodType R) (mu : set X -> \bar R) (hm : is_measure mu)
    (ed : Hom D (Hom Y R^o)) (xi : X -> D) (value : E -> X -> Y)
    (S : Hom E R^o) (c : R) :
  is_distribution_integral_action mu ed xi value S ->
  is_distribution_integral_action mu ed (fun x => c*:xi x) value (c*:S).
Proof.
move=> hAction phi.
have hIntegral := @real_total_integral_scale R X mu hm
  (fun x => ed (xi x) (value phi x)) (S phi) c (hAction phi).
have hPair : (fun x => ed (c*:xi x) (value phi x)) =
    (fun x => c*ed (xi x) (value phi x)).
  apply: funext=> x; by rewrite linearZ hom_scaleE.
rewrite hPair hom_scaleE; exact hIntegral.
Qed.
