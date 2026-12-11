(** Allard (1972), 4.11, p. 442.
    Lower semicontinuity of the first variation on open sets
    of the Euclidean ambient space follows by testing the weak
    convergence with the compactly supported integrand of 4.2. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal ereal topology normedtype sequences.
From Federer Require Import EuclideanInnerProduct InnerMetric CompactSupportFunctionUP.
From Allard Require Import AllardGrassmann AllardFirstVariationFunctional
  AllardFirstVariation AllardWeakTopology AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section FirstVariationLowerLimit.
Variables (R : realType) (n k : nat).
Local Notation GB := (grassmann_bundle R n k).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).

(** Source for [allard_4_11]: Allard 4.11, p. 442, in the Euclidean
    ambient space. Take a lower limit of the first-variation bounds
    for each admissible test field and then take their supremum. *)
Theorem allard_4_11 (V_ : nat -> set GB -> \bar R) (V : set GB -> \bar R)
    (G : set E) :
  (forall f : GB -> R, @compactly_supported_continuous_functions R GB f ->
    (fun j => radon_value (V_ j) f) @ \oo --> radon_value V f) ->
  open G ->
  total_first_variation V G <=
    limn_einf (fun j => total_first_variation (V_ j) G).
Proof.
move=> converges open_G.
rewrite total_first_variation_open //; apply: ge_ereal_sup.
move=> _ [g [Dg [admissible_g ->]]].
have [test_g _ _] := admissible_g.
have values_converge :
    (fun j => first_variation (V_ j) Dg) @ \oo --> first_variation V Dg.
  rewrite /first_variation.
  exact (converges (@simplified_first_variation_integrand R n k Dg)
    (@first_variation_integrand_K R n k g Dg test_g)).
apply: limn_einf_ge=> a below.
have a_below : (a < first_variation V Dg)%R by move: below; rewrite lte_fin.
apply: filterS (real_cvg_eventually_gt values_converge a_below)=> j smaller.
have a_below_j : (a%:E < (first_variation (V_ j) Dg)%:E) by rewrite lte_fin.
apply: le_trans (ltW a_below_j) _.
rewrite total_first_variation_open //.
apply: ereal_sup_ubound.
by exists g, Dg.
Qed.

End FirstVariationLowerLimit.
