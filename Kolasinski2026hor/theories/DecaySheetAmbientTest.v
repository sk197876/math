(** Kolasiński, Lemma 9.18. Extend the base test by zero and
    construct the ambient vertical variation with the chosen normal
    cutoff. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanRectangularAdjoint NormRegularity NormDifferentialUP NormDifferentialScalarProduct
  CurrentMapDifferential CoveringFamilyUP EllipticSystemForms EllipticTestExtension.
From Allard Require Import AllardGrassmann AllardFirstVariation.
From MK2 Require Import Section8LemmaSetting DecaySheetVerticalTest DecaySheetNormalCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetAmbientTest.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GA := (projection_grassmann R n k).
Variables (T : GA) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation i := (euclidean_rectangular_adjoint q).
Variable s : R.
Local Notation U := (@metric_open_ball R (X k) (0:X k) (64*s)).
Variable theta : E k -> E l.
Local Notation Dtheta := (@current_map_differential R k l setT theta).
Local Notation DV z := (hom_comp i (hom_comp (Dtheta (p z)) p)).

Theorem mk2_9_18_ambient_vertical_test :
  0 < s -> mk2_8_2_projections T p q -> is_elliptic_system_test U theta ->
  exists (Z : E n -> E n) (DZ : E n -> Hom (E n) (E n)),
    [ /\ is_first_variation_test_field setT Z DZ,
      (forall z, 64*s <= N k (p z) \/ 256*s <= N l (q z) -> Z z = 0 /\ DZ z = 0),
      (forall z, N l (q z) < 128*s -> Z z = i (theta (p z)) /\ DZ z = DV z) &
      forall x, U x -> Dtheta x = @current_map_differential R k l U theta x ].
Proof.
move=> s0 frame test.
have [agree off_D] := @elliptic_test_restricted_gradient R k l U theta test.
have [smooth _] := @elliptic_test_whole_extension R k l U theta test.
have derivative x := @current_map_differential_actual R k l setT theta smooth x Logic.I.
have off_theta x : 64*s <= N k x -> theta x = 0 /\ Dtheta x = 0.
  move=> hx.
  have outside : ~ U x.
    rewrite /metric_open_ball /mkset inner_metric_distanceE sub0r inner_normN.
    by rewrite ltNge hx.
  split; last exact: off_D x outside.
  have [_ [C [_ [C_U off]]]] := test.
  apply: off=> Cx; exact: outside (C_U x Cx).
have [omega [Domega [smooth_omega diff_omega off_omega plateau_omega]]] := @mk2_9_18_normal_cutoff_exists R l s s0.
have [test_Z off_Z plateau_Z] := @mk2_9_18_normal_cutoff_test R k l T p q s theta Dtheta omega Domega
  frame smooth derivative off_theta smooth_omega diff_omega off_omega plateau_omega.
eexists _, _; split; [exact: test_Z|exact: off_Z|exact: plateau_Z|exact: agree].
Qed.

End DecaySheetAmbientTest.
