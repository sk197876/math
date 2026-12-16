(** Menne (2012), §7.1, pp. 39–40.
    Constant, strongly elliptic symmetric forms on the Euclidean
    space of gradients, and the sign convention for the weak system. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm HilbertFormCompactness RealNormUP
  SymmetricForms SymmetricOperatorNorm CurrentMapDifferential
  EllipticSystemForms.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConstantCoefficientSystem.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation hNH := (inner_norm_real_norm hH).
Local Notation A := (S_m H R^o 2).

(** Source for [menne_7_1_elliptic_coefficients]: the constant
    coefficient data in §7.1, p. 39. The target dimension k is
    n-m in the paper. *)
Definition menne_7_1_elliptic_coefficients (c M : R) (a : A) :=
  [ /\ (0 < m)%N, (0 < k)%N, c <= M,
    (symmetric_operator_norm hNH.1 (fun s : R^o => (`|s|)%R) a <= M%:E)%E &
    is_strong_ellipticity_bound a c ].

(** Source for [menne_7_1_bilinear_bound]: the bound on the two
    slots of Upsilon in §7.1, p. 39. Use the same operator norm as
    the definition of the constant coefficient data. *)
Lemma menne_7_1_bilinear_bound (c M : R) (a : A) :
  menne_7_1_elliptic_coefficients c M a -> forall s t : H,
    `|elliptic_form_value a s t| <= M * NH s * NH t.
Proof.
move=> [_ _ _ hM _].
exact: (@elliptic_form_value_bound R H NH hNH a M hM).
Qed.

(** Source for [menne_7_1_signed_weak_equation]: the integral
    on the left side in §7.1, p. 40, and in Lemma 7.6, p. 41.
    The field Du here is the weak gradient of the candidate. *)
Definition menne_7_1_signed_weak_equation (U : set X) (a : A)
    (Du : X -> H) (T : (X -> Y) -> R) :=
  forall theta : X -> Y, is_elliptic_system_test U theta ->
    is_elliptic_energy U (fun _ => a)
      (@current_map_differential R m k U theta) Du (- T theta).

End ConstantCoefficientSystem.
