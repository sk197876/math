(** Federer (1969), 5.2.3, p. 534: a strongly elliptic form on the
    space of linear maps controls the integrated square of the
    differential of every smooth compactly supported test. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom TensorUP Bilinear BilinearNegation
  GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerProductUP InnerNorm InnerMetric HilbertFormCompactness NormMetric RealNormUP
  SymmetricForms SymmetricFormWords SymmetricFormListSlots SymmetricOperatorNorm
  NormRegularity CurrentMapDifferential EuclideanLebesgueDimensions
  MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TwoForm.
Variable R : realType.
Variable V : lmodType R.

(** Source for [elliptic_form_value]: the value of the symmetric
    two-form on the symmetric product of two linear maps in
    Federer 5.2.3, p. 534. *)
Definition elliptic_form_value (A : S_m V R^o 2) (v w : V) : R :=
  A [tuple v; w].

(** Source for [elliptic_form_symmetric_bilinear]: the two slots
    in the integrand defining B in Federer 5.2.3, p. 534,
    make a symmetric bilinear form. *)
Lemma elliptic_form_symmetric_bilinear (A : S_m V R^o 2) :
  is_symmetric_bilinear (elliptic_form_value A).
Proof.
have he : (fun v w => sform_words A [:: v; w]) = elliptic_form_value A.
  apply: funext => v; apply: funext => w.
  exact: (@sform_wordsE R V R^o 2 A [tuple v; w]).
rewrite -he.
exact: (@symmetric_form_front_symmetric R V 2 A [::]).
Qed.

(** Source for [elliptic_form_value_bound]: the coefficient
    norm bound following the definition of A, Federer 5.2.3,
    p. 534, is the two-slot estimate of 1.10.5. *)
Lemma elliptic_form_value_bound (N : V -> R) (hN : is_real_norm N)
    (A : S_m V R^o 2) (M : R) :
  (symmetric_operator_norm hN.1 (fun r : R^o => (`|r|)%R) A <= M%:E)%E ->
  forall v w, `|elliptic_form_value A v w| <= M * N v * N w.
Proof.
move=> hM v w.
have hb := @symmetric_form_word_norm_bound R V R^o N
  (fun r : R^o => (`|r|)%R) hN (scalar_absolute_value_norm R).1
  2 A M hM [:: v; w] erefl.
change (is_true (`|sform_words A [tuple v; w]| <=
  M * \prod_(x <- [:: v; w]) N x)) in hb.
rewrite sform_wordsE !big_cons big_nil mulr1 mulrA in hb.
exact: hb.
Qed.
End TwoForm.

Section EllipticSystem.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).

(** Source for [is_elliptic_system_test]: the usual smooth
    test from 4.1.1, pp. 344–345, used for strongly
    elliptic systems in 5.2.3, p. 534. *)
Definition is_elliptic_system_test (U : set X) (theta : X -> Y) :=
  norm_class_all_orders GX GY U theta /\
  exists K : set X,
    compact [set x : T | K x] /\ K `<=` U /\
    forall x, ~ K x -> theta x = 0.

(** Source for [is_elliptic_energy]: the signed
    integral B(eta,zeta) over U, Federer 5.2.3,
    p. 534, interpreted with the actual integral graph. *)
Definition is_elliptic_energy (U : set X) (A : X -> S_m H R^o 2)
    (eta zeta : X -> H) (b : R) :=
  is_measure_subset_integral mu [set x : T | U x]
    (real_total_integrand
      (fun x : T => elliptic_form_value (A x) (eta x) (zeta x))) b%:E.

(** Source for [is_elliptic_gradient_square]: the square of
    the Lebesgue L² norm of the gradient on U, Federer
    5.2.3, p. 534, with the Hom inner norm of 1.7.9. *)
Definition is_elliptic_gradient_square (U : set X)
    (eta : X -> H) (s : R) :=
  is_measure_subset_integral mu [set x : T | U x]
    (real_total_integrand
      (fun x : T => (inner_norm hH (eta x)) ^+ 2)) s%:E.

(** Source for [is_strong_ellipticity_bound]: the integral
    inequality defining a bound c for a constant strongly
    elliptic form in Federer 5.2.3, p. 534. *)
Definition is_strong_ellipticity_bound (A : S_m H R^o 2) (c : R) :=
  0 < c /\
  forall theta, is_elliptic_system_test setT theta ->
  let D := @current_map_differential R m k setT theta in
  exists b s,
    is_elliptic_energy setT (fun _ => A) D D b /\
    is_elliptic_gradient_square setT D s /\ c * s <= b.

(** Source for [is_strongly_elliptic_form]: the existence of
    a positive bound in Federer 5.2.3, p. 534. *)
Definition is_strongly_elliptic_form (A : S_m H R^o 2) :=
  exists c, is_strong_ellipticity_bound A c.
End EllipticSystem.
