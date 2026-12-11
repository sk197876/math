(** Federer (1969), 5.2.6, pp. 540–541. Test
    restriction between the original ball and its
    inner balls uses the dual of extension by zero
    from 4.1.1, p. 345. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormDifferentialUP Distributions
  DistributionOpenRestriction SmoothTestEvaluation TestZeroExtensionSealed TestZeroExtensionLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticScalarRestriction.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E W hW := (@distribution_smooth_space R X R^o NX NS GX GS W hW).
Local Notation ev W hW := (@distribution_smooth_value R X R^o NX NS GX GS W hW).
Local Notation hE W hW := (@distribution_smooth_laws R X R^o NX NS GX GS W hW).
Local Notation D W hW := (@distribution_smooth_derivatives R X R^o NX NS GX GS W hW).
Local Notation hD W hW := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS W hW).
Local Notation DT W hW := (@distribution_test_space R X R^o NX NS GX GS W hW).
Local Notation DD W hW := (@distribution_space R X R^o NX NS GX GS W hW).
Local Notation tv W hW := (@distribution_test_value R X R^o NX NS GX GS W hW).
Local Notation dv W hW := (@distribution_value R X R^o NX NS GX GS W hW).
Variables V W : set X.
Hypotheses (hV : forall x, V x -> norm_domain_interior NX V x)
  (hW : forall x, W x -> norm_domain_interior NX W x)
  (hVW : V `<=` W).

(** Source for [elliptic_extend_scalar_test]: the original
    zero extension of the test, Federer 5.2.6, p. 541. *)
Definition elliptic_extend_scalar_test : Hom (DT V hV) (DT W hW) :=
  @TestZeroExtension.operator R X R^o NX NS GX GS V W hW hVW
    (E V hV) (E W hW) (ev V hV) (ev W hW) (hE V hV) (hE W hW).

(** Source for [elliptic_extend_scalar_test_values]:
    the zero extension leaves the scalar test unchanged
    on its inner ball and zero elsewhere, Federer 5.2.6,
    p. 541. Both representatives already have zero values
    away from the original test support. *)
Lemma elliptic_extend_scalar_test_values (p : DT V hV) :
  tv W hW (elliptic_extend_scalar_test p) = tv V hV p.
Proof.
apply: funext=> x.
exact: (@test_zero_extension_value R X R^o NX NS GX GS V W
  (E V hV) (E W hW) (ev V hV) (ev W hW) (hE V hV) (hE W hW) _
  (@TestZeroExtension.laws R X R^o NX NS GX GS V W hW hVW
    (E V hV) (E W hW) (ev V hV) (ev W hW) (hE V hV) (hE W hW)) p x).
Qed.

(** Source for [elliptic_restrict_scalar_distribution]:
    the restriction of the scalar distributions to
    the inner ball in Federer 5.2.6, p. 541, uses the
    exact continuous dual map of 4.1.1, p. 345. *)
Definition elliptic_restrict_scalar_distribution : Hom (DD W hW) (DD V hV) :=
  @distribution_open_restriction R X R^o NX NS GX GS V W hV hW hVW
    (E V hV) (E W hW) (ev V hV) (ev W hW) (hE V hV) (hE W hW)
    (D V hV) (D W hW) (hD V hV) (hD W hW).

(** Source for [elliptic_restrict_scalar_distribution_value]:
    evaluating the restriction means evaluating the
    original distribution on the extended test, Federer
    4.1.1, p. 345, and 5.2.6, p. 541. *)
Lemma elliptic_restrict_scalar_distribution_value (T : DD W hW) (p : DT V hV) :
  dv V hV (elliptic_restrict_scalar_distribution T) p =
  dv W hW T (elliptic_extend_scalar_test p).
Proof.
exact: (@distribution_open_restriction_evaluation R X R^o NX NS GX GS V W hV hW hVW
  (E V hV) (E W hW) (ev V hV) (ev W hW) (hE V hV) (hE W hW)
  (D V hV) (D W hW) (hD V hV) (hD W hW) T p).
Qed.
End EllipticScalarRestriction.
