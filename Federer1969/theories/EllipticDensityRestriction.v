(** Federer (1969), 5.2.6, p. 541. On the smaller
    balls the local representatives of a distribution
    agree on overlaps. The open restriction of 4.1.1
    gives the same original test integrals on each
    common domain. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP Distributions
  SmoothTestSpaces SmoothTestEvaluation MeasureIntegralUP MeasureSubsetIntegral
  RealSubsetIntegralGraph SummableRealFunctionUP EllipticDistributionLimitUP EllipticScalarRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticDensityRestriction.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation E W hW := (@distribution_smooth_space R X R^o NX NS GX GS W hW).
Local Notation ev W hW := (@distribution_smooth_value R X R^o NX NS GX GS W hW).
Local Notation hE W hW := (@distribution_smooth_laws R X R^o NX NS GX GS W hW).
Local Notation DT W hW := (@distribution_test_space R X R^o NX NS GX GS W hW).
Local Notation DD W hW := (@distribution_space R X R^o NX NS GX GS W hW).
Local Notation tv W hW := (@distribution_test_value R X R^o NX NS GX GS W hW).
Local Notation dv W hW := (@distribution_value R X R^o NX NS GX GS W hW).
Variables U V W : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hV : forall x, V x -> norm_domain_interior NX V x)
  (hW : forall x, W x -> norm_domain_interior NX W x).
Hypotheses (hVU : V `<=` U) (hWV : W `<=` V) (hWU : W `<=` U).
Local Notation L A B hA hB hAB := (@elliptic_extend_scalar_test R m A B hA hB hAB).
Local Notation Re A B hA hB hAB := (@elliptic_restrict_scalar_distribution R m A B hA hB hAB).
Variable T : DD U hU.

(** Source for [elliptic_restricted_density_nested]:
    the overlapping regular limits of Federer 5.2.6,
    p. 541, represent the same distribution on any
    common smaller open set. The hypothesis and
    conclusion use the original test spaces. *)
Lemma elliptic_restricted_density_nested (f : X -> R^o) :
  @is_elliptic_scalar_distribution_density R m V hV (Re V U hV hU hVU T) f ->
  @is_elliptic_scalar_distribution_density R m W hW (Re W U hW hU hWU T) f.
Proof.
move=> hf p.
pose q := L W V hW hV hWV p.
pose qU := L V U hV hU hVU q.
pose pU := L W U hW hU hWU p.
have hQ := @elliptic_extend_scalar_test_values R m W V hW hV hWV p.
have hQU := @elliptic_extend_scalar_test_values R m V U hV hU hVU q.
have hPU := @elliptic_extend_scalar_test_values R m W U hW hU hWU p.
have hSame : qU=pU.
  apply: (smooth_test_values_extensional (hE U hU))=> x _.
  change (tv U hU qU x = tv U hU pU x).
  by rewrite /qU /pU hQU hQ hPU.
have hEvalV := @elliptic_restrict_scalar_distribution_value R m V U hV hU hVU T q.
have hEvalW := @elliptic_restrict_scalar_distribution_value R m W U hW hU hWU T p.
pose g x := f x*tv W hW p x.
pose z := (dv U hU T pU)%:E.
have hI := hf q.
change (is_measure_subset_integral mu V
  (real_total_integrand (fun x => f x*tv V hV q x)) (dv V hV (Re V U hV hU hVU T) q)%:E) in hI.
rewrite hQ hEvalV in hI.
change (is_measure_subset_integral mu V (real_total_integrand g)
  (dv U hU T qU)%:E) in hI.
rewrite hSame in hI.
have hOff x : ~ W x -> g x=0.
  move=> hx.
  have h := @smooth_test_value_outside R X R^o NX NS GX GS W (E W hW) (ev W hW) (hE W hW) p x hx.
  change (tv W hW p x=0) in h.
  by rewrite /g h mulr0.
have hOffV x : ~ V x -> g x=0 by move=> hx; apply: hOff=> hy; exact: hx (@hWV x hy).
have hI' := (@real_subset_integral_total R X mu V g g z (fun _ _ => erefl _) hOffV).1 hI.
have hJ := (@real_subset_integral_total R X mu W g g z (fun _ _ => erefl _) hOff).2 hI'.
change (is_measure_subset_integral mu W (real_total_integrand g)
  (dv W hW (Re W U hW hU hWU T) p)%:E).
rewrite hEvalW; exact hJ.
Qed.
End EllipticDensityRestriction.
