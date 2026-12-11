(** Federer (1969), 4.3.17(1), p. 457. The complete coordinate
    plane is invariant under the actual translations used to
    recenter the affine chart at its source point. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal.
From Federer Require Import
  Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanAdditiveGroup
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness FiniteCoordinates ExteriorGrading
  FiniteExteriorPowers AlternatingPairing CurrentSpaces CurrentEvaluation
  CurrentTranslations EuclideanFundamentalCurrent EuclideanLebesgueDimensions
  EuclideanPositiveAffineIntegral MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [current_tangent_fundamental_translation]: the
    original scalar change of variables under translations
    (2.7.16) cancels the sole change to the compact test in 4.1.18.
    This keeps the ordinary current on the recentered source. *)
Theorem current_tangent_fundamental_translation (R : realType)
    (h2 : (1 + 1 : R) != 0) n (a : R_n R n) :
  @current_translation_pushforward R h2 n n a
    (@euclidean_fundamental_current R h2 n) =
  @euclidean_fundamental_current R h2 n.
Proof.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose XI := inner_metric_space (@euclidean_inner_productP R n).
pose Full := @setT X.
pose hFull := fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x.
pose E := @euclidean_fundamental_current R h2 n.
pose Leb := @euclidean_lebesgue_measure R n.
pose top := e_lambda (@coordinate_basis R n) (ord_tuple n).
pose ev := @current_test_value R h2 n Full hFull n.
pose value := @current_value R h2 n Full hFull n.
apply: (@current_values_extensional R h2 n n Full hFull) => phi.
rewrite current_translation_pushforward_action.
pose F x := pairing top (ev phi x).
pose v := value E phi.
pose psi := @current_translation_test R h2 n n a phi.
have hI : is_measure_integral Leb (real_total_integrand F) v%:E :=
  @euclidean_fundamental_current_action R h2 n phi.
have hMoved := @euclidean_positive_affine_integral R n (-a : XI) 1
  F v ltr01 hI.
have hF : (fun x : XI => F (1^-1 *: (x - -a))) =
    (fun x : XI => pairing top (ev psi x)).
  apply: funext=> x.
  rewrite /psi /ev current_translation_test_values.
  by rewrite /F invr1 scale1r opprK /euclidean_translation addrC.
rewrite hF expr1n mul1r in hMoved.
exact: EFin_inj (measure_integral_unique
  (@euclidean_fundamental_current_action R h2 n psi) hMoved).
Qed.
