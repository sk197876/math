(** Federer (1969), 5.2.6, pp. 540–541. Regularization on
    an inward ball can use the whole-space regularization
    of 4.1.2, p. 348, since a cutoff equal to one on the
    compact region of the kernel leaves the original test
    actions unchanged there. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm HilbertFormCompactness RealNormUP NormMetric
  NormOpenDomainLaws NormDifferentialUP NormRegularity NormRegularityOperations
  SmoothCompactSet SmoothCompactCutoffUP SmoothCompactCutoffSealed
  SmoothTestSpaces SmoothTestEvaluation SmoothFunctionSupport CompactSupportFunctionUP
  ContinuousRealDual CompactTestDistributionExtension Distributions.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticDistributionCutoff.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun r : R^o => `|r|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space GX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation hT := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation E V hV := (@distribution_smooth_space R X R^o NX NS GX GS V hV).
Local Notation ev V hV := (@distribution_smooth_value R X R^o NX NS GX GS V hV).
Local Notation eLaw V hV := (@distribution_smooth_laws R X R^o NX NS GX GS V hV).
Local Notation D V hV := (@distribution_smooth_derivatives R X R^o NX NS GX GS V hV).
Local Notation dLaw V hV := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS V hV).
Local Notation DT V hV := (@distribution_test_space R X R^o NX NS GX GS V hV).
Local Notation DD V hV := (@distribution_space R X R^o NX NS GX GS V hV).
Local Notation tv V hV := (@distribution_test_value R X R^o NX NS GX GS V hV).
Local Notation dv V hV := (@distribution_value R X R^o NX NS GX GS V hV).

(** Source for [elliptic_distribution_cutoff_extension]:
    supporting localization in Federer 5.2.6, pp. 540–541.
    If a whole-space test vanishes outside K, its natural
    restriction has the same original distributional action.
    The cutoff and the extension are furnished by 4.1.2. *)
Theorem elliptic_distribution_cutoff_extension (T : DD U hU) (K : set X) :
  @compact XT K -> K `<=` U ->
  exists A : DD setT hT,
    forall (q : DT setT hT) (p : DT U hU),
      (forall x, ~ K x -> tv setT hT q x = 0) ->
      (forall x, U x -> tv U hU p x = tv setT hT q x) ->
      dv setT hT A q = dv U hU T p.
Proof.
move=> hK hKU.
pose Kc := @Build_smooth_compact_set R X NX GX U K hKU hK.
pose u := @SmoothCompactCutoff.value R X NX GX m (@coordinate_basis R m)
  (@coordinate_basisP R m) U Kc hU.
have hu := @SmoothCompactCutoff.laws R X NX GX m (@coordinate_basis R m)
  (@coordinate_basisP R m) U Kc hU.
have hLocal : norm_class_all_orders GX GS U u.
  move=> j; exact: (@norm_class_open_restriction R X R^o NX NS GX GS setT U u j
    (fun _ _ => Logic.I) hU (smooth_cutoff_class hu j)).
pose C := @Build_smooth_compact_set R X NX GX U
  (@real_function_support R XT u) (smooth_cutoff_support_in_domain hu) (smooth_cutoff_compact hu).
have hSupport : @real_function_support R XT u `<=` smooth_compact_carrier C by move=> x.
have hCont := continuous_real_dual_member_continuous T.
have [A hA] := @compact_test_distribution_extension_exists R X R^o NX NS GX GS U hU
  (E U hU) (E setT hT) (ev U hU) (ev setT hT) (eLaw U hU) (eLaw setT hT)
  (D U hU) (D setT hT) (dLaw U hU) (dLaw setT hT) u hLocal C hSupport (dv U hU T) hCont.
exists A=> q p hOff hp.
rewrite hA; congr (dv U hU T _).
apply: (smooth_test_values_extensional (eLaw U hU))=> x hx.
rewrite compact_test_extension_map_value //.
change (u x * tv setT hT q x = tv U hU p x).
rewrite (hp x hx).
case: (pselect (K x))=> hk; last by rewrite hOff // mulr0.
have [W [_ [hKW hOne]]] := smooth_cutoff_neighbourhood_plateau hu.
by rewrite /u (hOne x (hKW x hk)) mul1r.
Qed.
End EllipticDistributionCutoff.
