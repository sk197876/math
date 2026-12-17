(** Federer (1969), 4.1.5, p. 349, and 4.2.1, pp. 395–396.
    The approximating compact tests for a closed sublevel can
    all be supported inside the open set carrying the original
    test. This keeps the sublevel action local in 4.3.18, p. 459. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws NormBoundedLinearTopology
  RealMetricBackground AlternatingForms CurrentCoefficientNorms CurrentSpaces
  CurrentSupportGeometry CurrentOpenRestriction CurrentOpenRestrictionLocality
  CompactSupportFunctionUP CompactContinuousFieldMultiplier CompactContinuousTestApproximation
  CompactContinuousDomainFields SmoothTestCompactContinuous CurrentSliceFlatLength.
From Federer Require Import CurrentCoefficientCompleteness.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentSublevelLocalTestApproximation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Y := (A_m X R^o m).
Local Notation NY := (@current_form_comass R h2 n m).
Local Notation hNY := (@current_form_comass_real_norm R h2 n m).
Local Notation Full := (@setT X).
Local Notation hFull := (fun x : X => fun _ : True => @norm_full_domain_interior R X NX x).
Local Notation D U hU := (@current_test_space R h2 n U hU m).
Local Notation ev U hU := (@current_test_value R h2 n U hU m).
Local Notation hE U hU := (@current_smooth_space_laws R h2 n U hU m).
Local Notation spt := (@current_test_support R h2 n m Full hFull).
Variable u : X -> R.
Hypothesis hu : continuous (u : XT -> real_line_metric R).

(** Source for [current_sublevel_local_test_approximation]: the
    compact smooth test approximation for the cutoff of Federer
    4.2.1, p. 395, on the given open set. *)
Theorem current_sublevel_local_test_approximation (O : set XT) r (phi : D Full hFull) :
  open O -> spt phi `<=` O -> exists psi : nat -> D Full hFull,
    (forall k, spt (psi k) `<=` O) /\
    (forall k x, NY (ev Full hFull (psi k) x-current_sublevel_ramp k r (u x)*:ev Full hFull phi x) <
      (k.+1%:R)^-1).
Proof.
move=> hO hPhi.
have hOi x : O x -> norm_domain_interior NX O x.
  move=> hx; apply: ((@norm_domain_interior_neighbourhood R X NX hNX O x).2).
  exact: (@open_nbhs_nbhs XT x O (conj hO hx)).
pose E := @current_open_test_extension R h2 n m O Full hOi hFull (subsetT O).
have hTest := @smooth_test_compact_continuous_field R X Y NX NY hNX hNY
  Full _ _ (hE Full hFull) phi.
have hNorm : @real_function_support R XT (fun x => NY (ev Full hFull phi x)) `<=` O.
  move=> x hx; apply: hPhi; split; first exact: Logic.I.
  apply: (@closureS XT [set z | NY (ev Full hFull phi z) <> 0] _ _ x hx).
  by move=> y hy hZero; apply: hy; rewrite hZero (real_seminorm_zero hNY.1).
have hEach k : exists theta : D Full hFull, spt theta `<=` O /\
    forall x, NY (ev Full hFull theta x-current_sublevel_ramp k r (u x)*:ev Full hFull phi x) <
      (k.+1%:R)^-1.
  have hField := @compact_continuous_field_multiplier R XT O Y NY hNY _ _
    (conj hTest.1 hNorm) (@current_sublevel_ramp_continuous R n u hu k r).
  have [P [K [hK [hKU [d [hd [hSupport hUniform]]]]]]] :=
    @compact_continuous_field_test_approximation R n Y NY hNY
      (@current_form_complete R h2 n m) O hOi _ _ (hE O hOi) _ hField.1 hField.2.
  have he : 0 < (k.+1%:R:R)^-1 by rewrite invr_gt0 ltr0n.
  have [a [ha hA]] := hUniform _ he.
  have hHalf : 0 < a/2 by rewrite divr_gt0 ?ltr0n.
  have hTwo : 0 < (2:R) by rewrite ltr0n.
  have hSmall : a/2 < a.
    by rewrite ltr_pdivrMr // -{1}(mulr1 a) ltr_pM2l //; change ((1%:R:R)<2%:R); rewrite ltr_nat.
  exists (E (P (a/2))); split.
  - rewrite current_open_test_extension_support.
    by move=> x hx; exact: hx.1.
  - move=> x; rewrite current_open_test_extension_values.
    exact: (hA _ hHalf hSmall x).
have [psi hPsi] := choice hEach.
by exists psi; split=> k; [exact: (hPsi k).1|exact: (hPsi k).2].
Qed.
End CurrentSublevelLocalTestApproximation.
