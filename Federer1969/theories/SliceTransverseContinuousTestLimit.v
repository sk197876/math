(** Federer (1969), 4.3.11, p. 449: a weak slice limit with uniformly
    bounded mass on one chart also converges on its continuous
    pulled-back tests. Use the compact test approximation of 4.1.5,
    pp. 349–350, and the continuous-form action of 4.1.14, p. 372. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  AlternatingForms CurrentCoefficientNorms CurrentSpaces CurrentDomain CurrentPointEvaluation
  CurrentDensityUP CurrentIntegrationCriterion CurrentMassSealed NormalisedCurrentSealed CurrentOriginalBallFormula
  CurrentContinuousTestApproximation CurrentContinuousTestActionBound SmoothCompactSet
  PartialFunctionUP PartialFunctionBasic MapSliceLimitExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContinuousTestLimit.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N k : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation Form := (A_m X R^o k).
Local Notation NF := (@current_form_comass R h2 N k).
Local Notation hNF := (@current_form_comass_real_norm R h2 N k).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Local Notation UT := (current_domain R N U).
Local Notation C := (@current_space R h2 N U hU k).
Local Notation D := (@current_test_space R h2 N U hU k).
Local Notation M := (@CurrentMass.value R h2 N k U hU).
Local Notation spt := (@current_support R h2 N U hU k).
Local Notation cv := (@current_value R h2 N U hU k).
Local Notation tv := (@current_test_value R h2 N U hU k).
Local Notation Rep := (@is_integration_representable_current R h2 N k U hU).
Local Notation Action T hT := (@current_representation_lone_integral R h2 N k U hU T
  (@NormalisedCurrent.measure R h2 N k U hU T hT)
  (@NormalisedCurrent.auxiliary_density R h2 N k U hU T hT)
  (@NormalisedCurrent.laws R h2 N k U hU T hT)).
Local Notation Total phi := (partial_function_total
  (fun x : UT=>(phi (set_val x):real_norm_metric_space hNF))).
Variables (P : R->C) (S : C) (a r0 : R).
Hypotheses (ha : 0<=a) (hr0 : 0<r0) (hS : Rep S)
  (hMS : (M S<=a%:E)%E) (hSS : spt S `<=` smooth_compact_carrier K)
  (hMP : forall r, 0<r -> r<r0 -> (M (P r)<=a%:E)%E)
  (hSP : forall r, 0<r -> r<r0 -> spt (P r) `<=` smooth_compact_carrier K)
  (hWeak : forall psi : D, map_slice_radial_limit (fun r=>cv (P r) psi) (cv S psi)).
Variable phi : X->Form.
Hypothesis hCont : norm_class_zero NX NF U phi.

(** Source for [slice_transverse_continuous_test_limit]: pass to
    the continuous chart pullback in the proof of Federer 4.3.11,
    p. 449. The two approximation errors have the same mass cap. *)
Theorem slice_transverse_continuous_test_limit : forall e : R, 0<e ->
  exists d : R, 0<d /\ forall r : R, 0<r -> r<d -> forall hP : Rep (P r),
    `|Action (P r) hP (Total phi)-Action S hS (Total phi)| < e.
Proof.
move=> e he.
pose t := e/(3*(a+1)).
have hA : 0<a+1 := ltr_wpDl ha ltr01.
have h3 : 0<(3:R) := ltr0n R 3.
have ht : 0<t := divr_gt0 he (mulr_gt0 h3 hA).
have [psi hPsi] := @current_continuous_test_approximation_at_scale R h2 N k U hU K phi hCont t ht.
have hErr x : smooth_compact_carrier K x -> NF (phi x-tv psi x)<=t.
  move=> hx; rewrite (real_seminorm_subtract hNF.1); exact: ltW (hPsi x hx).
have et : t*a < e/3.
  have hNZ : 3*(a+1)!=0 by rewrite gt_eqF // mulr_gt0.
  have eT : t*(3*(a+1))=e by rewrite /t (divfK hNZ).
  have eA : t*(a+1)=e/3.
    apply: (can_inj (mulfK (lt0r_neq0 h3))).
    by rewrite -[t*(a+1)*3]mulrA [(a+1)*3]mulrC eT (divfK (lt0r_neq0 h3)).
  by rewrite -eA mulrDr mulr1 ltrDl.
have e3 : 0<e/3 := divr_gt0 he h3.
have [d [hd hD]] := @hWeak psi (e/3) e3.
exists (Num.min r0 d); split; first by rewrite lt_min hr0 hd.
move=> r hr; rewrite lt_min=> /andP [hrB hrD] hP.
have hLeft := @current_continuous_test_action_error_bound R h2 N k U hU K (P r) hP
  a t phi psi (@hMP r hr hrB) (@hSP r hr hrB) hCont (ltW ht) hErr.
have hRight := @current_continuous_test_action_error_bound R h2 N k U hU K S hS
  a t phi psi hMS hSS hCont (ltW ht) hErr.
have hMid := @hD r hr hrD.
pose A := Action (P r) hP (Total phi).
pose B := Action S hS (Total phi).
pose x := cv (P r) psi.
pose y := cv S psi.
have eqAB : A-B = (A-x)+((x-y)+(y-B)) by ring.
have hRight' : `|y-B|<e/3 by rewrite distrC; exact: le_lt_trans hRight et.
rewrite eqAB.
apply: le_lt_trans (ler_normD _ _) _.
apply: le_lt_trans (lerD (lexx _) (ler_normD _ _)) _.
apply: lt_le_trans (ltrD (le_lt_trans hLeft et) (ltrD hMid hRight')) _.
have eq3 : (e/3)+((e/3)+(e/3))=e.
  have -> : (e/3)+((e/3)+(e/3))=(e/3)*3 by ring.
  by rewrite divfK ?gt_eqF.
by rewrite eq3.
Qed.
End ContinuousTestLimit.
