(** Federer (1969), 4.1.28, p. 385:
    a support-trimmed weak limit retains the mass
    error of the original approximation. Test T-Q
    against the original smooth cutoffs in [0,1]
    equal to one near spt T, then pass
    to the already identified scalar action limit.
    No normality or mass of T alone is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormBoundedLinearTopology
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms AlternatingZero AlternatingProduct
  ScalarCoefficients ZeroFormScalarProduct CurrentCoefficientNorms CurrentSpaces
  SmoothCompactSet SmoothCompactCutoffUP SmoothFunctionSpaceUP SmoothTestSpaces
  SmoothTestEvaluation CurrentTestFormProduct CurrentTestNearSupportAgreement
  CurrentPointEvaluation
  CurrentMassUP CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentGlobalComassSealed CurrentGlobalComassBound ExtendedSupremumUP
  ExtendedRealOrderTopology ExtendedRealOrderLimit RealScalarOrderLimits
  RealDifferenceOrderLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MassCutoffComparison.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation DT := (@current_test_space R h2 n U hU m).
Local Notation E0 := (@current_smooth_space R h2 n U hU 0%N).
Local Notation N := (@current_form_comass R h2 n m).
Local Notation ev := (@current_test_value R h2 n U hU m).
Local Notation action := (@current_value R h2 n U hU m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Local Notation C := (@current_space R h2 n U hU m).

(** Source for [current_mass_cutoff_comparison]: supporting
    the literal original support trimming in the proof
    of 4.1.28, p. 385. The weak action
    limit S is arbitrary; the chart consumer proves
    that limit from 4.1.25 and 2.4.9. *)
Theorem current_mass_cutoff_comparison
    (T Q S : C) (K : smooth_compact_set hNX U)
    (hSupport : @current_support R h2 n U hU m T `<=` smooth_compact_carrier K)
    (chi : nat -> X -> R) (gamma : nat -> E0)
    (hChi : forall i, is_smooth_compact_cutoff hNX U (smooth_compact_carrier K) (chi i))
    (hBounds : forall i x, 0 <= chi i x <= 1)
    (hValues : forall i x, U x -> @current_smooth_value R h2 n U hU 0%N (gamma i) x=
      @zero_form R X R^o (chi i x)) :
  (M (T-Q)< +oo)%E ->
  (forall phi : DT, extended_order_limit
    (fun i => (action Q (@current_test_form_product R h2 n 0%N m U hU (gamma i) phi))%:E)
    (action S phi)%:E) ->
  (M (T-S)<=M (T-Q))%E.
Proof.
move=> hFinite hLimit.
have [b [hb hMass]] := @current_finite_mass_value R h2 n m U hU (T-Q) hFinite.
rewrite hMass.
apply: (extended_supremum_least (@CurrentMass.laws R h2 n m U hU (T-S)))=> z [phi [hUnit <-]].
pose P i := @current_test_form_product R h2 n 0%N m U hU (gamma i) phi.
have hPoint x (hx : U x) : N (ev phi x)<=1 :=
  (@current_global_comass_bound R h2 n m U (ev phi) 1).1 hUnit x hx.
have hPValues i x (hx : U x) : ev (P i) x=chi i x*:ev phi x.
  rewrite (@current_test_form_product_values R h2 n 0%N m U hU (gamma i) phi x hx)
    (@hValues i x hx) original_zero_form_wedge_scalar.
  by [].
have hPUnit i : (@CurrentGlobalComass.value R h2 n m U (ev (P i))<=1)%E.
  apply: (@current_global_comass_bound R h2 n m U (ev (P i)) 1).2=> x hx.
  rewrite (hPValues i x hx) (real_seminorm_scale (@current_form_comass_real_norm R h2 n m).1).
  have /andP [hNonnegative hAtMost] := hBounds i x.
  rewrite (ger0_norm hNonnegative).
  have hScaled := ler_wpM2l hNonnegative (hPoint x hx).
  rewrite mulr1 in hScaled; exact: le_trans hScaled hAtMost.
have hTValues i : action T (P i)=action T phi.
  have [W [hW [hKW hOne]]] := smooth_cutoff_neighbourhood_plateau (hChi i).
  have hUOpen : @open (real_norm_metric_space hNX) U.
    rewrite openE=> x hx.
    exact: (@norm_domain_interior_neighbourhood R X NX hNX U x).1 (@hU x hx).
  apply: (@current_test_near_support_values_equal R h2 n m U hU T (P i) phi
    (W `&` U) (openI hW hUOpen)).
  - move=> x hx; split; first exact: hKW x (hSupport x hx).
    exact: smooth_compact_in_domain K x (hSupport x hx).
  - move=> x [hxW hxU]; by rewrite (hPValues i x hxU) (hOne x hxW) scale1r.
have hErrors i : action T phi-action Q (P i)<=b.
  have hBound := @current_mass_unit_absolute R h2 n m U hU (T-Q) (P i) (hPUnit i).
  rewrite hMass lee_fin in hBound.
  have hAction : action (T-Q) (P i)=action T phi-action Q (P i).
    pose E := @current_point_evaluation R h2 n m U hU (P i).
    have hDifference := linB (hom_linear E) T Q.
    change (action (T-Q) (P i)=action T (P i)-action Q (P i)) in hDifference.
    by rewrite (hTValues i) in hDifference.
  rewrite hAction in hBound.
  exact: le_trans (ler_norm _) hBound.
have hDifference := @real_difference_order_limit R
  (fun _ : nat => action T phi) (fun i => action Q (P i))
  (action T phi) (action S phi)
  (@real_constant_order_limit R (action T phi)) (hLimit phi).
have hAction : action (T-S) phi=action T phi-action S phi.
  exact: (linB (hom_linear (@current_point_evaluation R h2 n m U hU phi)) T S).
rewrite hAction lee_fin leNgt; apply/negP=> hTooLarge.
have hTooLargeExtended : (b%:E<(action T phi-action S phi)%R%:E)%E.
  by rewrite lte_fin.
have [i hi] := hDifference.1 b%:E hTooLargeExtended.
have hStrict := hi i (leqnn i).
rewrite lte_fin in hStrict.
have hContradiction := lt_le_trans hStrict (hErrors i).
by rewrite ltxx in hContradiction.
Qed.
End MassCutoffComparison.
