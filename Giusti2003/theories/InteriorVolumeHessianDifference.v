(** Giusti (2003), section 10.2, proof of (10.38)–(10.39).
    In the homogeneous comparison, the actual weak Hessian is
    the difference of the original and zero-trace Hessians.
    Identify it with the derivatives of the harmonic map. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormInequalities Hom
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP
  SymmetricForms EllipticSystemForms CurrentMapDifferential
  ClassOneWeakHarmonic EllipticInwardBalls ConstantEllipticHarmonic EllipticHessian EllipticDirectionalDerivative CoveringFamilyUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import InteriorHarmonicWeakHessian BoundaryWeakComparisonSubtraction.
From Giusti2003 Require Import InteriorHomogeneousComparison.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorVolumeHessianDifference.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (z : E) (r : R).
Hypothesis hr : 0 < r.
Local Notation U := (metric_open_ball z r).
Local Notation hU := (@elliptic_euclidean_ball_interior R m z r).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation MY f a := (M YT f /\ I (fun x => (NY (f x))^+2) a).
Local Notation MH f a := (M HT f /\ I (fun x => (NH (f x))^+2) a).
Local Notation D f := (@current_map_differential R m k U f).
Local Notation e := (@coordinate_basis R m).
Local Notation wd f i g := (@has_weak_derivative R m U hU 1%N
  (gt_one_coordinate_multiindex i) f g).
Local Notation Dw f i := (@elliptic_directional_derivative R m k U (e i) f).
Variable A : S_m H R^o 2.
Hypothesis hA : is_strongly_elliptic_form A.
Local Notation a := (elliptic_form_value A).

Theorem giusti_10_38_interior_hessian_difference
    (u v : X -> Y) (F G : X -> H) (P Q : 'I_m -> X -> H) a0 a1 b0 b1 :
  MY u a0 -> MY v a1 -> MH F b0 -> MH G b1 ->
  (forall i j, wd (fun x => u x j) i (fun x => F x (e i) j)) ->
  (forall i j, wd (fun x => v x j) i (fun x => G x (e i) j)) ->
  (forall i l j, wd (fun x => F x (e l) j) i (fun x => P i x (e l) j)) ->
  (forall i l j, wd (fun x => G x (e l) j) i (fun x => Q i x (e l) j)) ->
  (forall phi, is_elliptic_system_test U phi -> exists s : R,
    I (fun x => a (F x) (D phi x)) s /\ I (fun x => a (G x) (D phi x)) s) ->
  exists w : X -> Y, is_constant_elliptic_harmonic U A w /\
    measure_almost_everywhere mu
      [set x : E | forall i l j, D (Dw w l) x (e i) j = P i x (e l) j-Q i x (e l) j].
Proof.
move=> hu hv hF hG hDF hDG hP hQ hEq.
have [w [hW hX0]] := @giusti_10_32_interior_homogeneous_comparison R m k z r hr A hA
  u v F G a0 a1 b0 b1 hu hv hF hG hDF hDG hEq.
pose V x := F x-G x.
pose W i x := P i x-Q i x.
have hV : measure_almost_everywhere mu [set x : E | V x=D w x].
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hX0)=> x [_ h].
  exact: esym h.
have hDW i l j : wd (fun x => V x (e i) j) l (fun x => W l x (e i) j).
  have e0 : (fun x => V x (e i) j) = fun x => F x (e i) j-G x (e i) j.
    by apply: funext=> x; rewrite /V giusti_10_32_hom_difference_entry.
  have e1 : (fun x => W l x (e i) j) = fun x => P l x (e i) j-Q l x (e i) j.
    by apply: funext=> x; rewrite /W giusti_10_32_hom_difference_entry.
  rewrite e0 e1.
  exact: (@giusti_10_32_subtract_weak_derivatives R m U hU 1%N
    (gt_one_coordinate_multiindex l) _ _ _ _ (hP l i j) (hQ l i j)).
have [_ hD] := @giusti_10_30_interior_harmonic_weak_hessian R m k z r A w V W hW hV hDW.
exists w; split; first exact hW.
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hD)=> x hx i l j.
by rewrite (hx l i j) /W giusti_10_32_hom_difference_entry.
Qed.
End InteriorVolumeHessianDifference.
