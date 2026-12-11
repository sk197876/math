(** Federer (1969), 5.2.6, pp. 540–541. Test functions
    on the inward ball are extended by zero. The
    convolution, its distributional action and the
    action of each first derivative are all taken on
    the original open sets. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormRegularity NormRegularityOperations Distributions SmoothCompactSet
  SmoothTestSpaces SmoothTestEvaluation SmoothTestRepresentation SmoothFunctionSupport
  TestDirectionalValues TestZeroExtensionSealed TestZeroExtensionLaws TestZeroExtensionDirectional
  MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP RealSubsetIntegralGraph
  SmoothingDilationSealed SmoothingKernelSealed
  EllipticGlobalSmoothing.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticLocalSmoothing.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation E V hV := (@distribution_smooth_space R X R^o NX NS GX GS V hV).
Local Notation ev V hV := (@distribution_smooth_value R X R^o NX NS GX GS V hV).
Local Notation hE V hV := (@distribution_smooth_laws R X R^o NX NS GX GS V hV).
Local Notation D V hV := (@distribution_smooth_derivatives R X R^o NX NS GX GS V hV).
Local Notation hD V hV := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS V hV).
Local Notation DT V hV := (@distribution_test_space R X R^o NX NS GX GS V hV).
Local Notation DD V hV := (@distribution_space R X R^o NX NS GX GS V hV).
Local Notation tv V hV := (@distribution_test_value R X R^o NX NS GX GS V hV).
Local Notation dv V hV := (@distribution_value R X R^o NX NS GX GS V hV).
Local Notation DP V hV v := (@distribution_test_directional_derivative R X R^o NX NS GX GS
  V hV (E V hV) (ev V hV) (hE V hV) (D V hV) (hD V hV) v).
Local Notation deriv V hV v := (@distribution_directional_derivative R X R^o NX NS GX GS
  V hV (E V hV) (ev V hV) (hE V hV) (D V hV) (hD V hV) v).
Local Notation psi := (@SmoothingDilation.value R m (@SmoothingKernel.value R m)).
Local Notation J W hW := (@TestZeroExtension.operator R X R^o NX NS GX GS W%classic setT hFull
  (fun _ _ => Logic.I) (E W hW) (E setT hFull) (ev W hW) (ev setT hFull)
  (hE W hW) (hE setT hFull)).
Local Notation hJ W hW := (@TestZeroExtension.laws R X R^o NX NS GX GS W%classic setT hFull
  (fun _ _ => Logic.I) (E W hW) (E setT hFull) (ev W hW) (ev setT hFull)
  (hE W hW) (hE setT hFull)).

Variables U V : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hV : forall x, V x -> norm_domain_interior NX V x).
Variable K : set X.
Hypotheses (hK : @compact XT K) (hKU : K `<=` U).
Variable e : R.
Hypotheses (he : 0 < e) (hThick : forall x y, V y -> NX (x-y) <= e -> K x).

(** Source for [elliptic_local_smoothing_actions]: the local
    regularizations and their two action formulas in
    Federer 5.2.6, pp. 540–541. The tube assumption is the
    support condition saying that the convolution of a
    test on V lies in the interior of the original U. *)
Theorem elliptic_local_smoothing_actions (T : DD U hU) (A : DD setT hFull)
    (g : X -> R^o) (G : X -> Hom X R^o) :
  (forall (q : DT setT hFull) (p : DT U hU),
    (forall x, ~ K x -> tv setT hFull q x = 0) ->
    (forall x, U x -> tv U hU p x = tv setT hFull q x) ->
    dv setT hFull A q = dv U hU T p) ->
  (forall p : DT setT hFull,
    is_measure_integral mu (real_total_integrand (fun x => g x * tv setT hFull p x))
      (dv setT hFull A (@elliptic_scalar_test_smoothing R m e p))%:E) ->
  (forall v (p : DT setT hFull),
    is_measure_integral mu (real_total_integrand (fun x => G x v * tv setT hFull p x))
      (dv setT hFull (deriv setT hFull v A) (@elliptic_scalar_test_smoothing R m e p))%:E) ->
  forall p : DT V hV, exists q : DT U hU,
      J U hU q = @elliptic_scalar_test_smoothing R m e (J V hV p) /\
      (forall x, ~ K x -> tv U hU q x = 0) /\
      (forall x, is_measure_integral mu
        (real_total_integrand (fun y => psi e (x-y) * tv V hV p y)) (tv U hU q x)%:E) /\
      is_measure_subset_integral mu V (real_total_integrand (fun x => g x * tv V hV p x))
        (dv U hU T q)%:E /\
      forall v, is_measure_subset_integral mu V
        (real_total_integrand (fun x => G x v * tv V hV p x)) (dv U hU (deriv U hU v T) q)%:E.
Proof.
move=> hA hInt hDir p.
have hValues W hW w x : tv setT hFull (J W hW w) x = tv W hW w x.
  exact: (@test_zero_extension_value R X R^o NX NS GX GS W setT
    (E W hW) (E setT hFull) (ev W hW) (ev setT hFull) (hE W hW) (hE setT hFull)
    (J W hW) (hJ W hW) w x).
pose q0 := @elliptic_scalar_test_smoothing R m e (J V hV p).
have hPoff x : ~ V x -> tv V hV p x = 0.
  exact: (@smooth_test_value_outside R X R^o NX NS GX GS V (E V hV) (ev V hV) (hE V hV) p x).
have hQoff x : ~ K x -> tv setT hFull q0 x = 0.
  apply: (@elliptic_scalar_test_smoothing_support R m e (J V hV p) V K he hThick).
  by move=> y hy; rewrite hValues hPoff.
pose KU := @Build_smooth_compact_set R X NX GX U K hKU hK.
have hQregular : norm_class_all_orders GX GS U (tv setT hFull q0).
  move=> j; exact: (@norm_class_open_restriction R X R^o NX NS GX GS setT U _ j
    (fun _ _ => Logic.I) hU (smooth_test_value_smooth (hE setT hFull) q0 j)).
have [q hq] := @smooth_test_represents_compact_function R X R^o NX NS GX GS U
  (E U hU) (ev U hU) (hE U hU) KU (tv setT hFull q0) hQregular hQoff.
have hEqual x : tv U hU q x = tv setT hFull q0 x.
  case: (pselect (U x))=> hx; first exact: hq.
  have hOut : ~ K x by move=> hk; exact: (hx (@hKU x hk)).
  have hq0 := @smooth_test_value_outside R X R^o NX NS GX GS U (E U hU) (ev U hU) (hE U hU) q x hx.
  change (tv U hU q x = 0) in hq0.
  by rewrite hq0 hQoff.
have hJq : J U hU q = q0.
  apply: (smooth_test_values_extensional (hE setT hFull))=> x _.
  change (tv setT hFull (J U hU q) x = tv setT hFull q0 x).
  by rewrite hValues hEqual.
have hAq := hA q0 q hQoff hq.
exists q; split; first exact: hJq.
split; first by move=> x hx; rewrite hEqual hQoff.
split.
- move=> x.
  have hKernel := @elliptic_scalar_test_smoothing_integral R m e (J V hV p) x he.
  have hF : (fun y => psi e (x-y) * tv setT hFull (J V hV p) y) =
      (fun y => psi e (x-y) * tv V hV p y).
    by apply: funext=> y; rewrite hValues.
  by rewrite hF -hEqual in hKernel.
- have hProduct (u : X -> R^o) :
      (fun x => u x * tv setT hFull (J V hV p) x) = (fun x => u x * tv V hV p x).
    by apply: funext=> x; rewrite hValues.
  have hZero (u : X -> R^o) x : ~ V x -> u x * tv V hV p x = 0.
    by move=> hx; rewrite hPoff // mulr0.
  have hTransfer (u : X -> R^o) (a : \bar R) :=
    (@real_subset_integral_total R XT mu V (fun x => u x * tv V hV p x)
      (fun x => u x * tv V hV p x) a (fun _ _ => erefl _) (hZero u)).2.
  split.
  + have h := hInt (J V hV p).
    change (is_measure_integral mu
      (real_total_integrand (fun x => g x * tv setT hFull (J V hV p) x))
      (dv setT hFull A q0)%:E) in h.
    rewrite hProduct hAq in h.
    exact: (hTransfer g _ h).
  + move=> v.
    have h := hDir v (J V hV p).
    change (is_measure_integral mu
      (real_total_integrand (fun x => G x v * tv setT hFull (J V hV p) x))
      (dv setT hFull (deriv setT hFull v A) q0)%:E) in h.
    have hFullDerivative := @distribution_directional_derivative_evaluation R X R^o NX NS GX GS
      setT hFull (E setT hFull) (ev setT hFull) (hE setT hFull) (D setT hFull) (hD setT hFull) v A q0.
    have hUDerivative := @distribution_directional_derivative_evaluation R X R^o NX NS GX GS
      U hU (E U hU) (ev U hU) (hE U hU) (D U hU) (hD U hU) v T q.
    pose Cf := @Build_smooth_compact_set R X NX GX setT K (fun _ _ => Logic.I) hK.
    have hQsupport := (@smooth_function_compact_support_iff R X R^o NX NS GX GS setT
      (E setT hFull) (ev setT hFull) (hE setT hFull) Cf
      (smooth_test_inclusion (hE setT hFull) q0)).2 hQoff.
    have hDs := @distribution_test_directional_derivative_compact_support R X R^o NX NS GX GS
      setT hFull (E setT hFull) (ev setT hFull) (hE setT hFull) (D setT hFull) (hD setT hFull)
      v Cf q0 hQsupport.
    have hDoff := (@smooth_function_compact_support_iff R X R^o NX NS GX GS setT
      (E setT hFull) (ev setT hFull) (hE setT hFull) Cf
      (smooth_test_inclusion (hE setT hFull) (DP setT hFull v q0))).1 hDs.
    have hComm := @test_zero_extension_directional_commutes R X R^o NX NS GX GS U setT hU
      (fun _ _ => Logic.I) (E U hU) (E setT hFull) (ev U hU) (ev setT hFull)
      (hE U hU) (hE setT hFull) (D U hU) (D setT hFull) (hD U hU) (hD setT hFull)
      (J U hU) (hJ U hU) hFull v q.
    rewrite hJq in hComm.
    have hDValues x : U x -> tv U hU (DP U hU v q) x = tv setT hFull (DP setT hFull v q0) x.
      by move=> _; rewrite -hComm hValues.
    have hDA := hA (DP setT hFull v q0) (DP U hU v q) hDoff hDValues.
    change (dv setT hFull (deriv setT hFull v A) q0 = -dv setT hFull A (DP setT hFull v q0)) in hFullDerivative.
    change (dv U hU (deriv U hU v T) q = -dv U hU T (DP U hU v q)) in hUDerivative.
    rewrite hProduct hFullDerivative hDA -hUDerivative in h.
    exact: (hTransfer (fun x => G x v) _ h).
Qed.
End EllipticLocalSmoothing.
