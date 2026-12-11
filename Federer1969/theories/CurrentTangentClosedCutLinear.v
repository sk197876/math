(** Federer (1969), 4.3.17(1), p. 458. The original signed
    ball numerators are additive. The compact scalar plateaux
    of 4.1.28 approximate all the current restrictions at once. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra functions.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  Hom ExteriorGrading AlternatingPairing AlternatingZero AlternatingProduct
  ScalarCoefficients CurrentSpaces
  CurrentDomain CurrentTestFormProduct PairingLinear
  CurrentEvaluation CurrentIntegrationCriterion CurrentRepresentableLinear
  NormalisedCurrentSealed CurrentMeasurableRestriction CurrentScalarFormProduct
  CurrentCompactShrinkingScalarTests ZeroFormScalarProduct
  SmoothCompactSet SmoothCompactCutoffUP SmoothTestSpaces NormalTopCoefficient
  NuRepresentativePlaneRestriction MultivectorDualSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  RealSubsetCharacteristicIntegral SummableRealFunctionUP
  SummableRealArithmetic
  CharacteristicFunctionUP CharacteristicFunctionSealed
  RealEventuallyDominatedIntegralLimit ExtendedRealOrderLimit
  RealFiniteOrderLimitSum
  CurrentPointEvaluation ExtendedIncreasingLimitSupremum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentClosedCutLinear.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation D k := (@current_test_space R h2 n Full hFull k).
Local Notation action := (@current_value R h2 n Full hFull m).
Local Notation ev := (@current_test_value R h2 n Full hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n m
  Full hFull).
Variable K : smooth_compact_set hNX Full.
Local Notation A := (smooth_compact_carrier K).
Local Notation AU := (@set_val XT Full @^-1` A : set UT).
Local Notation hC := (compact_closed (@metric_hausdorff R XT)
  (smooth_compact_is_compact K)).
Local Notation Cut T hT := (@nu_closed_restriction R h2 n m T hT A hC).
Local Notation inc := (smooth_test_inclusion
  (@current_smooth_space_laws R h2 n Full hFull 0%N)).
Local Notation F gamma phi := (@current_test_form_product R h2 n 0%N
  m Full hFull (inc gamma) phi).

(** Source for [current_tangent_compact_cut_test_limit]: the
    compact restriction in Federer 4.1.7, p. 356, is the limit
    on the actual closed-side smooth plateaux for the comparison
    of ball integrals in 4.3.17(1), p. 458. *)
Lemma current_tangent_compact_cut_test_limit (T : C) (hT : Rep T)
    (phi : D m) (chi : nat -> X -> R) (gamma : nat -> D 0%N) :
  (forall i x, 0 <= chi i x <= 1) ->
  (forall i x, A x -> chi i x = 1) ->
  (forall x, ~ A x -> exists N, forall i, (N <= i)%N -> chi i x = 0) ->
  (forall i x, @current_test_value R h2 n Full hFull 0%N (gamma i) x =
    @zero_form R X R^o (chi i x)) ->
  extended_order_limit (fun i => (action T (F (gamma i) phi))%:E)
    (action (Cut T hT) phi)%:E.
Proof.
move=> hBounds hOn hOff hVal.
pose mu := @NormalisedCurrent.measure R h2 n m Full hFull T hT.
pose xi := @NormalisedCurrent.auxiliary_density R h2 n m Full hFull T hT.
pose base := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m Full hFull T hT).
have hm := distribution_representation_measure base.
pose w (x : UT) := pairing (xi x) (ev phi (set_val x)).
pose a := @CharacteristicFunction.value R UT AU.
have hA := @CharacteristicFunction.laws R UT AU.
pose w_i i (x : UT) := chi i (set_val x) * w x.
pose w0 x := a x * w x.
have hAbs : is_measure_summable mu (real_total_integrand (fun x => `|w x|)).
  apply: (@summable_real_absolute R UT mu hm w).
  exists (action T phi).
  have h := distribution_representation_action base phi.
  have e : (fun x : UT => @MultivectorDual.evaluation R X m (xi x)
      (ev phi (set_val x))) = w.
    apply: funext=> x; exact: MultivectorDual.laws.
  by rewrite e in h.
have hIntegral i : is_measure_integral mu (real_total_integrand (w_i i))
    (action T (F (gamma i) phi))%:E.
  have h := distribution_representation_action base (F (gamma i) phi).
  have e : (fun x : UT => @MultivectorDual.evaluation R X m (xi x)
      (ev (F (gamma i) phi) (set_val x))) = w_i i.
    apply: funext=> x.
    have hF := @current_test_form_product_values R h2 n 0%N m Full hFull
      (inc (gamma i)) phi (set_val x) Logic.I.
    change (ev (F (gamma i) phi) (set_val x) =
      form_wedge h2 (@scalar_bilinear R)
        (@current_test_value R h2 n Full hFull 0%N (gamma i) (set_val x))
        (ev phi (set_val x))) in hF.
    rewrite MultivectorDual.laws /w_i /w hF hVal
    original_zero_form_wedge_scalar.
    by rewrite -pairing_rightE linearZ.
  by rewrite e in h.
have h0 : is_measure_integral mu (real_total_integrand w0)
    (action (Cut T hT) phi)%:E.
  apply: (@real_subset_characteristic_integral R UT mu AU a w
    (action (Cut T hT) phi)%:E hA).1.
  exact: current_measurable_restriction_action.
apply: (@real_eventually_dominated_known_integral_limit R UT mu hm w_i w0
  (fun x => `|w x|) _ _ hAbs hIntegral h0).
- move=> i x.
  have /andP [h0r h1r] := hBounds i (set_val x).
  rewrite /w_i normrM (ger0_norm h0r).
  by have h := ler_wpM2r (normr_ge0 (w x)) h1r; rewrite mul1r in h.
move=> x; have [hx|hx] := pselect (AU x).
- by exists 0%N=> i _; rewrite /w_i /w0 /a (hOn i _ hx)
    (characteristic_on_set hA hx).
have [N hN] := hOff (set_val x) hx.
by exists N=> i hi; rewrite /w_i /w0 /a (hN i hi)
  (characteristic_off_set hA hx).
Qed.

(** Source for [current_tangent_compact_cut_linear]: restricting
    the 4.3.17(1), p. 458, current difference to a compact ball
    commutes with the original signed difference. *)
Theorem current_tangent_compact_cut_linear c (T S : C)
    (hT : Rep T) (hS : Rep S) (hQ : Rep (c *: T + S)) :
  Cut (c *: T + S) hQ = c *: Cut T hT + Cut S hS.
Proof.
apply: (@current_values_extensional R h2 n m Full hFull)=> phi.
have [chi [gamma [hChi [hBounds [hOff hVal]]]]] :=
  @current_compact_shrinking_scalar_tests_exists R h2 n Full hFull K.
have hOn i x : A x -> chi i x = 1.
  move=> hx.
  have [W [_ [hKW hOne]]] := smooth_cutoff_neighbourhood_plateau (hChi i).
  exact: hOne x (hKW x hx).
have hV i x := hVal i x Logic.I.
have hTL := @current_tangent_compact_cut_test_limit T hT phi
  chi gamma hBounds hOn hOff hV.
have hSL := @current_tangent_compact_cut_test_limit S hS phi
  chi gamma hBounds hOn hOff hV.
have hQL := @current_tangent_compact_cut_test_limit (c *: T + S) hQ phi
  chi gamma hBounds hOn hOff hV.
have hL := @real_finite_order_limit_linear R
  (fun i => action T (F (gamma i) phi)) (fun i => action S (F (gamma i) phi))
  (action (Cut T hT) phi) (action (Cut S hS) phi) c hTL hSL.
have e : (fun i => (action (c *: T + S) (F (gamma i) phi))%:E) =
    (fun i => (c * action T (F (gamma i) phi) +
      action S (F (gamma i) phi))%:E).
  apply: funext => i.
  have ei := linearP (@current_point_evaluation R h2 n m Full hFull
    (F (gamma i) phi)) c T S.
  exact: (congr1 (fun t : R => t%:E) ei).
rewrite e in hQL.
rewrite (EFin_inj (extended_order_limit_unique hQL hL)).
exact: esym (linearP (@current_point_evaluation R h2 n m Full hFull phi)
  c (Cut T hT) (Cut S hS)).
Qed.
End CurrentTangentClosedCutLinear.
