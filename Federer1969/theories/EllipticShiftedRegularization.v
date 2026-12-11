(** Federer (1969), 5.2.3, p. 536: shifted coercivity
    extends from smooth compact tests to class-one compact
    tests by the same regularization as the weak identity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext InnerNorm InnerMetric
  InnerProductUP HilbertFormCompactness NormMetric NormClassOneUP NormRegularity NormCompactFunctionBound
  CurrentMapDifferential SmoothCompactSet TopologicalBorel SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureBasic MeasureRestriction MeasureSubsetIntegral RestrictedIntegralIdentity
  PartialFunctionBasic SummableRealFunctionUP ExtendedPositivePower RealPowerNaturalHausdorff
  EllipticL2 EllipticL2SquaredIntegral EllipticPairingGraphs EllipticSystemForms
  EllipticWeakSystems EllipticClassOneWeakSystems EllipticClassOneTestApproximation
  EllipticClassOneTestSupport EllipticTestGradient EllipticCoefficientContinuity
  EllipticCompactCoefficientEnergy EllipticCompactTestNorm EllipticEnergySeqLimit
  EllipticSquareIntegralsLimit EllipticWeakTestLimits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ShiftedRegularization.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation TY := (inner_metric_space hY).
Local Notation TH := (inner_metric_space hH).
Local Notation J := (@euclidean_inner_product R k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NR := (fun z : R^o => (`|z|)%R).
Variable U : set X.
Local Notation S := [set x : T | U x].
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation nu := (measure_restrict mu S).
Local Notation D := (@current_map_differential R m k U).
Variable A : X -> S_m H R^o 2.
Variables lambda c M : R.
Local Notation tY := (fun g : X -> Y => partial_function_total (fun x : T => (g x : TY))).
Local Notation tends := (fun (a : nat -> R) (b : R) =>
  forall e : R, 0<e -> exists N : nat, forall i, (N<=i)%N -> `|a i-b|<e).

(** Source for [elliptic_shifted_coercivity_class_one_regularization]:
    the second assertion of regularization on p. 536 of
    Federer 5.2.3. It preserves the coercivity constant c. *)
Theorem elliptic_shifted_coercivity_class_one_regularization :
  @open NT U -> 0<=M ->
  (forall x, U x -> (symmetric_operator_norm GH.1 NR (A x) <= M%:E)%E) ->
  is_elliptic_coefficient_continuous NX GH U A ->
  is_elliptic_shifted_coercivity U A lambda c ->
  is_elliptic_class_one_shifted_coercivity U A lambda c.
Proof.
move=> hU hM hBound hA hShift theta K ht hOff.
pose hm := euclidean_lebesgue_is_measure R m.
pose hn := measure_restrict_is_measure hm S.
have hSMeas := @euclidean_distribution_measure_open R m U hU.
have [C [g [hKC [hTests [hGOff hNear]]]]] := @elliptic_class_one_test_approximation R m k U theta K ht hOff.
pose L := smooth_compact_carrier C.
have hLU : L `<=` U := fun x => smooth_compact_in_domain C x.
have hLClosed := compact_closed (@metric_hausdorff R NT) (smooth_compact_is_compact C).
have hLMeas := @euclidean_distribution_measure_borel R m L (closed_borel_set hLClosed).
have hLFinite := @euclidean_distribution_measure_compact_finite R m L (smooth_compact_is_compact C).
have hL0 := measure_nonnegative hm L.
have hLNum : mu L \is a fin_num by rewrite (ge0_fin_numE hL0).
pose mass := fine (mu L).
have hMass : mu L = mass%:E := esym (fineK hLNum).
have hTOff x : ~L x -> theta x=0.
  by move=> hx; exact (@hOff x (fun h=>hx (@hKC x h))).
have hTDOff x (hx : U x) (hKx : ~L x) : D theta x=0 :=
  @elliptic_class_one_test_gradient_zero R m k U C theta ht hTOff x hx hKx.
have hGDOff i x (hx : U x) (hKx : ~L x) : D (g i) x=0 :=
  @elliptic_class_one_test_gradient_zero R m k U C (g i) ((hTests i).1 1%N) (hGOff i) x hx hKx.
have hT0 := norm_class_continuous ht.
have hDT0 := elliptic_gradient_hilbert_continuous ht.
have [b0 hb0] := @elliptic_compact_coefficient_energy_exists R m k U C A (D theta) (D theta)
  M hM hBound hA hDT0 hDT0 hTDOff.
have [hTM [a0 [ha0 [ha00 _]]]] := @elliptic_compact_test_l2_finite R m Y J hY U C theta hT0
  (fun x _=>hTOff x).
have [hDTM [s0 [hs0 [hs00 _]]]] := @elliptic_compact_test_l2_finite R m H Q hH U C (D theta)
  hDT0 hTDOff.
have hTInt := elliptic_total_l2_squared_integral hn hTM.
rewrite ha0 /extended_positive_power (real_power_natural_exponent 2%N ha00) in hTInt.
have hSInt := elliptic_total_l2_squared_integral hn hDTM.
rewrite hs0 /extended_positive_power (real_power_natural_exponent 2%N hs00) in hSInt.
have hTSub := (@restricted_integral_zero_extension_iff R T mu hm S _ _ hSMeas).1 hTInt.
have hSSub := (@restricted_integral_zero_extension_iff R T mu hm S _ _ hSMeas).1 hSInt.
have hDiag (F : X -> Y) (a : R) :
    elliptic_l2_pairing nu J (tY F) (tY F) a%:E <->
    is_measure_subset_integral mu S (real_total_integrand (fun x : T=>NY (F x)^+2)) a%:E.
  have h := @elliptic_total_pairing_integral_iff R T Y J nu F F a%:E.
  have hEq : (fun x : T=>J (F x) (F x)) = (fun x : T=>NY (F x)^+2).
    by apply: funext=> x; rewrite inner_norm_sqr.
  rewrite hEq in h.
  exact: iff_trans h (@restricted_integral_zero_extension_iff R T mu hm S _ _ hSMeas).
have hValues i : exists v : (R * R) * R,
    is_elliptic_energy U A (D (g i)) (D (g i)) v.1.1 /\
    is_measure_subset_integral mu S (real_total_integrand (fun x : T=>NY (g i x)^+2)) v.1.2%:E /\
    is_elliptic_gradient_square U (D (g i)) v.2 /\ c * v.2<=v.1.1+lambda * v.1.2.
  have [b [a [s [hb [ha [hs he]]]]]] := hShift (g i) (hTests i).
  exists ((b,a),s); split=> //; split=> //.
  exact: (hDiag (g i) a).1 ha.
have [vals hVals] := choice hValues.
pose bv i := (vals i).1.1.
pose av i := (vals i).1.2.
pose sv i := (vals i).2.
have [DMax [hDMax hDLe]] := @norm_class_zero_compact_bounded R X H NX NH GX GH U L (D theta)
  (smooth_compact_is_compact C) hLU hDT0.
have [FMax [hFMax hFLe]] := @norm_class_zero_compact_bounded R X Y NX NY GX GY U L theta
  (smooth_compact_is_compact C) hLU hT0.
have hOffY i x : U x -> ~L x -> g i x=0 /\ theta x=0.
  by move=> _ hx; split; [exact: hGOff i x hx|exact: hTOff x hx].
have hOffH i x : U x -> ~L x -> D (g i) x=0 /\ D theta x=0.
  by move=> hx hKx; split; [exact: hGDOff i x hx hKx|exact: hTDOff x hx hKx].
have hNearY e (he : 0<e) : exists n, forall i, (n<=i)%N -> forall x, L x -> NY (g i x-theta x)<e.
  have [n hn0] := hNear e he; by exists n=> i hi x hx; exact: (hn0 i hi x hx).1.
have hNearH e (he : 0<e) : exists n, forall i, (n<=i)%N -> forall x, L x -> NH (D (g i) x-D theta x)<e.
  have [n hn0] := hNear e he; by exists n=> i hi x hx; exact: (hn0 i hi x hx).2.
have hBLim : tends bv b0.
  apply: (@elliptic_energy_compact_uniform_limit R T H NH GH S L mu hm hLMeas mass hMass
    A M hM hBound (fun i=>D (g i)) (fun i=>D (g i)) (D theta) (D theta) DMax DMax b0 bv
    (ltW hDMax) (ltW hDMax) _ hOffH hb0 (fun i=>(hVals i).1)).
  - by move=> x hx; split; exact: hDLe x hx.
  move=> e he; have [N hN] := hNearH e he.
  by exists N=> i hi x hx; split; exact: hN i hi x hx.
have hALim := @elliptic_squared_integrals_compact_uniform_limit R T Y J hY S L mu hm mass
  g theta av (a0^+2) FMax hLMeas hMass (ltW hFMax) hFLe hOffY hTSub
  (fun i=>(hVals i).2.1) hNearY.
have hSLim := @elliptic_squared_integrals_compact_uniform_limit R T H Q hH S L mu hm mass
  (fun i=>D (g i)) (D theta) sv (s0^+2) DMax hLMeas hMass (ltW hDMax) hDLe hOffH hSSub
  (fun i=>(hVals i).2.2.1) hNearH.
have hIneq := @elliptic_regularized_shifted_coercivity R bv av sv b0 (a0^+2) (s0^+2)
  lambda c hBLim hALim hSLim (fun i=>(hVals i).2.2.2).
exists b0,(a0^+2),(s0^+2); split; first exact: hb0.
split; first exact: (hDiag theta (a0^+2)).2 hTSub.
split; [exact: hSSub|exact: hIneq].
Qed.
End ShiftedRegularization.
