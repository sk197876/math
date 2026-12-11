(** Federer (1969), 4.1.28, p. 385:
    identify support trimming through the first action
    formula of 4.1.25, p. 383, and bounded
    convergence 2.4.9, p. 85. The original partial
    differential domain is preserved at every stage.
    The scalar cutoffs are actual smooth target forms;
    no nonsmooth pullback operator is introduced. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import NormOpenDomainLaws
  Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorMaps AlternatingForms AlternatingPairing AlternatingZero
  AlternatingProduct ScalarCoefficients ZeroFormScalarProduct CurrentSpaces
  SmoothFunctionSpaceUP SmoothTestSpaces SmoothTestEvaluation CurrentTestFormProduct
  LipschitzUP LipschitzBasic FlatCurrentsUP
  CurrentFlatLipschitzPushforwardSealed CompactSummableMultivectors
  CompactSummableMultivectorAmbient CompactSummableMultivectorDensity
  CurrentLipschitzLebesgueActionDensity CurrentLipschitzLebesgueActionIntegrand
  CurrentLipschitzLebesgueAction EuclideanLebesgueDimensions
  CharacteristicFunctionUP CharacteristicFunctionSealed PartialFunctionUP MeasurableFunctionUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralAbsolute
  PartialAbsolutePartsGraph PartialExtendedOrderLoci PartialDominatedConvergence
  ExtendedRealOrderTopology ExtendedRealOrderLimit RealErrorOrderLimit
  MeasureBoundedActionLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CharacteristicCutoffLimit.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables m n : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hX := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hY := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation Omega := (@compact_summable_multivector_space R h2 m m FullX hX).
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 m m FullX hX).
Local Notation density := (@compact_summable_multivector_current R h2 m m FullX hX).
Local Notation flat := (@current_lipschitz_lebesgue_action_density_flat R h2 m m FullX hX).
Local Notation DT := (@current_test_space R h2 n FullY hY m).
Local Notation E0 := (@current_smooth_space R h2 n FullY hY 0%N).
Local Notation value := (@current_test_value R h2 n FullY hY m).
Local Notation action := (@current_value R h2 n FullY hY m).
Variable f : X -> Y.
Hypothesis hLip : @is_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) FullX f.
Local Notation hLocal := (@metric_lipschitz_is_local R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) FullX f hLip).
Local Notation image := (fun _ : X => fun _ : True => Logic.I).
Local Notation Q xi := (@CurrentFlatLipschitzPushforward.value R h2 m n m
  FullX FullY hX hY f image hLocal (density xi) (flat xi)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).

(** Source for [lipschitz_characteristic_cutoff_action_limit]:
    the exact weak action limit used to trim the
    compact source in 4.1.28, p. 385. Every
    source point in the original differentiability domain
    remains in the integration graph. The characteristic
    factor is constant on each full original fibre. *)
Theorem lipschitz_characteristic_cutoff_action_limit
    (xi zeta : Omega) (B : set Y)
    (hTrim : forall x, raw zeta x=(@CharacteristicFunction.value R Y B (f x))*:raw xi x)
    (chi : nat -> Y -> R) (gamma : nat -> E0)
    (hBounds : forall i y, 0 <= chi i y <= 1)
    (hValues : forall i y, @current_smooth_value R h2 n FullY hY 0%N (gamma i) y=
      @zero_form R Y R^o (chi i y))
    (hEventually : forall y, exists N, forall i, (N <= i)%N ->
      chi i y=@CharacteristicFunction.value R Y B y) :
  forall phi : DT, extended_order_limit
    (fun i => (action (Q xi)
      (@current_test_form_product R h2 n 0%N m FullY hY (gamma i) phi))%:E)
    (action (Q zeta) phi)%:E.
Proof.
move=> phi.
pose P i := @current_test_form_product R h2 n 0%N m FullY hY (gamma i) phi.
pose F i := @current_lipschitz_lebesgue_action_integrand R m n m f (raw xi) (value (P i)).
pose G := @current_lipschitz_lebesgue_action_integrand R m n m f (raw zeta) (value phi).
pose A := @current_lipschitz_lebesgue_action_integrand R m n m f (raw xi) (value phi).
have hA := @current_lipschitz_lebesgue_action R h2 m n m xi f hLip phi.
have hG := @current_lipschitz_lebesgue_action R h2 m n m zeta f hLip phi.
have hF i := @current_lipschitz_lebesgue_action R h2 m n m xi f hLip (P i).
have hSummableA : is_measure_summable mu A.
  exists (action (Q xi) phi); exact: hA.
have hDomSummable := @measure_summable_absolute_value R X mu hm A hSummableA.
have hProduct i y : value (P i) y=chi i y*:value phi y.
  rewrite /P (@current_test_form_product_values R h2 n 0%N m FullY hY (gamma i) phi y Logic.I)
    (@hValues i y) original_zero_form_wedge_scalar.
  by [].
have hFValue i x (D : Hom X Y) :
    pairing (exterior_power_map (hom_as_linear D) m (raw xi x)) (value (P i) (f x))=
    chi i (f x)*pairing (exterior_power_map (hom_as_linear D) m (raw xi x)) (value phi (f x)).
  rewrite hProduct (bilZr (@pairing_bilinear R Y R^o m)); by [].
have hGValue x (D : Hom X Y) :
    pairing (exterior_power_map (hom_as_linear D) m (raw zeta x)) (value phi (f x))=
    @CharacteristicFunction.value R Y B (f x)*
      pairing (exterior_power_map (hom_as_linear D) m (raw xi x)) (value phi (f x)).
  rewrite hTrim linearZ (bilZl (@pairing_bilinear R Y R^o m)); by [].
have hDom i : measure_almost_everywhere mu
    (partial_extended_le_locus (partial_extended_function_absolute_value (F i))
      (partial_extended_function_absolute_value A)).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _
    (measurable_function_domain hA.1))=> x [a ha].
  have [D [hD hValueA]] := (@current_lipschitz_lebesgue_action_integrand_graph
    R m n m f (raw xi) (value phi) x a).1 ha.
  pose v := pairing (exterior_power_map (hom_as_linear D) m (raw xi x)) (value phi (f x)).
  have hValueF : partial_function_graph (F i) x ((chi i (f x)*v)%R)%:E.
    apply: (@current_lipschitz_lebesgue_action_integrand_graph
      R m n m f (raw xi) (value (P i)) x _).2.
    exists D; split; first exact: hD.
    by rewrite hFValue.
  have hValueBase : partial_function_graph A x v%:E.
    apply: (@current_lipschitz_lebesgue_action_integrand_graph
      R m n m f (raw xi) (value phi) x _).2.
    by exists D.
  exists (`|chi i (f x)*v|)%:E,(`|v|)%:E; split.
  - exists ((chi i (f x)*v)%R)%:E; split; first exact: hValueF.
    by rewrite abse_EFin.
  - split; first by exists v%:E; split=> //; rewrite abse_EFin.
    rewrite lee_fin normrM.
    have /andP [hNonnegative hAtMost] := hBounds i (f x).
    rewrite (ger0_norm hNonnegative).
    have h := ler_wpM2r (normr_ge0 v) hAtMost.
    by rewrite mul1r in h.
have hPointwise : measure_almost_everywhere mu (partial_extended_convergence_locus F G).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _
    (measurable_function_domain hA.1))=> x [a ha].
  have [D [hD _]] := (@current_lipschitz_lebesgue_action_integrand_graph
    R m n m f (raw xi) (value phi) x a).1 ha.
  pose v := pairing (exterior_power_map (hom_as_linear D) m (raw xi x)) (value phi (f x)).
  exists (fun i => ((chi i (f x)*v)%R)%:E),((@CharacteristicFunction.value R Y B (f x)*v)%R)%:E.
  split.
  - move=> i; apply: (@current_lipschitz_lebesgue_action_integrand_graph
      R m n m f (raw xi) (value (P i)) x _).2.
    exists D; split; first exact: hD; by rewrite hFValue.
  - split.
    + apply: (@current_lipschitz_lebesgue_action_integrand_graph
        R m n m f (raw zeta) (value phi) x _).2.
      exists D; split; first exact: hD; by rewrite hGValue.
    + apply: real_error_extended_order_limit=> e he.
      have [N hN] := hEventually (f x).
      exists N=> i hi; by rewrite (@hN i hi) subrr normr0.
exact: (@measure_bounded_action_integral_limit R X mu hm F G
  (partial_extended_function_absolute_value A)
  (fun i => action (Q xi) (P i)) (action (Q zeta) phi)
  hDomSummable hF hG hDom hPointwise).
Qed.
End CharacteristicCutoffLimit.
