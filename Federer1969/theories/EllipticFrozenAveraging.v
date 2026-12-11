(** Federer (1969), 5.2.3, p. 535: averaging the frozen
    coefficient integrals and comparing them with the original
    energy by means of a mass-one kernel. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology ring.
From Federer Require Import ExtendedRealOrderTopology RealNormUP Bilinear InnerProductUP SymmetricForms SymmetricOperatorNorm EllipticSystemForms
  EllipticEnergyComparison MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasureIntegralUP MeasureNonnegativeIntegral MeasureAbsoluteSummability
  MeasureIntegralComparison MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  ProductFunctionFubini PartialProductSections CountablyMeasurableUP CountablyMeasurableFunctions
  ProductMeasure ParameterizedIntegral ParameterizedIntegralLaws PartialFunctionUP PartialFunctionBasic
  PartialAbsolutePartsGraph PartialExtendedOrderLoci RealTotalCharacteristicBounds SummableRealFunctionUP SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FrozenAveraging.
Variable R : realType.
Variable X : choiceType.
Variable V : lmodType R.
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable A : X -> S_m V R^o 2.
Variable eta : X -> V.
Variable phi : X -> X -> R.
Local Notation int := (fun (f : X -> R) (r : R) =>
  is_measure_integral mu (real_total_integrand f) r%:E).
Local Notation f := (fun (b x : X) => phi b x ^+ 2 * elliptic_form_value (A b) (eta x) (eta x)).
Local Notation g := (fun (b x : X) => phi b x ^+ 2 * (N (eta x)) ^+ 2).
Local Notation F := (real_total_integrand (fun p : X * X => f p.1 p.2)).
Local Notation G := (real_total_integrand (fun p : X * X => g p.1 p.2)).
Local Notation nu := (product_measure hm hm).
Local Notation hnu := (product_measure_is_measure hm hm).
Local Notation S := (fun x : X => (N (eta x)) ^+ 2).
Local Notation B := (fun x : X => elliptic_form_value (A x) (eta x) (eta x)).

(** Source for [elliptic_frozen_average_upper_bound]: the
    final upper bound on the averaged frozen energies in Federer
    5.2.3, p. 535. The trace of the compact mass-one kernel in
    the centre variable retains its exact integral. *)
Theorem elliptic_frozen_average_upper_bound (M d b s : R) :
  (forall x, int (fun y => phi y x ^+ 2) 1) ->
  (forall x, (symmetric_operator_norm hN.1 (fun z : R^o => (`|z|)%R)
    (A x) <= M%:E)%E) ->
  (forall y x, phi y x != 0 -> eta x != 0 ->
    (symmetric_operator_norm hN.1 (fun z : R^o => (`|z|)%R)
      ((A y - A x)%R) <= d%:E)%E) ->
  int S s -> int B b ->
  is_countably_measure_measurable_function nu (0 : extended_real_line R) G ->
  is_countably_measure_measurable_function nu (0 : extended_real_line R) F ->
  exists w : R,
    is_measure_integral mu (parameterized_integral mu
      (fun y => real_total_integrand (f y))) w%:E /\
    is_measure_integral mu (parameterized_integral mu
      (fun y => real_total_integrand (g y))) s%:E /\
    w <= b + d * s.
Proof.
move=> hMass hM hOsc hS hB hMeasG hMeasF.
have hGp (p : X * X) : 0 <= g p.1 p.2 := mulr_ge0 (sqr_ge0 _) (sqr_ge0 _).
have [j hJ] := nonnegative_measurable_function_integrable hnu
  (countably_measurable_function_measurable hMeasG)
  (@real_total_nonnegative_almost R [the choiceType of (X * X)%type] _ hnu _ hGp).
have [hVert hHoriz] := @product_function_fubini R X X mu mu hm hm G j hJ hMeasG.
have hKnown : is_measure_integral mu
    (parameterized_integral mu (partial_product_horizontal_section G)) s%:E.
  have hKnownX : is_measure_integral mu (partial_function_total (fun x => (S x)%:E)) s%:E.
    apply: (measure_integral_graph_equivalent _ hS)=> x z.
    exact: real_total_integrand_graph.
  apply: (@parameterized_integral_total_outer_transfer R X X mu mu hm _
    (fun x => (S x)%:E) _ _ hKnownX).
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> x _.
  have hI := real_total_integral_scale hm (S x) (hMass x).
  rewrite mulr1 in hI.
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hI)=> y z.
  change (partial_function_graph (real_total_integrand (fun b => S x * phi b x ^+ 2)) y z <->
    partial_function_graph G (y,x) z).
  by rewrite !real_total_integrand_graph (mulrC (S x) (phi y x ^+ 2)).
have hJvalue := measure_integral_unique hHoriz hKnown.
rewrite hJvalue in hJ hVert.
have hUpper := real_total_integral_scale hnu M hJ.
have hDom : measure_almost_everywhere nu
    (partial_extended_le_locus (partial_extended_function_absolute_value F)
      (real_total_integrand (fun p : X * X => M * g p.1 p.2))).
  apply: (measure_almost_everywhere_mono hnu _ (measure_almost_everywhere_true hnu)).
  move=> [y x] _.
  exists (`|f y x|)%:E, (M * g y x)%R%:E; split.
  - exists (f y x)%:E; split; first by apply/real_total_integrand_graph.
    by rewrite abse_EFin.
  - split; first by apply/real_total_integrand_graph.
    have hPoint := @elliptic_form_value_bound R V N hN (A y) M (hM y) (eta x) (eta x).
    rewrite -mulrA -expr2 in hPoint.
    have hRhs : M * g y x = phi y x ^+ 2 * (M * N (eta x) ^+ 2) by ring.
    rewrite lee_fin normrM (ger0_norm (sqr_ge0 (phi y x))) hRhs.
    exact: (ler_wpM2l (sqr_ge0 (phi y x)) hPoint).
have hSummable : is_measure_summable nu (real_total_integrand (fun p : X * X => M * g p.1 p.2))
  by exists (M*s).
have [[w hW] _] := @measure_dominated_summable R [the choiceType of (X * X)%type]
  _ hnu _ _ (countably_measurable_function_measurable hMeasF) hSummable hDom.
have [hV hH] := @product_function_fubini R X X mu mu hm hm F w%:E hW hMeasF.
exists w; split.
- apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hV).
  by apply: parameterized_integral_graph_equivalent=> y x z.
split.
- apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hVert).
  by apply: parameterized_integral_graph_equivalent=> y x z.
have hBS := real_total_integral_add hm hB (real_total_integral_scale hm d hS).
have hAEdomain := measurable_function_domain hH.1.
have hComp := @measure_integral_monotone R X mu hm _ _ _ _ hH hBS.
have hOrder : measure_almost_everywhere mu (partial_extended_le_locus
    (parameterized_integral mu (partial_product_horizontal_section F))
    (real_total_integrand (fun x => B x + d * S x))).
  apply: (measure_almost_everywhere_mono hm _ hAEdomain)=> x [q hq].
  exists q, (B x + d * S x)%R%:E; split=> //.
  split; first by apply/real_total_integrand_graph.
  have hI := (parameterized_integral_specification mu (partial_product_horizontal_section F) x q).1 hq.
  have hFixed : is_measure_integral mu (real_total_integrand (fun y => f y x)) q.
    apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hI)=> y z.
    by [].
  have hMassx := real_total_integral_scale hm (B x + d * S x) (hMass x).
  rewrite mulr1 in hMassx.
  apply: (@measure_integral_monotone R X mu hm _ _ _ _ hFixed hMassx).
  apply: (@real_total_pointwise_order_almost R X mu hm _ _)=> y.
  case: (eqVneq (phi y x) 0)=> hPhi.
  - by rewrite hPhi expr0n ?mulr0 ?mul0r.
  - case: (eqVneq (eta x) 0)=> hEta.
    + rewrite hEta (real_seminorm_zero hN.1) expr0n // mulr0 addr0.
      rewrite !(bil0l (elliptic_form_symmetric_bilinear _).1) !mulr0 !mul0r.
      exact: lexx.
    have hO := @elliptic_form_value_bound R V N hN (A y - A x) d
      (hOsc y x hPhi hEta) (eta x) (eta x).
    rewrite elliptic_form_value_sub -mulrA -expr2 in hO.
    have hBound := le_trans (ler_norm _) hO.
    have hDiag : elliptic_form_value (A y) (eta x) (eta x) <= B x + d * S x.
      by rewrite addrC -lerBlDr.
    change (is_true (phi y x ^+ 2 * elliptic_form_value (A y) (eta x) (eta x)
      <= (B x+d*S x)*phi y x ^+ 2)).
    rewrite (mulrC (B x+d*S x) (phi y x ^+ 2)).
    exact: (ler_wpM2l (sqr_ge0 (phi y x)) hDiag).
by move: (hComp hOrder); rewrite lee_fin.
Qed.
End FrozenAveraging.
