(** Menne (2012), Lemma 7.8, p. 42.
    The positive unit kernel preserves the integral of a nonnegative
    field length, which gives the L1 bound for smoothing. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormMetricSubtractContinuity
  NormClassOneUP NormClassZeroTopology NormRegularity RealMetricBackground
  EuclideanLebesgueDimensions EuclideanAdditiveGroup EuclideanLebesgueTranslation
  EuclideanNormCountableBase EuclideanDistributionMeasureContext
  ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasurePushforward
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  InjectivePushforwardIntegral SummableRealFunctionUP SummableRealArithmetic
  SummableRealNormed TotalScalarArithmetic MeasurableFunctionUP MeasurableGraphEquivalence
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages MeasurableTotalBasic ScalarNormExtendedEmbedding
  ProductMeasureUP ProductMeasure ProductRectangleMeasurability CountablyMeasurableProduct
  ProductBorelRectangles ProductFunctionMeasurability TotalNonnegativeProductIntegral
  ScalarVectorIntegralIdentification SmoothingConvolutionUP BorelFunctionBasic TopologicalBorel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothingMass.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NX := (inner_norm hX).
Local Notation NR := (fun z : R^o => (`|z|)%R).
Local Notation T := (real_norm_metric_space GX).
Local Notation S := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Local Notation nu := (product_measure hLeb hLeb).
Local Notation hNu := (product_measure_is_measure hLeb hLeb).

Theorem menne_adjoint_scalar_smoothing_mass (w f g : X -> R^o) (b : R) :
  norm_class_zero NX NR setT w ->
  (forall z, 0 <= w z) -> Int w 1 ->
  (forall z, 0 <= f z) -> Int f b ->
  is_smoothing_convolution GS w f g ->
  Int g b.
Proof.
move=> hw hWnon hMass hf hInt hConv.
have hWcont : continuous (w : T -> S).
  move=> x.
  exact: (@norm_class_zero_continuous_at R X R^o NX NR GX GS setT w x hw I).
pose shifted (p : T*T) := (w (p.1-p.2) : S).
have hShiftCont : continuous shifted.
  move=> p.
  exact: (continuous_comp (@real_norm_metric_subtract_continuous R X NX GX p)
    (hWcont (p.1-p.2))).
have [B hB] := @euclidean_norm_countable_open_base R m.
have hop U : open (U : set T) -> measure_measurable Leb U.
  by move=> h; exact: (@euclidean_distribution_measure_borel R m U (open_borel_set h)).
have hShiftMeas : is_measure_measurable_function nu (partial_function_total shifted).
  constructor.
  - rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hNu.
  - move=> U hU; rewrite partial_function_total_preimage.
    have hPre : @open [the topologicalType of (T*T)%type] (shifted @^-1` U).
      exact: ((@continuousP [the topologicalType of (T*T)%type] S shifted).1 hShiftCont U hU).
    exact: (@product_open_sets_measurable R T T Leb Leb hLeb hLeb B B hB hB
      hop hop _ hPre).
have hF := @real_integrand_measurable_scalar_norm R X Leb hLeb f hInt.1.
have hFprod := @product_measurable_second_function R T T S Leb Leb hLeb hLeb f hF.
pose F (p : T*T) := (w (p.1-p.2)*f p.2 : R).
have hFscalar := @measurable_total_scalar_product R [the choiceType of (T*T)%type] nu
  hNu shifted (fun p => f p.2) hShiftMeas hFprod.
have hFmeas : is_measure_measurable_function nu
    (partial_function_total (fun p : T*T => ((F p)%:E : extended_real_line R))).
  have hEmbed := @measurable_scalar_extended_embedding R
    [the choiceType of (T*T)%type] nu hNu _ hFscalar.
  apply: (measurable_function_graph_equivalent _ hEmbed)=> p z.
  change ((exists t : S, (F p : S) = t /\ (t%:E : extended_real_line R) = z)
    <-> ((F p)%:E : extended_real_line R) = z).
  split; first by move=> [t [<- h]].
  by move=> h; exists (F p : S).
have hCount := product_whole_countably_measurable hLeb hLeb
  (euclidean_lebesgue_countably_measurable R m)
  (euclidean_lebesgue_countably_measurable R m).
have hFpos (p : T*T) : (0 <= (F p)%:E)%E.
  rewrite lee_fin /F.
  exact: mulr_ge0 (hWnon _) (hf _).
have hHoriz y : is_measure_integral Leb
    (partial_function_total (fun x : X => (F (x,y))%:E)) (f y)%:E.
  pose tr := @euclidean_translation R m (-y).
  have hTr := @euclidean_lebesgue_translation_pushforward R m (-y).
  have hInj : injective tr.
    by move=> x z; change (-y+x = -y+z -> x=z); exact: addrI.
  have hI : is_measure_integral (measure_pushforward tr Leb) (real_total_integrand w) (1:R)%:E.
    by rewrite hTr.
  have hI' := (@injective_pushforward_integral_iff R X X Leb hLeb tr _ hInj _).2 hI.
  have hShift : Int (fun x => w (x-y)) 1.
    apply: (measure_integral_graph_equivalent _ hI')=> x z.
    change (partial_function_graph (real_total_integrand w) (tr x) z <->
      partial_function_graph (real_total_integrand (fun t => w (t-y))) x z).
    by rewrite !real_total_integrand_graph /tr /euclidean_translation addrC.
  have h := @real_total_integral_scale R X Leb hLeb _ 1 (f y) hShift.
  rewrite mulr1 in h.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite real_total_integrand_graph /F mulrC.
have hVert x : is_measure_integral Leb
    (partial_function_total (fun y : X => (F (x,y))%:E)) (g x)%:E.
  have h := @scalar_vector_integral_identification R X Leb
    (fun z => w (x-z)*f z) (g x) (hConv x).
  apply: (measure_integral_graph_equivalent _ h)=> y z.
  by rewrite real_total_integrand_graph.
have hH := @total_nonnegative_product_sections R X X Leb Leb hLeb hLeb
  (fun p => (F p)%:E) (fun y => (f y)%:E) hCount hFpos hFmeas hHoriz.
have hV := @total_nonnegative_product_vertical_sections R X X Leb Leb hLeb hLeb
  (fun p => (F p)%:E) (fun x => (g x)%:E) hCount hFpos hFmeas hVert.
have hF' : is_measure_integral Leb (partial_function_total (fun y : X => (f y)%:E)) b%:E.
  apply: (measure_integral_graph_equivalent _ hInt)=> x z.
  by rewrite real_total_integrand_graph.
rewrite (measure_integral_unique hH hF') in hV.
apply: (measure_integral_graph_equivalent _ hV)=> x z.
by rewrite real_total_integrand_graph.
Qed.
End SmoothingMass.
