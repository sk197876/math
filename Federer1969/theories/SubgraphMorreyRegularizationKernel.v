(** Federer (1969), 4.1.2, pp. 346–347, and 4.5.9,
    p. 488. The even smoothing kernel has integral one
    in each variable after translation and reflection. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normed_module.
From Federer Require Import RealNormUP NormMetric NormMetricSubtractContinuity NormDifferentialUP
  NormRegularity NormCompactFunctionBound NormClassZeroTopology
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness InnerNorm InnerMetric
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext EuclideanNormClosedBalls
  EuclideanRadonNormPresentation EuclideanLebesgueCompactInner EuclideanNormCountableBase
  SmoothingDilationSealed SmoothingDilationSmooth SmoothingDilationIntegral SmoothingDilationNonzeroRadius
  SubgraphSmoothingEvenKernel MetricClosedBalls RealMetricBackground
  ContinuousDerivativeMeasurable MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasurePushforward
  InjectivePushforwardIntegral CovariantMeasureImage MeasurableFunctionUP MeasurableGraphEquivalence
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  ExtendedRealOrderTopology ScalarCountableEmbedding SummableRealNormed SummableRealFunctionUP
  TotalScalarLpUP TotalScalarMeasurability CountablyMeasurableUP
  ProductMeasure ProductSecondCylinder ProductBorelRegularity
  ProductFunctionCountability RadonBorelRegularity ScalarNormExtendedEmbedding.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreyRegularizationKernel.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hN).
Local Notation RT := (real_line_metric R).
Local Notation Full := (fun _ : X => True).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation phi := (@subgraph_smoothing_even_kernel R n).
Local Notation hPhi := (@subgraph_smoothing_even_kernel_laws R n).
Local Notation family := (@SmoothingDilation.value R n phi).
Local Notation hDilation := (@SmoothingDilation.laws R n phi).
Local Notation P := (product_measure hm hm).
Local Notation hP := (product_measure_is_measure hm hm).
Variable e : R.
Hypothesis he : 0 < e.
Local Notation k := (family e).
Local Notation hSmooth := (@smoothing_dilation_smooth R n phi hPhi family hDilation e he).
Local Notation hK0 := (@smoothing_dilation_nonnegative R n phi hPhi family hDilation e he).
Local Notation hOff := (@smoothing_dilation_zero_beyond_radius R n phi family hPhi hDilation e he).

(** Source for [subgraph_morrey_regularization_kernel_bound]:
    the compact smooth approximating kernel of Federer
    4.1.2, pp. 346–347, in the even form used in
    4.5.9, p. 488. *)
Lemma subgraph_morrey_regularization_kernel_bound :
  exists C : R, 0 <= C /\ forall x, 0 <= k x <= C.
Proof.
pose B := @metric_closed_ball R XT 0 e.
have hBc := @euclidean_norm_closed_ball_compact R n 0 e.
have [C [hC hBound]] := @norm_class_zero_compact_bounded R X R^o N
  (fun t : R^o => `|t|) hN (@scalar_absolute_value_norm R) Full B k hBc
  (fun _ _ => Logic.I) (norm_class_continuous (hSmooth 0%N)).
exists C; split; first exact (ltW hC).
move=> x; apply/andP; split; first exact: (hK0 x).
case: (pselect (B x))=> hx.
- exact: (le_trans (ler_norm _) (hBound x hx)).
- have hNX : e < N x.
    case: (leP (N x) e)=> // hLe.
    exfalso; apply: hx.
    by rewrite /B euclidean_norm_closed_ballE /= subr0.
  rewrite (hOff hNX).
  exact: ltW hC.
Qed.

(** Source for [subgraph_morrey_regularization_kernel_column]:
    kernel normalization in Federer 4.1.2, p. 346,
    transported by the Lebesgue translation law
    of 2.7.16, pp. 134–135. *)
Lemma subgraph_morrey_regularization_kernel_column y :
  is_measure_integral Leb (real_total_integrand (fun x => k (x-y))) (1:R)%:E.
Proof.
pose t (x : XT) : XT := x-y.
have hCancel : cancel t (fun x : XT => x+y) by move=> x; rewrite /t subrK.
have hInj : injective t := can_inj hCancel.
have hPush : measure_pushforward t Leb = Leb := @euclidean_distribution_measure_translation R n (-y).
have hIff := @injective_pushforward_integral_iff R XT XT Leb hm t
  (real_total_integrand k) hInj (1:R)%:E.
rewrite hPush in hIff.
have hNorm := @smoothing_dilation_integral_one R n phi family hPhi hDilation e he.
apply: (measure_integral_graph_equivalent _ (hIff.2 hNorm))=> x z.
by rewrite precompose_total_integrand_graph.
Qed.

(** Source for [subgraph_morrey_regularization_kernel_row]:
    the evenness chosen in Federer 4.5.9, p. 488,
    identifies the opposite translated kernel row. *)
Lemma subgraph_morrey_regularization_kernel_row x :
  is_measure_integral Leb (real_total_integrand (fun y => k (x-y))) (1:R)%:E.
Proof.
apply: (measure_integral_graph_equivalent _ (subgraph_morrey_regularization_kernel_column x))
  => y z.
rewrite !real_total_integrand_graph.
have eY : y-x = -(x-y) by rewrite opprB.
by rewrite eY (subgraph_smoothing_dilation_even hDilation he).
Qed.

(** Source for [subgraph_morrey_regularization_joint_measurable]:
    the kernel integrand for the regularisation of
    Federer 4.5.15, pp. 510–511. Use the measurable
    rectangles in 2.6.2(3), pp. 115–117, and product
    Borel regularity from 2.6.5, p. 120. *)
Lemma subgraph_morrey_regularization_joint_measurable (a : X -> R) :
  is_measure_measurable_function Leb (real_total_integrand a) ->
  is_measure_measurable_function P
    (partial_function_total (fun xy : XT * XT => (k (xy.1-xy.2)*a xy.2)%R%:E :
      extended_real_line R)).
Proof.
move=> hA.
have [U hU] := @euclidean_norm_countable_open_base R n.
have hRad := euclidean_radon_norm_presentation hm (@euclidean_lebesgue_radon R n).
have hBor := @radon_borel_regular R XT Leb hm hRad.
have hPB := @product_measure_borel_regular R XT XT Leb Leb hm hm U U hU hU hBor hBor.
have hC : continuous (fun xy : XT * XT => (k (xy.1-xy.2) : RT)).
  have hK : continuous (k : XT -> RT).
    have hK0' := norm_class_continuous (hSmooth 0%N).
    move=> x.
    have hNear := @norm_class_zero_continuous_at R X R^o N (fun t : R^o => `|t|)
      hN (@scalar_absolute_value_norm R) (fun _=>True) k x hK0' Logic.I.
    exact: (continuous_comp hNear (@scalar_norm_real_identity_continuous R (k x))).
  move=> xy; exact: (continuous_comp
    (@real_norm_metric_subtract_continuous R X N hN xy) (hK (xy.1-xy.2))).
have hKm := @continuous_map_measure_measurable R [the topologicalType of (XT*XT)%type] RT
  P (fun xy : XT * XT => (k (xy.1-xy.2) : RT)) hP hPB hC.
have hAm : is_measure_measurable_function P
    (partial_function_total (fun xy : XT * XT => (a xy.2 : RT))).
  constructor.
    rewrite partial_function_total_domain; exact: (measure_almost_everywhere_true hP).
  move=> O hO.
  have hAM := total_scalar_real_measurable hm (real_integrand_measurable_scalar_norm hm hA).
  have hOmeas := measurable_function_open_preimage hAM hO.
  rewrite !partial_function_total_preimage in hOmeas *.
  have eO : [set xy : XT * XT | O (a xy.2)] = (@setT XT) `*` ((a : XT -> RT) @^-1` O).
    apply/seteqP; by split=> [xy hxy|xy [_ hxy]]; [split|].
  change (measure_measurable P [set xy : XT * XT | O (a xy.2)]).
  rewrite eO.
  exact: (@product_second_cylinder_measurable R XT XT Leb Leb hm hm _ hOmeas).
have hKf := real_total_scalar_measurable hP hKm.
have hAf := real_total_scalar_measurable hP hAm.
have hMul : continuous (fun xy : RT * RT => xy.1 * xy.2 : RT).
  change (continuous (fun xy : R^o * R^o => xy.1*xy.2)).
  move=> xy; exact: (cvgM cvg_fst cvg_snd).
have h := @total_scalar_continuous_binary_operation R (XT*XT)%type P hP
  (fun xy => k (xy.1-xy.2)) (fun xy => a xy.2) (fun xy => xy.1*xy.2) hMul hKf hAf.
have hMeas := scalar_real_integrand_measurable hP h.
apply: (@measurable_function_graph_equivalent R (XT*XT)%type (extended_real_line R) P _ _ _ hMeas)
  => xy z.
by rewrite real_total_integrand_graph.
Qed.
End SubgraphMorreyRegularizationKernel.
