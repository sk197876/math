(** Federer (1969), 4.2.26, p. 430. In top degree the original
    mass of a balanced representative is at most the ordinary mass
    obtained by subtracting an integer multiple of another
    rectifiable top current. This is the scalar comparison under
    the integral in the printed argument. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ExtendedRealOrderTopology
  GrassmannAbbreviations EuclideanInnerProduct RealNormUP NormMetric InnerNorm
  CurrentSpaces CurrentPointEvaluation CurrentMassSealed
  CurrentOpenAmbientVariationLaws
  EuclideanLebesgueDimensions MeasureUP MeasurableFunctionUP
  MeasureAlmostUP MeasureAlmostBasic PartialExtendedOrderLoci
  MeasureIntegralUP MeasureUpperIntegralMonotone MeasureSubsetIntegral
  MeasureDensity MeasurableGraphEquivalence
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionality
  PartialZeroExtension PartialZeroExtensionLaws
  SummableRealFunctionUP SummableRealArithmetic
  NonnegativeExtendedNormScale NormalTopCoefficient
  SubgraphCurrentStatement SubgraphCurrentLocalSummable
  SubgraphMeasurableTopVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuRepresentativeTopComparison.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Variable nu : nat.
Local Notation Z := (R_n R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation Mt := (@CurrentMass.value R h2 n n setT hV).
Local Notation cv := (@current_value R h2 n setT hV n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation a := (nu%:R : R).
Local Notation measurable f :=
  (is_measure_measurable_function Leb (real_total_integrand f)).
Local Notation restriction := (@subgraph_current_restriction R h2 n).
Local Notation norm_integrand f :=
  (real_total_integrand (fun x : Z => `|f x|)).

(** Source for [nu_top_natmul_scalar_measurable]: the scalar
    representing nu Q in Federer 4.2.26, p. 430, is measurable by
    the multiplication law of 2.4.4(3), p. 82. *)
Local Lemma nu_top_natmul_scalar_measurable (q : Z -> R) :
  measurable q -> measurable (fun x => a * q x).
Proof.
move=> hq.
have hTotal : is_measure_measurable_function Leb
    (partial_function_total (fun x : Z => ((q x)%:E : extended_real_line R))).
  apply: (measurable_function_graph_equivalent _ hq)=> x z.
  exact: real_total_integrand_graph.
have hScale := @measurable_total_extended_scale R Z Leb hm _ a hTotal.
apply: (measurable_function_graph_equivalent _ hScale)=> x z.
rewrite real_total_integrand_graph.
change (((a%:E * (q x)%:E)%E = z) <-> (a * q x)%:E = z).
by rewrite -EFinM.
Qed.

(** Source for [nu_top_natmul_scalar_action]: the actual multiple
    nu Q in Federer 4.2.26, p. 430, has the original action of
    the scalar multiple of its top density by linearity in 4.1.7. *)
Local Lemma nu_top_natmul_scalar_action (Q : C) (q : Z -> R) :
  restriction Q q -> restriction (Q *+ nu) (fun x => a * q x).
Proof.
move=> hQ phi.
have hI := @real_total_integral_scale R Z Leb hm _ _ a (hQ phi).
have e : (fun x : Z => a * (coef phi x * q x)) =
    (fun x : Z => coef phi x * (a * q x)).
  by apply: funext=> x; rewrite mulrCA.
change (is_measure_integral Leb
  (real_total_integrand (fun x : Z => coef phi x * (a * q x)))
  (cv (Q *+ nu) phi)%:E).
rewrite -scaler_nat current_value_scale.
by rewrite e in hI.
Qed.

(** Source for [nu_top_residual_mass_comparison]: the inequality
    M(T) <= M(T - nu Q) for a top-dimensional representative and
    an integer-valued top correction in Federer 4.2.26, p. 430.
    The scalar inequality is supplied pointwise almost everywhere. *)
Lemma nu_top_residual_mass_comparison (T Q : C) (t q : Z -> R) :
  measurable t -> restriction T t -> measurable q -> restriction Q q ->
  measure_almost_everywhere Leb [set x | `|t x| <= `|t x - a * q x|] ->
  (Mt T <= Mt (T - Q *+ nu))%E.
Proof.
move=> ht hT hq hQ hSmall.
pose g := fun x : Z => a * q x.
have hg : measurable g := nu_top_natmul_scalar_measurable hq.
have hG : restriction (Q *+ nu) g := nu_top_natmul_scalar_action hQ.
have hMeas := subgraph_current_difference_measurable ht hg.
have hAction : restriction (T - Q *+ nu) (fun x => t x - g x).
  move=> phi.
  have hi := real_total_integral_subtract hm (hT phi) (hG phi).
  have e : (fun x : Z => coef phi x * t x - coef phi x * g x) =
      (fun x : Z => coef phi x * (t x - g x)).
    by apply: funext=> x; rewrite mulrBr.
  change (is_measure_integral Leb
    (real_total_integrand (fun x : Z => coef phi x * (t x - g x)))
    (@current_point_evaluation R h2 n n setT hV phi (T - Q *+ nu))%:E).
  rewrite e in hi.
  by rewrite linearB.
have [hReprT eT] := @subgraph_measurable_top_variation R h2 n t T ht hT.
have [hReprS eS] := @subgraph_measurable_top_variation R h2 n
  (fun x => t x - g x) (T - Q *+ nu) hMeas hAction.
have mT := @current_open_ambient_variation_total R h2 n n setT hV T hReprT.
have mS := @current_open_ambient_variation_total R h2 n n setT hV
  (T - Q *+ nu) hReprS.
have eWhole (u : partial_function Z (extended_real_line R)) :
    partial_function_zero_extension 0%E setT u = u.
  apply: partial_function_graph_extensionality=> x z.
  exact: partial_zero_extension_whole_graph.
rewrite -mT -mS eT eS !measure_with_density_laws
  /measure_subset_upper_integral !eWhole.
apply: (@measure_upper_integral_monotone R Z Leb hm).
apply: (measure_almost_everywhere_mono hm _ hSmall)=> x hx.
exists (`|t x|)%:E, (`|t x - g x|)%:E; split.
- exact/real_total_integrand_graph.
split; first exact/real_total_integrand_graph.
by rewrite lee_fin; exact: hx.
Qed.
End NuRepresentativeTopComparison.
