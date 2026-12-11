(** Gilbarg and Trudinger (2001), Lemma 7.14, p. 161.
    The actual signed potential kernel and ray evaluations are
    measurable for Lebesgue measure and the radial product measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerMetric EuclideanLebesgueDimensions EuclideanLebesgueHaar RealMetricBackground
  NormClassOneUP Hom HausdorffMeasure HausdorffMeasureLaws HausdorffClosedCoverAgreement
  EuclideanSphereMeasurable LebesgueScalarMeasure StieltjesBorelRegularity
  TaggedStepMeasurability MeasureUP MeasureRestriction MeasureAlmostBasic
  BorelRegularMeasureUP BorelRegularRestriction TopologicalBorel BorelFunctionUP
  ProductMeasureUP ProductMeasure ProductBorelRegularity TopologicalProductMaps BorelFunctionBasic
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages MeasurableFunctionUP MeasurableRealEmbedding
  MeasurableGraphEquivalence SummableRealFunctionUP.
From GT2001 Require Import PotentialRadialBorel.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialMeasurability.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation M := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation S := ([set w : T | NX w = 1]).
Local Notation H := (@hausdorff_measure R T (n-1)).
Local Notation L1 := (@lebesgue_scalar_measure R).
Variable L : R.
Local Notation I := ([set t : R | (0 < t <= L)%R]).
Local Notation hL1 := (@lebesgue_scalar_is_measure R).
Local Notation hH := (@hausdorff_measure_is_measure R T (n-1)).
Local Notation mu := (measure_restrict L1 I).
Local Notation sigma := (measure_restrict H S).
Local Notation hm := (measure_restrict_is_measure hL1 I).
Local Notation hs := (measure_restrict_is_measure hH S).
Variables (u : X -> R^o) (D : X -> Hom X R^o).
Hypothesis hD : is_norm_class_one_field NX NS setT u D.
Variable x : X.
Local Notation rad := (fun p : M*T => (D (x+p.1*:p.2) (-p.2) : M)).
Local Notation ker := (fun z : T => ((D (x+z) (-z)/(NX z)^+n) : M)).

Lemma gt_7_14_borel_integrand (Z : topologicalType)
    (nu : set Z -> \bar R) (hNu : is_measure nu) (hReg : is_borel_regular_measure nu) (f : Z -> M) :
  is_borel_function f -> is_measure_measurable_function nu (real_total_integrand f).
Proof.
move=> hF.
have hMeas : is_measure_measurable_function nu (partial_function_total f).
  constructor.
  - rewrite partial_function_total_domain; exact: measure_almost_everywhere_true.
  - move=> W hW; rewrite partial_function_total_preimage.
    exact: (borel_regular_borel_measurable hNu hReg (hF W hW)).
have hEmbed := measurable_total_real_embedding hNu hMeas.
apply: (measurable_function_graph_equivalent _ hEmbed)=> y z.
by rewrite real_total_integrand_graph.
Qed.

Local Lemma gt_7_14_ray_measures :
  @is_borel_regular_measure R M mu /\ @is_borel_regular_measure R T sigma.
Proof.
have hI : @borel_set M I.
  have e : I = [set t : R | t \in `]0,L]] by apply/seteqP; split=> t; rewrite /mkset in_itv.
  by rewrite e; exact: right_closed_interval_borel.
have hS : @borel_set T S := closed_borel_set (@euclidean_norm_sphere_closed R n 1).
split.
- exact: (@borel_regular_restrict_borel R M L1 hL1 (@lebesgue_scalar_borel_regular R) I hI).
exact: (@borel_regular_restrict_borel R T H hH (@hausdorff_measure_borel_regular R T (n-1)) S hS).
Qed.

Theorem gt_7_14_ray_product_measurable :
  is_measure_measurable_function (product_measure hm hs) (real_total_integrand rad).
Proof.
have [U hU] := @real_line_countable_open_base_exists R.
have [V hV] := @euclidean_countable_open_base R n.
have [hMu hSigma] := gt_7_14_ray_measures.
have hP := @product_measure_borel_regular R M T mu sigma hm hs U V hU hV hMu hSigma.
exact (@gt_7_14_borel_integrand [the topologicalType of (M*T)%type]
  (product_measure hm hs) (product_measure_is_measure hm hs) hP rad
  (@gt_7_14_ray_borel R n u D hD x)).
Qed.

Theorem gt_7_14_ray_section_measurable t :
  is_measure_measurable_function sigma (real_total_integrand (fun w : T => rad (t,w))).
Proof.
apply: (@gt_7_14_borel_integrand T sigma hs gt_7_14_ray_measures.2).
refine (@borel_function_composition [the topologicalType of T] [the topologicalType of (M*T)%type]
  [the topologicalType of M] (fun w : T => ((t : M),w)) rad _ (@gt_7_14_ray_borel R n u D hD x)).
apply: continuous_borel_function.
apply: (@topological_pair_continuous T M T (fun _ => t) id); first exact: cst_continuous.
by move=> w; exact: cvg_id.
Qed.

Theorem gt_7_14_signed_kernel_measurable : (0 < n)%N ->
  is_measure_measurable_function Leb (real_total_integrand ker).
Proof.
move=> hn.
exact: (@gt_7_14_borel_integrand T Leb (euclidean_lebesgue_is_measure R n)
  (euclidean_lebesgue_borel_regular R n) ker (@gt_7_14_signed_kernel_borel R n u D hD x hn)).
Qed.
End RadialMeasurability.
