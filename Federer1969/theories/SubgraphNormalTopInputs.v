(** Federer (1969), 4.5.9 (6) and (7), p. 489. The projected
    contraction measures are Radon, and S is locally normal with
    zero boundary. These are the hypotheses for 4.5.8. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  NormDifferentialUP GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness CurrentSpaces CurrentBoundary CurrentConstantFields
  CurrentContraction CurrentDegreeTransport CurrentIntegrationCriterion
  CurrentRepresentableLinear CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentMassFiniteAlgebra NormalCurrentsUP
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner
  EuclideanRadonNormPresentation MeasureUP MeasureBasic MeasurePushforward
  RadonMeasureUP NormalTopSlab NormalTopSlabForm NormalTopForms
  NormalTopCoefficient NormalTopStatement NormalTopBoundaryValue
  SubgraphCurrentStatement SubgraphCurrentBoundary SubgraphBoundaryCycle
  SubgraphSmoothingMassEndpoint SubgraphSmoothingBoundaryVariation
  SubgraphSmoothingLowerVariation SubgraphSmoothingBoundaryContractions
  SubgraphProjectedRadon.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [subgraph_zero_ambient_variation]: the zero boundary
    term in the application of 4.5.8 in Federer 4.5.9, p. 489, has
    identically zero variation, by 4.1.7 and 4.1.28. *)
Local Lemma subgraph_zero_ambient_variation (R : realType)
    (h2 : (1 + 1 : R) != 0) n m (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (hZ : @is_integration_representable_current R h2 n m U hU 0) :
  @CurrentOpenAmbientVariation.value R h2 n m U hU 0 hZ = (fun _ => 0%E).
Proof.
pose mu := @CurrentOpenAmbientVariation.value R h2 n m U hU 0 hZ.
have hm := @current_open_ambient_variation_measure R h2 n m U hU 0 hZ.
have e : mu setT = 0%E.
  by rewrite /mu current_open_ambient_variation_total current_mass_zero.
apply: funext => A.
change (mu A = 0%E).
apply/eqP; rewrite eq_le; apply/andP; split.
  rewrite -e.
  exact: (@measure_mono R _ mu hm A setT (subsetT A)).
exact: (@measure_nonnegative R _ mu hm A).
Qed.

Section SubgraphNormalTopInputs.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation EZ := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation Tbase := (@current_space R h2 n setT hV n).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation hLebR := (euclidean_radon_norm_presentation hLeb
  (@euclidean_lebesgue_radon R n)).
Local Notation proj := (@normal_top_image R n).
Local Notation vary m Q := (@normal_top_variation R h2 n m Q).
Local Notation repT := (@is_integration_representable_current R h2 n n setT hV).
Local Notation varT T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n n setT hV T hT).
Local Notation Qh f := (@normal_top_lower_current R h2 n (S f)).
Local Notation base_form := (@current_constant_form R h2 (n + 1) setT hU n
  (@normal_top_lower_covector R h2 n)).
Local Notation cast Q := (@current_degree_transport R h2 (n + 1) setT hU
  n (n + 0) (esym (addn0 n)) Q).
Local Notation Q0 f := (@current_contraction R h2 (n + 1) n 0 setT hU
  base_form (cast (S f))).

(** Source for [subgraph_lower_projected_radon]: the projected lower
    contractions used in Federer 4.5.9 (6), p. 489, are Radon because
    they are dominated by the original Radon measures on the base. *)
Lemma subgraph_lower_projected_radon (f : Z -> R) (T : Tbase) :
  @subgraph_current_hypotheses R h2 n T f ->
  @is_radon_measure R EZ (proj (vary 0 (Q0 f))) /\
  @is_radon_measure R EZ (proj (vary 0 (Qh f))).
Proof.
move=> hHyp; have [_ _ hN] := hHyp.
have hT : repT T := hN.1.
have [h0 [hH hB]] := @subgraph_smoothing_lower_projected_bounds
  R h2 n f T hT hHyp.
split.
  apply: (@subgraph_normal_top_variation_image_radon R h2 n 0 (Q0 f) h0
    Leb hLeb hLebR) => B.
  by rewrite (@subgraph_normal_top_variation_image_ambient R h2 n 0 (Q0 f) h0);
    exact: (hB B).1.
apply: (@subgraph_normal_top_variation_image_radon R h2 n 0 (Qh f) hH
  (varT T hT) (@current_open_ambient_variation_measure R h2 n n setT hV T hT)
  (@subgraph_base_variation_radon R h2 n n T hT)) => B.
by rewrite (@subgraph_normal_top_variation_image_ambient R h2 n 0 (Qh f) hH);
  exact: (hB B).2.
Qed.

End SubgraphNormalTopInputs.

Section SubgraphNormalTopPositive.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation Tbase := (@current_space R h2 n setT hV n).
Local Notation CQ m := (@current_space R h2 (n + 1) setT hU m).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation varB T hB :=
  (@CurrentOpenAmbientVariation.value R h2 n d setT hV (bd T) hB).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation Qv f := (@normal_top_last_current R h2 d (S f)).
Local Notation proj := (@normal_top_image R n).
Local Notation vary m Q := (@normal_top_variation R h2 n m Q).

(** Source for [subgraph_normal_top_inputs]: the locally normal
    current and the three projected Radon measures used to apply
    Federer 4.5.8 in the proof of 4.5.9 (7), p. 489. *)
Lemma subgraph_normal_top_inputs (f : Z -> R) (T : Tbase) :
  @subgraph_current_hypotheses R h2 n T f ->
  @is_locally_normal_current R h2 (n + 1) setT hU n (S f) /\
  @normal_top_radon_hypotheses R h2 n (S f).
Proof.
move=> hHyp; have [_ _ hN] := hHyp.
have [hS _] := @federer_4_5_9_11_positive R h2 d f T hN.2 hHyp.
have [_ hHr] := @subgraph_lower_projected_radon R h2 n f T hHyp.
have [hB [hVf hDom]] := @subgraph_smoothing_vertical_projected_bound
  R h2 d f T hHyp.
split.
  split; first exact: hS.
  change (@is_integration_representable_current R h2 (n + 1) d setT hU
    (@current_boundary R h2 (n + 1) d setT hU (S f))).
  rewrite subgraph_boundary_cycle; exact: represented_current_zero.
split; first exact: hHr.
  apply: (@subgraph_normal_top_variation_image_radon R h2 n d (Qv f) hVf
    (varB T hB) (@current_open_ambient_variation_measure R h2 n d setT hV
      (bd T) hB) (@subgraph_base_variation_radon R h2 n d (bd T) hB)) => B.
  by rewrite (@subgraph_normal_top_variation_image_ambient R h2 n d
    (Qv f) hVf); exact: hDom.
rewrite normal_top_boundary_variation_current subgraph_boundary_height_zero.
have hZ := @represented_current_zero R h2 (n + 1) d setT hU.
rewrite (@subgraph_normal_top_variation_image_ambient R h2 n d (0 : CQ d) hZ)
  (subgraph_zero_ambient_variation hZ).
have hZB := @represented_current_zero R h2 n d setT hV.
have hRadon := @subgraph_base_variation_radon R h2 n d 0 hZB.
by rewrite (subgraph_zero_ambient_variation hZB) in hRadon.
Qed.

End SubgraphNormalTopPositive.
