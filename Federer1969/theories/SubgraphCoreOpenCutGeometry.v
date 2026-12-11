(** Federer (1969), 4.5.9(5), p. 492. The actual open-ball cut
    has compact support in the containing closed ball. The equal
    degrees used for the horizontal contraction leave the cut intact. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  CurrentSpaces CurrentDomain CurrentIntegrationCriterion CurrentSupportGeometry
  CurrentDegreeTransport CurrentMeasurableRestriction CurrentSlicesUP
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP RadonMeasureUP MeasureUP
  SmoothCompactSet IsotropyGroupTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreOpenCutGeometry.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Local Notation C m := (@current_space R h2 n U hU m).
Local Notation rep m := (@is_integration_representable_current R h2 n m U hU).
Local Notation spt m := (@current_support R h2 n U hU m).
Local Notation mu m T hT := (@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation cut m T hT B hB :=
  (@current_measurable_restriction R h2 n m U hU T hT B hB).
Local Notation tr a b := (@current_degree_transport R h2 n U hU a b).
Local Notation lifted W := ((@set_val XT U) @^-1` W).

(** Source for [subgraph_core_open_cut_measurable]: the original
    variation measures the actual open ball in Federer 4.5.9(5),
    p. 492, by the Radon law in 4.1.7 and 2.2.5. *)
Lemma subgraph_core_open_cut_measurable m (T : C m) (hT : rep m T)
    (W : set XT) : open W -> measure_measurable (mu m T hT) (lifted W).
Proof.
move=> hW.
have hr := distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU T hT)).
apply: (@radon_open_measurable R UT _ hr).
exact: ((@continuousP UT XT set_val).1
  (@set_type_val_continuous XT U) W hW).
Qed.

(** Source for [subgraph_core_open_cut_support]: Federer 4.5.9(5),
    p. 492. A compact set containing the restricting set contains
    the support of the actual cut, by the outside action in 4.2.1. *)
Lemma subgraph_core_open_cut_support m (T : C m) (hT : rep m T)
    (W : set XT) (hW : measure_measurable (mu m T hT) (lifted W))
    (K : smooth_compact_set hNX U) : W `<=` smooth_compact_carrier K ->
  spt m (cut m T hT (lifted W) hW) `<=` smooth_compact_carrier K.
Proof.
move=> hK.
apply: (@current_support_compact_criterion R h2 n m U hU K _).2.
move=> phi hPhi.
apply: (@current_measurable_restriction_test_outside R h2 n m U hU
  T hT (lifted W) hW phi) => x hx hWx.
exact: (hPhi _ hx).2 (hK (set_val x) hWx).
Qed.

(** Source for [subgraph_core_cut_transport_representable]: the
    representation in 4.1.7 is unchanged when the degree is written
    n+0 for the horizontal cut in Federer 4.5.9(5), p. 492. *)
Lemma subgraph_core_cut_transport_representable a b (e : a = b) (T : C a) :
  rep a T -> rep b (tr a b e T).
Proof. by case: b / e. Qed.

(** Source for [subgraph_core_cut_transport_variation]: the same
    original measure indexes the restrictions when the equal
    degrees are identified in Federer 4.5.9(5), p. 492. *)
Lemma subgraph_core_cut_transport_variation a b (e : a = b) (T : C a)
    (hT : rep a T) (hTr : rep b (tr a b e T)) :
  mu b (tr a b e T) hTr = mu a T hT.
Proof. by case: b / e in hTr *; rewrite (Prop_irrelevance hTr hT). Qed.

(** Source for [subgraph_core_cut_transport]: degree identification
    commutes with the literal measurable restriction of 4.1.7 used in
    the horizontal calculation of Federer 4.5.9(5), p. 492. *)
Lemma subgraph_core_cut_transport a b (e : a = b) (T : C a)
    (hT : rep a T) (hTr : rep b (tr a b e T)) (B : set UT)
    (hB : measure_measurable (mu a T hT) B)
    (hTrB : measure_measurable (mu b (tr a b e T) hTr) B) :
  tr a b e (cut a T hT B hB) = cut b (tr a b e T) hTr B hTrB.
Proof.
case: b / e in hTr hTrB *.
have eH : hTr = hT := Prop_irrelevance _ _.
subst hTr; by rewrite (Prop_irrelevance hTrB hB).
Qed.

End SubgraphCoreOpenCutGeometry.
