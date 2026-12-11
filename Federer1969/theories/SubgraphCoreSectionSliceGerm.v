(** Federer (1969), 4.5.9 (14), p. 493. Apply the compact slicing
    theorem 4.3.8 to local representatives. Slicing by height
    preserves agreement on the open neighbourhood. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms CurrentSpaces CurrentEvaluation CurrentContraction
  CurrentSupportGeometry CurrentTestFormProductLeftSupport SmoothCompactSet
  SmoothTestSpaces SmoothTestEvaluation CurrentNeighbourhoodCutoff
  LipschitzUP FlatCurrentsUP MapSliceLocalFlat
  MeasureUP MeasureAlmostUP MeasureAlmostBasic EuclideanLebesgueDimensions
  SubgraphLocalHeightSliceBoundary.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreSectionSliceGerm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N d : nat.
Local Notation m := (d + 1)%N.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable F : X -> Y.
Hypothesis hF : @is_locally_metric_lipschitz R XT YT U F.
Local Notation C r := (@current_space R h2 N U hU r).
Local Notation D r := (@current_test_space R h2 N U hU r).
Local Notation cv r := (@current_value R h2 N U hU r).
Local Notation supp r := (@current_test_support R h2 N r U hU).
Local Notation lflat r := (@is_locally_flat_current R h2 N r U hU).
Local Notation hE r := (@current_smooth_space_laws R h2 N U hU r).
Local Notation inc r := (smooth_test_inclusion (hE r)).
Local Notation contract r g P :=
  (@current_contraction R h2 N 0 r U hU (inc 0 g) P).
Local Notation local_slice P hP := (@map_slice_local R h2 N 1 d U hU F hF P hP).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R 1).

(** Source for [subgraph_core_section_slice_germ]: in the use of
    4.3.8 in Federer 4.5.9 (14), p. 493, the actual locally flat
    slice and that of a compact representative agree near each
    original point. The cutoff characterization is 4.3.1, p. 437. *)
Lemma subgraph_core_section_slice_germ (P Q : C m)
    (hP : lflat m P) (hQ : lflat m Q) (W : set XT) :
  open W -> W `<=` U ->
  (forall phi : D m, supp m phi `<=` W -> cv m P phi = cv m Q phi) ->
  measure_almost_everywhere Leb [set y : Y |
    forall psi : D d, supp d psi `<=` W ->
      cv d (local_slice P hP y) psi = cv d (local_slice Q hQ y) psi].
Proof.
move=> hW hWU hAgree.
have hPS := @federer_4_3_1_slice_locally_flat R h2 N 1 d U hU F hF P hP.
have hQS := @federer_4_3_1_slice_locally_flat R h2 N 1 d U hU F hF Q hQ.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hPS hQS)) => y [[hp _] [hq _]] psi hPsi.
pose K := @Build_smooth_compact_set R X NX hNX U (supp d psi)
  (subset_trans hPsi hWU) (smooth_test_support_compact (hE d) psi).
have [g [hGW [V [_ [hKV [_ hOne]]]]]] :=
  @current_neighbourhood_scalar_cutoff R h2 N U hU K W hW hPsi hWU.
have hFix := @map_slice_cutoff_test_fix R h2 N U hU d g V psi hOne hKV.
have hCV (L : C d) : cv d (contract d g L) psi = cv d L psi.
  by rewrite current_contraction_evaluation hFix.
rewrite -(hCV (local_slice P hP y)) -(hCV (local_slice Q hQ y)).
apply: (@subgraph_height_slice_test_agreement R h2 N U hU F hF d
  (contract m g P) (contract m g Q) (hP g) (hQ g) y _ _ W psi
  (hp g) (hq g) _ hPsi).
move=> phi _; rewrite !current_contraction_evaluation.
apply: hAgree.
exact: (subset_trans
  (@current_test_form_product_left_support R h2 N 0 m U hU g phi) hGW).
Qed.

End SubgraphCoreSectionSliceGerm.
