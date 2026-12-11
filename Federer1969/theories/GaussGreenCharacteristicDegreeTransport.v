(** Federer (1969), 4.5.6(1),(3), pp. 478–479. The characteristic
    boundary statements use the actual top degree, including the
    arithmetic indexing n+1 in the subgraph region of 4.5.9. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormMetric NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness MetricDensities HausdorffMeasure PartialFunctionUP
  MeasureUP MeasureRestriction MeasureAlmostUP EuclideanLebesgueDimensions
  CurrentSpaces CurrentDegreeTransport CurrentBoundary
  CurrentIntegrationCriterion CurrentAmbientVariation
  EuclideanCharacteristicCurrent GaussGreenExteriorNormal
  GaussGreenCharacteristicTheorem.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenCharacteristicDegreeTransport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation X n := (R_n R n).
Local Notation I n := (@euclidean_inner_productP R n).
Local Notation NX n := (inner_norm (I n)).
Local Notation XT n := (real_norm_metric_space (inner_norm_real_norm (I n))).
Local Notation IT n := (inner_metric_space (I n)).
Local Notation F n := (@setT (X n)).
Local Notation hF n := (fun (x : X n) (_ : True) =>
  @norm_full_domain_interior R (X n) (NX n) x).
Local Notation Leb n := (@euclidean_lebesgue_measure R n).
Local Notation H n := (@hausdorff_measure R (IT n) j).
Local Notation bd n e A hA := (@current_boundary R h2 n j (F n) (hF n)
  (@current_degree_transport R h2 n (F n) (hF n) n j.+1 e
    (@euclidean_characteristic_current R h2 n A hA))).
Local Notation rep n T :=
  (@is_integration_representable_current R h2 n j (F n) (hF n) T).
Local Notation mu n T hT := (@current_ambient_variation R h2 n j T hT).
Local Notation B n A := [set x : IT n | exists u : X n,
  @is_gauss_green_exterior_normal R n A x u].

(** Source for [federer_4_5_6_1_3_at_top_degree]: the exact
    Gauss–Green carrier identities after equal-degree transport,
    as used on the measured region in 4.5.9(5), p. 491. *)
Lemma federer_4_5_6_1_3_at_top_degree n (e : n = j.+1)
    (A : set (X n)) (hA : measure_measurable (Leb n) A)
    (hT : rep n (bd n e A hA)) :
  mu n (bd n e A hA) hT = measure_restrict (H n) (B n A) /\
  measure_almost_everywhere_on (H n) (~` B n A) [set x : IT n |
    partial_function_graph
      (@metric_density R (XT n) j (mu n (bd n e A hA) hT)) x 0%E /\
    (partial_function_graph
      (@metric_density R (IT n) n (measure_restrict (Leb n) A)) x 0%E \/
     partial_function_graph
      (@metric_density R (IT n) n (measure_restrict (Leb n) (~` A))) x 0%E)].
Proof.
subst n.
exact: (@federer_4_5_6_1_3 R h2 j A hA hT).
Qed.
End GaussGreenCharacteristicDegreeTransport.
