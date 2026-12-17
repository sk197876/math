(** Equal-degree identifications used in the test action
    of Federer (1969), 4.3.9 (2)–(3), pp. 445–446. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  ExteriorHomogeneousProducts CurrentDomain CurrentSpaces CurrentDegreeTransport
  CurrentIntegrationCriterion NormalisedCurrentSealed FlatCurrentsUP SmoothCompactSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section SliceTimeDegreeTransport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable N : nat.
Variable U : set (R_n R N).
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R N)) U x.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation rep d := (@is_integration_representable_current R h2 N d U hU).
Local Notation mu d T hT := (@NormalisedCurrent.measure R h2 N d U hU T hT).
Local Notation xi d T hT := (@NormalisedCurrent.auxiliary_density R h2 N d U hU T hT).
Local Notation Flat d := (@is_flat_current R h2 N d U hU).
Local Notation Tr a b e := (@current_degree_transport R h2 N U hU a b e).

(** Source for [slice_time_normalised_transport]: identifying
    equal degrees in the representation in Federer 4.1.7,
    pp. 356–358, preserves the measure and reindexes the density. *)
Lemma slice_time_normalised_transport a b (e : a = b)
    (P : C a) (hP : rep a P) (hP' : rep b (Tr a b e P)) :
  mu b (Tr a b e P) hP' = mu a P hP /\
  forall z, xi b (Tr a b e P) hP' z = exterior_reindex e (xi a P hP z).
Proof. by case: b / e in hP' *; rewrite (Prop_irrelevance hP' hP). Qed.

(** Source for [slice_time_flat_transport]: identifying
    equal degrees preserves the compact flat membership
    of Federer 4.1.12, p. 368. *)
Lemma slice_time_flat_transport a b (e : a = b) (P : C a) :
  Flat a P -> Flat b (Tr a b e P).
Proof. by case: b / e. Qed.

(** Source for [slice_time_flat_transport_supported]: the same
    degree identification preserves the index K of Federer
    4.1.12, p. 368. *)
Lemma slice_time_flat_transport_supported a b (e : a = b)
    (K : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R N)) U)
    (P : C a) :
  @is_flat_current_supported_in R h2 N a U hU K P ->
  @is_flat_current_supported_in R h2 N b U hU K (Tr a b e P).
Proof. by case: b / e. Qed.
End SliceTimeDegreeTransport.

(** Source for [slice_time_product_slice_degree]: the contracted
    degree in Federer 4.3.9 (2)–(3), pp. 445–446, is
    [1+m-n], allowing degree zero in the boundary term. *)
Lemma slice_time_product_slice_degree m j p (e : m = (j+p)%N) :
  m.+1 = (p+j.+1)%N.
Proof.
exact: (etrans (congr1 succn e) (addnC j.+1 p)).
Qed.

(** Source for [slice_time_exterior_transport_compose]: successive
    equal-degree changes in the exterior pairing of
    Federer 4.3.9 (2), p. 446. *)
Lemma slice_time_exterior_transport_compose (R : realType) (V : lmodType R)
    a b c (e : a=b) (f : b=c) (v : exterior_power V a) :
  exterior_reindex f (exterior_reindex e v) = exterior_reindex (etrans e f) v.
Proof. by case: b / e in f *; case: c / f. Qed.
