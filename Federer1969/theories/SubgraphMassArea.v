(** Federer (1969), 4.5.9 (1), proof on p. 486: "From 4.1.25 and 3.2.3
    we see that ||S|| = H^n restricted im g = g_#(L^n restricted J_n g),
    since g is univalent".  The second identity, for the Lipschitzian
    modification g~ = g o pi_r: by 3.2.3, p. 243, in its univalent form
    (the library's euclidean_injective_area_mass, 3.2.10, p. 248),
    H^n(g~(C)) = int_C J_n g~ dL^n for every L^n measurable C. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP LipschitzBasic
  HilbertFormCompactness HausdorffMeasure
  EuclideanLebesgueDimensions MeasureUP MeasureSubsetIntegral
  EuclideanJacobianMeasurable InjectiveAreaMass NormalTopSlab
  SubgraphGraphMap SubgraphLipschitzModification SubgraphMassChart
  SubgraphMassFibre.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphMassArea.
Variable R : realType.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation IZ := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation IX :=
  (inner_metric_space (@euclidean_inner_productP R (n + 1))).
Local Notation H := (@hausdorff_measure R IX n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation gt r := (subgraph_graph_map (subgraph_lipschitz_modification
  f r)).

(** Source for [subgraph_mass_area]: "From 4.1.25 and 3.2.3 we see that
    ||S|| = H^n restricted im g = g_#(L^n restricted J_n g), since g is
    univalent", Federer 4.5.9, proof of (1), p. 486: for the univalent
    Lipschitzian g~ = g o pi_r, H^n(g~(C)) = int_C J_n g~ dL^n for every
    L^n measurable C (3.2.3, p. 243, univalent case).  Supporting lemma
    (the 3.2.3 half of Federer's sentence, localised). *)
Lemma subgraph_mass_area r (hr : 0 < r) (C : set Z) :
  measure_measurable Leb C ->
  is_measure_subset_integral Leb C
    (extended_euclidean_jacobian (gt r : IZ -> IX)) (H (gt r @` C)).
Proof.
move=> hC.
apply: (@euclidean_injective_area_mass R n (n + 1) (gt r : IZ -> IX) C
  (subgraph_modification_metric_lipschitz hLip hr) hC).
by move=> x y _ _; exact: subgraph_graph_map_injective.
Qed.

End SubgraphMassArea.
