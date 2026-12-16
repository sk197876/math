(** Whitney (1934), §12, (12.3)–(12.4), p. 72. Subtract
    the two Taylor extensions on the same partition and differentiate
    their locally finite difference. The bound sums the differentiated
    tail contributions over the centres meeting the neighbourhood. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP Hom ContinuousMultilinearUP ContinuousMultilinearSealed
  PolynomialFunctions NormHigherDifferentialUP FiniteFamilySumUP
  NormPartitionUnityUP NormLocallyFiniteFamilyUP EuclideanPartitionFamilyUP EuclideanPartitionBallCoverUP
  EuclideanPartitionOverlapNeighborhood NormLocalFiniteSumDifferentials
  WhitneyExtensionFunction WhitneyDerivativeSums.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InfiniteExtensionDifference.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Variables (Y : lmodType R) (NY : Y -> R) (hNY : is_real_norm NY).
Local Notation Z i := (@ContinuousMultilinear.space R i E Y N NY hN hNY).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i E Y N NY hN hNY).
Local Notation ZN i := (@ContinuousMultilinear.norm R i E Y N NY hN hNY).
Local Notation hZ i := (ContinuousMultilinear.laws i hN hNY).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation eW i := (@ContinuousMultilinear.evaluation R i E R^o N abs hN hAbs).
Local Notation WN i := (@ContinuousMultilinear.norm R i E R^o N abs hN hAbs).
Variable A : set X.
Hypothesis closed_A : closed A.
Local Notation Phi := ([set (~` A : set X)]).
Local Notation U := (\bigcup_(T in Phi) T).
Variable S : set X.
Variables (sigma : X -> R) (v : X -> X -> R).
Hypothesis cover : is_federer_partition_ball_cover Phi S.
Hypothesis partition : is_euclidean_partition_family (fun i => eW i) (fun i => WN i) Phi S sigma v.
Variables P Q : X -> PolynomialFunction E Y.
Local Notation gP := (whitney_extension P id partition).
Local Notation gQ := (whitney_extension Q id partition).
Local Notation tail s := (fun x : X => v s x *: (P s x-Q s x)).
Local Notation difference := (fun x : X => gP x-gQ x).
Local Notation nearby x := (partition_overlap_neighborhood Phi x).
Local Notation centres x := (whitney_overlap_fset A S x).

Lemma whitney_12_extension_difference_sum :
  is_finite_family_sum_on U S (fun s => tail s) difference.
Proof.
move=> x Ux F selected inactive.
have [G [chosen off_G]] := norm_locally_finite_active_family
  (norm_partition_locally_finite (partition_family_partition partition)) Ux.
pose H := (F `|` G)%fset.
have selected_H s : s \in H -> S s.
  by rewrite /H in_fsetU=> /orP[Fs|Gs]; [exact: selected | exact: chosen].
have zero_H s : S s -> s \notin H -> v s x = 0.
  by rewrite /H in_fsetU negb_or=> Ss /andP[_ off]; exact: off_G Ss off.
have vanishes (K : X -> PolynomialFunction E Y) s :
    S s -> s \notin H -> whitney_summand K id v s x = 0.
  by move=> Ss off; rewrite /whitney_summand (zero_H s Ss off) scale0r.
have difference_H : difference x = \sum_(s <- H) tail s x.
  rewrite (whitney_extension_sum_law partition Ux selected_H (vanishes P)).
  rewrite (whitney_extension_sum_law partition Ux selected_H (vanishes Q)) -sumrB.
  by apply: eq_bigr=> s _; rewrite /whitney_summand /= scalerBr.
rewrite difference_H.
apply: finite_family_sum_selection_independent selected_H selected _ inactive.
by move=> s Ss off; rewrite (zero_H s Ss off) scale0r.
Qed.

Theorem whitney_12_extension_difference_differential x i (D : X -> X -> Z i) (b : R) :
  U x -> 0 <= b ->
  (forall s y, S s -> has_norm_higher_differential N (fun j => ev j) (fun j => ZN j) setT
    (tail s) i y (D s y)) ->
  (forall s, s \in centres x -> ZN i (D s x) <= b) ->
  has_norm_higher_differential N (fun j => ev j) (fun j => ZN j) U difference i x
    (\sum_(s <- centres x) D s x) /\
  ZN i (\sum_(s <- centres x) D s x) <= (129:R)^+m*b.
Proof.
move=> Ux b0 actual bound.
have selection : forall s, s \in centres x -> S s := whitney_overlap_fset_member cover Ux.
have [in_near [sub [open_near _]]] := partition_overlap_neighborhood_laws S (whitney_family_open closed_A) Ux.
have vanish y : nearby x y -> forall s, S s -> s \notin centres x -> tail s y = 0.
  move=> near s Ss off.
  by rewrite (whitney_partition_vanishes_off_overlap closed_A cover partition Ux near Ss off) scale0r.
have differentiate := @norm_local_finite_sum_differential R E Y X N NY hN hNY
  (fun j => Z j) (fun j => ev j) (fun j => ZN j) (fun j => hZ j)
  U (nearby x) S (fun s => tail s) difference (centres x) i D
  whitney_12_extension_difference_sum selection sub open_near vanish (fun s Ss y => actual s y Ss) x in_near.
split; first exact: differentiate.
have norm_bound := @norm_local_finite_sum_differential_bound R E Y X N NY hN hNY
  (fun j => Z j) (fun j => ev j) (fun j => ZN j) (fun j => hZ j)
  U (nearby x) S (fun s => tail s) difference (centres x) i D
  whitney_12_extension_difference_sum selection sub open_near vanish (fun s Ss y => actual s y Ss)
  x _ b in_near differentiate bound.
apply: le_trans norm_bound _.
exact (@ler_wpM2r R b b0 _ _ (partition_ball_overlap_bound cover Ux)).
Qed.

End InfiniteExtensionDifference.
