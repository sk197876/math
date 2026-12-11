(** Allard (1972), proof of 5.2(2), p. 447. A
    finite-mass varifold on an open subset extends
    by zero to the ambient bundle. This is the image
    under the inclusion used in the proof. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions cardinality reals ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MeasureUP MeasureBasic MeasurePushforward MeasureRestriction
  MeasureContinuityBelow StieltjesContinuityPoints PushforwardMeasurableSets RadonBorelRegularity
  BorelRegularMeasureUP TopologicalBorel BorelFamilyBasic BorelFunctionUP BorelFunctionBasic ContinuousBorelPreimages.
From Allard Require Import AllardGrassmann AllardVarifolds AllardMeasures AllardRadonMeasures
  AllardLocalVarifolds AllardLocalVarifoldOpenRestriction AllardLocalLimitStationary.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.

Section LocalFiniteAmbient.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variables (V : set L -> \bar R).
Local Notation ambient := (@allard_local_to_ambient R n k U V).

Theorem allard_finite_local_to_ambient_varifold :
  open U -> allard_local_varifold V -> (V setT < +oo)%E -> is_varifold ambient.
Proof.
move=> open_U is_V finite_V.
have measure_amb := measure_pushforward_is_measure inc is_V.1.
have borel_amb (D : set GB) : borel_set D -> measure_measurable ambient D.
  move=> borel_D; apply: pushforward_measurable_from_preimage.
  apply: (@borel_regular_borel_measurable R L V is_V.1 (radon_borel_regular is_V.1 is_V.2)).
  exact: (continuous_borel_preimage (@metric_subset_inclusion_continuous R GB (pi @^-1` U)) borel_D).
have regular_amb : is_borel_regular_measure ambient.
  constructor; first by move=> G open_G; apply: borel_amb; exact: open_borel_set.
  move=> A.
  have [K [O [compact_K open_O O_mono covers]]] := @open_set_compact_exhaustion R n U open_U.
  pose B j := pi @^-1` K j.
  pose cut j := allard_local_base_cut V (K j).
  have cut_V j := allard_local_base_cut_varifold is_V (compact_K j).1 (compact_K j).2.
  have hull j : exists H, A `<=` H /\ borel_set H /\ cut j A = cut j H.
    by apply: borel_regular_cover; exact: radon_borel_regular (varifold_measure (cut_V j)) (varifold_radon (cut_V j)).
  have [H hull_H] := choice hull.
  pose D j := \bigcap_(l in [set l | (j <= l)%N]) (B l `&` H l).
  have borel_D j : borel_set (D j).
    apply: borel_set_countable_intersection; first exact: countableP.
      by exists j; rewrite /= leqnn.
    move=> l _; apply: (borel_family_binary_intersection (borel_sets_family GB)); last exact: (hull_H l).2.1.
    apply: (continuous_borel_preimage (@grassmann_bundle_point_continuous R n k)).
    exact: (closed_borel_set (compact_closed (@metric_hausdorff R X) (compact_K l).1)).
  have D_mono i j : (i <= j)%N -> D i `<=` D j.
    by move=> ij z hz l jl; apply: hz; rewrite /= (leq_trans ij jl).
  have D_bound j : (ambient (D j) <= ambient A)%E.
    have D_H : D j `<=` B j `&` H j by move=> z hz; apply: hz; rewrite /= leqnn.
    apply: le_trans (measure_mono measure_amb D_H) _.
    change (cut j (H j) <= ambient A)%E.
    rewrite -(hull_H j).2.2.
    exact: (@measure_mono R GB ambient measure_amb (B j `&` A) A (@subIsetr GB (B j) A)).
  have cover : A `<=` (~` (pi @^-1` U)) `|` \bigcup_j D j.
    move=> z Az; case: (pselect (U z.1))=> [Uz|]; last by left.
    have [j _ Oj] := covers _ Uz; right; exists j=> // l jl.
    split; last exact: (hull_H l).1 _ Az.
    exact: (open_O l).2 _ (O_mono _ _ jl _ Oj).
  exists ((~` (pi @^-1` U)) `|` \bigcup_j D j); split=> //; split.
  - apply: (borel_family_binary_union (borel_sets_family GB)).
      exact: (borel_set_complement (open_borel_set ((continuousP pi).1
        (@grassmann_bundle_point_continuous R n k) U open_U))).
    by apply: borel_set_countable_union; [exact: countableP | move=> j _; exact: borel_D].
  - apply/eqP; rewrite eq_le (measure_mono measure_amb cover) /=.
    apply: le_trans (@measure_union_le R GB ambient (~` (pi @^-1` U)) (\bigcup_j D j) measure_amb) _.
    have null : ambient (~` (pi @^-1` U)) = 0%E.
      change (V (inc @^-1` (~` (pi @^-1` U))) = 0%E).
      have -> : inc @^-1` (~` (pi @^-1` U)) = set0.
        by apply/seteqP; split=> z // hz; exfalso; exact: hz (set_valP z).
      exact: measure_empty is_V.1.
    rewrite null add0e.
    have increases := @measure_continuity_below R GB ambient measure_amb D
      (fun j => borel_amb (D j) (borel_D j)) D_mono.
    exact: (@extended_increases_to_le_bound R (fun j => ambient (D j)) _ _ increases D_bound).
have radon_amb : is_allard_radon_measure ambient.
  constructor; first exact: allard_2_6_1_backward measure_amb regular_amb.
  move=> C _; apply: le_lt_trans (measure_mono measure_amb (subsetT C)) _.
  by rewrite /allard_local_to_ambient /measure_pushforward !preimage_setT.
have [D [countable_D dense_D]] := @grassmann_bundle_separable R n k.
have [_ radon] := @allard_2_6_2_allard_to_federer R GB D ambient countable_D
  dense_D (@grassmann_bundle_locally_compact R n k) radon_amb.
by split.
Qed.

End LocalFiniteAmbient.
