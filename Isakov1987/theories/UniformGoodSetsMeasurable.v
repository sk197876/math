(** Isakov (1987), proof of Theorem 1, pp. 281–282.
    Fubini makes the small-radius exceptional-set condition
    measurable. The radius is quantified over a countable
    dense set as in Federer 3.1.3, which gives the same condition
    for every radius. Translate sections to increments about zero. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanBallVolume ProductMeasure ProductSections
  MetricClosedBalls EuclideanSectionMassMeasurable MeasureUP MeasureBasic MeasureFiniteClosure
  MetricDensities PositiveRadiusLimits PositiveRadiusFiniteApproximation.
From Isakov1987 Require Import UniformGoodSets.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UniformGoodSetsMeasurable.
Variables (R : realType) (n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation LM := (euclidean_lebesgue_is_measure R n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation B r := (@metric_closed_ball R X (0 : X) r).
Variables (K : set X) (S : set (X * X)).
Local Notation section x := (product_vertical_section S x).
Local Notation ratio x r := ((L (section x `&` B r))/(omega*r^+n)%:E)%E.

Definition isakov_1_uniform_radius_set (c : R) (j : nat) : set X :=
  K `&` [set x | forall r : R, 0 < r -> r < (j.+1%:R)^-1 ->
    (L (section x `&` B r) <= (c*omega*r^+n)%:E)%E].
Local Notation P := isakov_1_uniform_radius_set.

Theorem isakov_1_uniform_radius_set_measurable c j :
  measure_measurable L K -> measure_measurable (product_measure LM LM) S ->
  measure_measurable L (P c j).
Proof.
move=> measured_K measured_S.
apply: (@measure_measurable_intersection R X L LM _ _ measured_K).
exact: (@euclidean_small_section_mass_measurable R n n S c (j.+1%:R)^-1 measured_S).
Qed.

Lemma isakov_1_uniform_radius_set_increasing c i j :
  (i <= j)%N -> P c i `<=` P c j.
Proof.
move=> ij x [Kx bound]; split=> // r r0 rj.
have ci : 0 < (i.+1%:R : R) by rewrite ltr0n.
have cj : 0 < (j.+1%:R : R) by rewrite ltr0n.
have inverse_le : (j.+1%:R : R)^-1 <= (i.+1%:R)^-1.
  by rewrite (@lef_pV2 R _ _ cj ci) ler_nat.
exact: bound r r0 (lt_le_trans rj inverse_le).
Qed.

Theorem isakov_1_uniform_radius_set_exhausts c :
  0 < c -> (forall x, K x -> positive_radius_upper_limit (fun r => ratio x r) = 0%E) ->
  \bigcup_j P c j = K.
Proof.
move=> c0 density; apply/seteqP; split=> x; first by move=> [j _ [Kx _]].
move=> Kx.
have upper : (positive_radius_upper_limit (fun r => ratio x r) <= 0%:E)%E by rewrite density.
have [d [d0 good]] := @positive_radius_upper_finite_approximation R (fun r => ratio x r) 0 c upper c0.
have inv0 : 0 < d^-1 by rewrite invr_gt0.
pose j := Num.bound d^-1.
have j_large : d^-1 < (j.+1%:R : R).
  apply: lt_le_trans (archi_boundP (ltW inv0)) _.
  by rewrite ler_nat leqnSn.
have j0 : 0 < (j.+1%:R : R) by rewrite ltr0n.
have radius : (j.+1%:R : R)^-1 < d.
  by rewrite -[d]invrK (@ltf_pV2 R _ _ j0 inv0).
exists j=> //; split=> // r r0 less.
have bound := good r (andb_true_intro (conj r0 (lt_trans less radius))).
have denom := @metric_ball_density_denominator_positive R n r r0.
move: bound; rewrite add0r inver (gt_eqF denom) lee_pdivrMr //.
by rewrite -EFinM mulrA.
Qed.

End UniformGoodSetsMeasurable.

Section UniformGoodJetSelection.
Variables (R : realType) (n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation LM := (euclidean_lebesgue_is_measure R n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation B r := (@metric_closed_ball R X (0 : X) r).
Variable K : set X.
Variable S : nat -> set (X * X).
Local Notation section j x := (product_vertical_section (S j) x).

Theorem isakov_1_choose_uniform_good_jet_set (c : R) (mass_cutoff : \bar R) :
  0 < c -> measure_measurable L K -> (mass_cutoff < L K < +oo)%E ->
  (forall j, measure_measurable (product_measure LM LM) (S j)) ->
  (forall j x, K x -> positive_radius_upper_limit
    (fun r => (L (section j x `&` B r)/(omega*r^+n)%:E)%E) = 0%E) ->
  exists F : set X, exists cutoff : nat -> nat,
    [ /\ measure_measurable L F, F `<=` K, (mass_cutoff <= L F)%E,
      (forall j, (cutoff j < cutoff j.+1)%N) &
      forall j x, F x -> forall r, 0 < r -> r < ((cutoff j).+1%:R)^-1 ->
        (L (section j x `&` B r) <= (c*omega*r^+n)%:E)%E ].
Proof.
move=> c0 measured_K /andP[large finite] measured_S density.
pose P j := @isakov_1_uniform_radius_set R n K (S j) c.
have measured j i : measure_measurable L (P j i).
  exact: (@isakov_1_uniform_radius_set_measurable R n K (S j) c i measured_K (measured_S j)).
have increases j i i' : (i <= i')%N -> P j i `<=` P j i'.
  exact: (@isakov_1_uniform_radius_set_increasing R n K (S j) c i i').
have exhausts j : \bigcup_i P j i = K.
  exact: (@isakov_1_uniform_radius_set_exhausts R n K (S j) c c0 (density j)).
have [F [cutoff [measured_F F_K mass increasing_cutoff ready]]] :=
  @isakov_1_uniform_good_sets R X L K P mass_cutoff LM measured_K finite large measured increases exhausts.
exists F, cutoff; split=> // j x Fx.
exact: (ready j x Fx).2.
Qed.

End UniformGoodJetSelection.
