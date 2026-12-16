(** Menne (2010), proof of 3.1, p. 379.
    Compact rectangle masses and the local
    singleton density formula suffice to prove
    concentration on the positive natural layers. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MeasureUP MeasureBasic RadonMeasureUP RadonCompactRestriction MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MetricDensities PartialFunctionUP
  EuclideanClosedBallCompact MetricClosedBalls IsotropyGroupTopology.
From Menne2010 Require Import FlatLayerRectangleDensity TransverseAtomicSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerCompactConcentration.
Variables (R : realType) (k l : nat).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (P (k+l))).
Local Notation F n := (real_norm_metric_space (inner_norm_real_norm (P n))).
Local Notation Y := (inner_metric_space (P l)).
Local Notation L := (@euclidean_lebesgue_measure R k).
Variables (mu : set X -> \bar R) (nu : set (F l) -> \bar R).
Variables (p : X -> F k) (q : X -> F l).
Hypotheses (measure_mu : is_measure mu) (measure_nu : is_measure nu) (radon_nu : is_radon_measure nu).
Local Notation natural_atoms := [set y : F l | exists i : nat, (0 < i)%N /\ nu [set y] = (i%:R)%:E].
Local Notation natural_density := [set z : X | exists i : nat, (0 < i)%N /\
  partial_function_graph (metric_density k mu) z (i%:R)%:E].

Theorem menne_flat_layer_compact_concentration (C : set (F k)) (D : set (F l)) :
  compact D -> (0 < L C)%E ->
  (forall z, C (p z) -> D (q z) -> partial_function_graph (metric_density k mu) z (nu [set q z])) ->
  (forall B, compact B -> B `<=` D -> mu ((p @^-1` C) `&` (q @^-1` B)) = (L C*nu B)%E) ->
  measure_almost_everywhere mu natural_density ->
  nu (D `\` natural_atoms) = 0%E.
Proof.
move=> compact_D positive_C densities rectangles ae_density.
have radon_Y : @is_radon_measure R Y nu := (menne_flat_layer_radon_coordinates measure_nu).2 radon_nu.
have compact_DY : @compact Y D.
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R l)) compact_D.
  by rewrite image_id in h.
pose good := D `&` natural_atoms.
have finite_good : finite_set good.
  apply: sub_finite_set (menne_transverse_atoms_locally_finite measure_nu radon_Y compact_DY).
  move=> y [hy [i [i0 mass_i]]]; split; first exact: hy.
  change (((((1%N)%:R : R))%:E <= nu [set y])%E).
  by rewrite mass_i lee_fin ler_nat.
have closed_good : closed good :=
  compact_closed (@metric_hausdorff R (F l)) (finite_compact finite_good).
pose nuD := measure_restrict nu D.
have measure_nuD := measure_restrict_is_measure measure_nu D.
have radon_nuD := radon_measure_compact_restriction measure_nu radon_nu compact_D.
have same : D `&` (~` good) = D `\` natural_atoms.
  apply/seteqP; split=> y [hy outside]; split=> //.
  - by move=> hn; apply: outside; split.
  - by move=> [_ h]; apply: outside.
change (nu (D `\` natural_atoms) = 0%E).
rewrite -same -[LHS]/(nuD (~` good)).
apply/le_anti/andP; split; last exact: (@measure_nonnegative R (F l) nuD measure_nuD (~` good)).
apply: (radon_inner_least radon_nuD (closed_openC closed_good)).
move=> F0 compact_F0 F0_good.
pose B := D `&` F0.
have B_D : B `<=` D by move=> y [hy _].
have compact_B : compact B.
  exact: (subclosed_compact (closedI (compact_closed (@metric_hausdorff R (F l)) compact_D)
    (compact_closed (@metric_hausdorff R (F l)) compact_F0)) compact_D B_D).
have null_rectangle : mu ((p @^-1` C) `&` (q @^-1` B)) = 0%E.
  apply: (@measure_null_subset R X mu measure_mu _ (~` natural_density) _ ae_density).
  move=> z [pc [qd qf]] [i [i0 at_i]].
  have at_atom := densities z pc qd.
  have mass_i := partial_function_single_valued at_atom at_i.
  apply: (F0_good _ qf); split; first exact: qd.
  by exists i; split.
have eq_mass := rectangles B compact_B B_D.
rewrite null_rectangle in eq_mass.
change (nu B <= 0)%E.
rewrite leNgt; apply/negP=> positive_B.
by have h := mule_gt0 positive_C positive_B; move: h; rewrite -eq_mass ltxx.
Qed.

Theorem menne_flat_layer_open_concentration (C : set (F k)) (U : set (F l)) :
  open U -> (0 < L C)%E ->
  (forall z, C (p z) -> U (q z) -> partial_function_graph (metric_density k mu) z (nu [set q z])) ->
  (forall D, compact D -> D `<=` U -> mu ((p @^-1` C) `&` (q @^-1` D)) = (L C*nu D)%E) ->
  measure_almost_everywhere mu natural_density ->
  closed natural_atoms /\ nu (U `\` natural_atoms) = 0%E.
Proof.
move=> open_U positive_C densities rectangles ae_density.
have radon_Y : @is_radon_measure R Y nu := (menne_flat_layer_radon_coordinates measure_nu).2 radon_nu.
have natural_imp_large y : natural_atoms y -> (1 <= nu [set y])%E.
  move=> [i [i0 mass_i]].
  change (((((1%N)%:R : R))%:E <= nu [set y])%E).
  by rewrite mass_i lee_fin ler_nat.
have closed_atoms : closed natural_atoms.
  rewrite -[natural_atoms]setCK; apply: open_closedC.
  rewrite openE=> y outside.
  pose CY := @metric_closed_ball R Y y 1.
  pose K := CY `&` natural_atoms.
  have finite_K : finite_set K.
    apply: sub_finite_set (menne_transverse_atoms_locally_finite measure_nu radon_Y
      (@euclidean_closed_metric_ball_compact R l y 1)).
    by move=> z [hz atom_z]; split; [exact: hz | exact: natural_imp_large].
  have closed_K : @closed (F l) K :=
    compact_closed (@metric_hausdorff R (F l)) (finite_compact finite_K).
  pose W := [set z : F l | mdist y z < 1] `\` K.
  have open_W : open W := openI (@metric_open_ball_open R (F l) y 1) (closed_openC closed_K).
  have y_W : W y.
    split; first by rewrite /= mdistxx ltr01.
    by move=> [_ atom_y]; apply: outside.
  apply: (filterS _ (open_nbhs_nbhs (conj open_W y_W)))=> z [hz hk] atom_z.
  apply: hk; split; last exact: atom_z.
  exact: ltW hz.
split; first exact: closed_atoms.
pose bad := U `\` natural_atoms.
have open_bad : open bad := openI open_U (closed_openC closed_atoms).
apply/le_anti/andP; split; last exact: (@measure_nonnegative R (F l) nu measure_nu bad).
apply: (radon_inner_least radon_nu open_bad)=> D compact_D D_bad.
have D_U : D `<=` U by move=> y hy; exact: (D_bad y hy).1.
have concentrated := @menne_flat_layer_compact_concentration C D compact_D positive_C
  (fun z hz hq => densities z hz (D_U _ hq))
  (fun B compact_B B_D => rectangles B compact_B (subset_trans B_D D_U)) ae_density.
have inside : D `<=` D `\` natural_atoms by move=> y hy; split; [exact: hy | exact: (D_bad y hy).2].
have h := @measure_mono R (F l) nu measure_nu D (D `\` natural_atoms) inside.
by rewrite concentrated in h.
Qed.

End FlatLayerCompactConcentration.
