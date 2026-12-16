(** Isakov (1987), proof of Theorem 1, p. 281. On the compact
    set where the jets are continuous, the joint Taylor remainder
    defines a measurable exceptional set. Use increments in the
    second coordinate for the Fubini section estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  EuclideanCoordinateTopology EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanLebesgueRegularity
  TopologicalProductMaps TopologicalBorel BorelFamilyBasic BorelRegularMeasureUP ContinuousBorelPreimages
  ContinuousClosedPieceBorel CountableBorelProduct MeasureUP ProductMeasure ProductMeasureRegularity
  ProductBorelRegularity
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages PartialContinuityUP PartialContinuityTotal SymmetricMultiIndices
  SymmetricDividedMonomials ProductSections EuclideanLebesgueTranslation MetricClosedBalls
  EuclideanBallVolume MetricDensities MeasureRestriction MeasureBasic PositiveRadiusLimits
  PositiveRadiusLimitBounds ExtendedRealBounds.
From Isakov1987 Require Import ApproximateJet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactTaylorRemainder.
Variables (R : realType) (n m r : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation LM := (euclidean_lebesgue_is_measure R n).
Local Notation M := (symmetric_multi_index n).
Local Notation zero_index := ([ffun _ : 'I_n => 0%N]).
Local Notation T := (@isakov_1_taylor_polynomial R n m r).
Local Notation pairs := [the topologicalType of (X * X)%type].
Variables (K : set X) (f : M -> X -> Y).
Local Notation product_K := (K `*` K).

Definition isakov_taylor_bad_increments_for_gauge (g : R -> R) : set pairs :=
  [set z | K z.1 /\ K (z.1+z.2) /\ z.2 <> 0 /\
    g (N n z.2) < N m (f zero_index (z.1+z.2)-T f zero_index z.1 (z.1+z.2))].

Definition isakov_taylor_bad_increments (p : nat) (epsilon : R) : set pairs :=
  isakov_taylor_bad_increments_for_gauge (fun t => epsilon*t^+p).

Definition isakov_1_taylor_bad_increments := isakov_taylor_bad_increments r.

Theorem isakov_taylor_bad_increments_for_gauge_measurable (g : R -> R) :
  continuous (g : R^o -> R^o) ->
  closed K -> (forall a, partial_function_continuous_on K (partial_function_total (f a))) ->
  measure_measurable (product_measure LM LM) (isakov_taylor_bad_increments_for_gauge g).
Proof.
move=> continuous_g closed_K continuous_f.
pose S := [the topologicalType of subspace K].
pose pair_S := [the topologicalType of (S * S)%type].
have first_on : continuous (fun p : pair_S => (p.1 : X)).
  move=> p; exact: continuous_comp (@first_projection_continuous S S p) (@incl_subspace_continuous X K p.1).
have second_on : continuous (fun p : pair_S => (p.2 : X)).
  move=> p; exact: continuous_comp (@second_projection_continuous S S p) (@incl_subspace_continuous X K p.2).
have coefficient a : continuous (f a : S -> Y).
  exact: (partial_continuity_total_iff _ _).1 (continuous_f a).
have first_coeff a : continuous (fun p : pair_S => f a p.1).
  by move=> p; exact: continuous_comp (@first_projection_continuous S S p) (coefficient a p.1).
have second_coeff a : continuous (fun p : pair_S => f a p.2).
  by move=> p; exact: continuous_comp (@second_projection_continuous S S p) (coefficient a p.2).
have diff_on : continuous (fun p : pair_S => (p.2-p.1 : X)).
  by move=> p; exact: cvgB (second_on p) (first_on p).
have power_continuous j : continuous (fun t : R^o => (t^+j : R^o)).
  elim: j=> [|j ih].
  - under eq_fun do rewrite expr0; exact: cst_continuous.
  - have -> : (fun t : R^o => (t^+j.+1 : R^o)) = (fun t : R^o => t*t^+j)
      by apply: funext=> t; rewrite exprS.
    move=> t; have identity : {for t, continuous (@id R^o)} by [].
    exact: (@continuousM R R^o _ _ t identity (ih t)).
have taylor_on : continuous (fun p : pair_S => (T f zero_index p.1 p.2 : Y)).
  rewrite /isakov_1_taylor_polynomial; apply: continuous_big; first exact: add_continuous.
  move=> b _.
  have product_on : continuous (fun p : pair_S => ((\prod_i (p.2-p.1) i ^+ (val (b i))) : R^o)).
    apply: continuous_big; first exact: mul_continuous.
    move=> i _ p.
    have coordinate := continuous_comp (diff_on p) (@euclidean_coordinate_continuous R n i (p.2-p.1)).
    exact: continuous_comp coordinate (power_continuous (val (b i)) ((p.2-p.1) i)).
  move=> p; apply: cvgZ; last exact: first_coeff _ p.
  exact: cvgM (product_on p) (cvg_cst _).
pose error (z : pairs) : R^o := N m (f zero_index z.2-T f zero_index z.1 z.2)-g (N n (z.2-z.1)).
have continuous_error_on : continuous (error : pair_S -> R^o).
  move=> p.
  have remainder_on := @continuousB R Y pair_S _ _ p (second_coeff zero_index p) (taylor_on p).
  have error_on := continuous_comp remainder_on (@norm_continuous R Y _).
  have increment_on := continuous_comp (diff_on p) (@norm_continuous R X _).
  exact: cvgB error_on (continuous_comp increment_on (continuous_g _)).
have relative_error : {within product_K, continuous error}.
  by apply/continuous_subspace_prodP=> p _; exact: continuous_error_on p.
have closed_pair : closed product_K.
  change (closed ((@fst X X @^-1` K) `&` (@snd X X @^-1` K))).
  apply: closedI.
  - exact: (@preimage_closed pairs X fst K (fun x _ => @first_projection_continuous X X x) closed_K).
  - exact: (@preimage_closed pairs X snd K (fun x _ => @second_projection_continuous X X x) closed_K).
have bad_pairs : borel_set (product_K `&` error @^-1` [set t : R^o | 0 < t]).
  have continuous_error := (partial_continuity_total_iff _ _).2 relative_error.
  have borel := continuous_closed_piece_borel_preimage closed_pair continuous_error (@open_gt R 0).
  by rewrite partial_function_total_preimage in borel.
pose to_pair (p : pairs) : pairs := (p.1,p.1+p.2).
have continuous_pair : continuous to_pair.
  apply: topological_pair_continuous; first exact: first_projection_continuous.
  by move=> p; exact: cvgD (@first_projection_continuous X X p) (@second_projection_continuous X X p).
have off_zero : borel_set [set p : pairs | p.2 <> 0].
  change (borel_set (@snd X X @^-1` (~` [set (0:X)]))).
  apply: (@continuous_borel_preimage pairs X (@snd X X) (@second_projection_continuous X X)).
  apply: borel_set_complement; apply: closed_borel_set.
  exact: accessible_closed_set1 (hausdorff_accessible (@metric_hausdorff R X)) (0:X).
have -> : isakov_taylor_bad_increments_for_gauge g =
    (to_pair @^-1` (product_K `&` error @^-1` [set t : R^o | 0 < t])) `&` [set p : pairs | p.2 <> 0].
  apply/seteqP; split=> p.
  - move=> [Kx [Ky [nonzero large]]]; split; last exact: nonzero.
    split; first by split.
    by rewrite /error /to_pair /preimage /mkset /= addrAC subrr add0r subr_gt0.
  - move=> [[[Kx Ky] large] nonzero]; split=> //; split=> //; split=> //.
    by move: large; rewrite /error /to_pair /preimage /mkset /= addrAC subrr add0r subr_gt0.
have [base basis_laws] := @euclidean_countable_open_base R n.
have regular := @product_measure_borel_regular R X X _ _ LM LM base base basis_laws basis_laws
  (euclidean_lebesgue_borel_regular R n) (euclidean_lebesgue_borel_regular R n).
apply: (@borel_regular_borel_measurable R pairs (product_measure LM LM)
  (@product_measure_is_measure R X X _ _ LM LM) regular).
exact: (borel_family_binary_intersection (borel_sets_family pairs)
  (continuous_borel_preimage continuous_pair bad_pairs) off_zero).
Qed.

Theorem isakov_taylor_bad_increments_measurable (order : nat) (epsilon : R) :
  closed K -> (forall a, partial_function_continuous_on K (partial_function_total (f a))) ->
  measure_measurable (product_measure LM LM) (isakov_taylor_bad_increments order epsilon).
Proof.
apply: isakov_taylor_bad_increments_for_gauge_measurable.
have power : continuous (fun t : R^o => (t^+order : R^o)).
  elim: order=> [|j ih].
  - under eq_fun do rewrite expr0; exact: cst_continuous.
  - have -> : (fun t : R^o => (t^+j.+1 : R^o)) = (fun t : R^o => t*t^+j)
      by apply: funext=> t; rewrite exprS.
    move=> t; have identity : {for t, continuous (@id R^o)} by [].
    exact: (@continuousM R R^o _ _ t identity (ih t)).
move=> t.
exact: cvgM (cvg_cst epsilon) (power t).
Qed.

Corollary isakov_1_taylor_bad_increments_measurable (epsilon : R) :
  closed K -> (forall a, partial_function_continuous_on K (partial_function_total (f a))) ->
  measure_measurable (product_measure LM LM) (isakov_1_taylor_bad_increments epsilon).
Proof. exact: isakov_taylor_bad_increments_measurable. Qed.

Theorem isakov_bad_increments_zero_density (p : nat) (A : set X) (x : X) (epsilon : R) :
  K `<=` A -> 0 < epsilon ->
  partial_function_graph (metric_density n (measure_restrict (@euclidean_lebesgue_measure R n)
    ((A `\` [set x]) `&` [set y : X | epsilon < N m (f zero_index y-T f zero_index x y)/(N n (y-x))^+p]))) x 0%E ->
  positive_radius_upper_limit (fun s =>
    ((@euclidean_lebesgue_measure R n (product_vertical_section (isakov_taylor_bad_increments p epsilon) x `&`
      metric_closed_ball (0%R:X) s))/(euclidean_unit_ball_volume R n*s^+n)%:E)%E) = 0%E.
Proof.
move=> K_A epsilon0 /metric_density_graph [zero _].
pose L := @euclidean_lebesgue_measure R n.
pose bad := (A `\` [set x]) `&` [set y : X | epsilon < N m (f zero_index y-T f zero_index x y)/(N n (y-x))^+p].
pose U s := product_vertical_section (isakov_taylor_bad_increments p epsilon) x `&` metric_closed_ball (0%R:X) s.
pose ratio s := (L (U s)/(euclidean_unit_ball_volume R n*s^+n)%:E)%E.
have ratio_le s : 0 < s -> (ratio s <= metric_ball_density n (measure_restrict L bad) x s)%E.
  move=> s0.
  have translated : [set x+z | z in U s] `<=` bad `&` metric_closed_ball x s.
    move=> y [z inside <-].
    have [bad_z small] := inside.
    change (isakov_taylor_bad_increments p epsilon (x,z)) in bad_z.
    have [_ [Kxz [not_zero err]]] := bad_z.
    have diff : x+z-x = z by rewrite (addrC x z) addrK.
    split.
    - split; first split.
      + exact: K_A _ Kxz.
      + move=> equal; apply: not_zero; by rewrite -diff equal subrr.
      + rewrite /mkset diff ltr_pdivlMr.
        * exact: err.
        * rewrite exprn_gt0 // inner_norm_gt0; exact/eqP.
    - by move: small; rewrite /metric_closed_ball /mkset !inner_metric_distanceE opprD addrA subrr !add0r.
  rewrite /ratio /metric_ball_density /measure_restrict.
  apply: lee_wpmul2r; first by rewrite inver (gt_eqF (@metric_ball_density_denominator_positive R n s s0))
    lee_fin invr_ge0 (ltW (@metric_ball_density_denominator_positive R n s s0)).
  have comparison := @measure_mono R X L LM _ _ translated.
  rewrite /L (euclidean_lebesgue_translation x (U s)) in comparison.
  exact: comparison.
apply/le_anti/andP; split.
- rewrite -zero /upper_metric_density.
  apply: extended_real_inf_greatest=> _ [s [s0 ->]].
  apply: le_trans (positive_radius_upper_le_level ratio s0) _.
  apply: extended_real_sup_least=> _ [t [range ->]].
  apply: le_trans (ratio_le t (andP range).1) _.
  by apply: extended_real_sup_upper; exists t.
- apply: le_trans _ (positive_radius_limits_ordered ratio).
  apply: positive_radius_lower_nonnegative=> s s0.
  rewrite /ratio inver (gt_eqF (@metric_ball_density_denominator_positive R n s s0)).
  apply: mule_ge0; first exact: (@measure_nonnegative R X L LM).
  by rewrite lee_fin invr_ge0 (ltW (@metric_ball_density_denominator_positive R n s s0)).
Qed.

Corollary isakov_1_bad_increments_zero_density (A : set X) (x : X) (epsilon : R) :
  K `<=` A -> 0 < epsilon ->
  partial_function_graph (metric_density n (measure_restrict (@euclidean_lebesgue_measure R n)
    ((A `\` [set x]) `&` [set y : X | epsilon < N m (f zero_index y-T f zero_index x y)/(N n (y-x))^+r]))) x 0%E ->
  positive_radius_upper_limit (fun s =>
    ((@euclidean_lebesgue_measure R n (product_vertical_section (isakov_1_taylor_bad_increments epsilon) x `&`
      metric_closed_ball (0%R:X) s))/(euclidean_unit_ball_volume R n*s^+n)%:E)%E) = 0%E.
Proof. exact: isakov_bad_increments_zero_density. Qed.

End CompactTaylorRemainder.

Section OutsideCompactIncrements.
Variables (R : realType) (n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation LM := (euclidean_lebesgue_is_measure R n).
Local Notation pairs := [the topologicalType of (X * X)%type].
Variable K : set X.

(** In the Fubini estimate of Theorem 1 an increment is also
    exceptional when its endpoint leaves the compact set on which
    the Taylor data were selected. *)
Definition isakov_1_outside_compact_increments : set pairs :=
  (fun p : pairs => p.1+p.2) @^-1` (~` K).

Lemma isakov_1_outside_compact_increments_measurable : closed K ->
  measure_measurable (product_measure LM LM) isakov_1_outside_compact_increments.
Proof.
move=> closed_K.
have continuous_add : continuous (fun p : pairs => (p.1+p.2 : X)).
  move=> p; apply: cvgD.
  - exact: (@first_projection_continuous X X p).
  - exact: (@second_projection_continuous X X p).
have [base basis_laws] := @euclidean_countable_open_base R n.
have regular := @product_measure_borel_regular R X X _ _ LM LM base base basis_laws basis_laws
  (euclidean_lebesgue_borel_regular R n) (euclidean_lebesgue_borel_regular R n).
apply: (@borel_regular_borel_measurable R pairs (product_measure LM LM)
  (@product_measure_is_measure R X X _ _ LM LM) regular).
apply: open_borel_set.
exact: (@continuousP pairs X _).1 continuous_add _ (closed_openC closed_K).
Qed.

Lemma isakov_1_outside_compact_increments_zero_density (x : X) :
  partial_function_graph (metric_density n (measure_restrict L (~` K))) x 0%E ->
  positive_radius_upper_limit (fun s =>
    (L (product_vertical_section isakov_1_outside_compact_increments x `&`
      metric_closed_ball (0%R:X) s)/(euclidean_unit_ball_volume R n*s^+n)%:E)%E) = 0%E.
Proof.
move=> /metric_density_graph [density _].
pose A (s : R) := product_vertical_section isakov_1_outside_compact_increments x `&` metric_closed_ball (0%R:X) s.
have distance z : mdist x (x+z : X) = mdist (0%R:X) z.
  by rewrite !inner_metric_distanceE opprD addrA subrr add0r ?sub0r.
have equal s : [set x+z | z in A s] = (~` K) `&` metric_closed_ball x s.
  apply/seteqP; split=> y.
  - move=> [z [outside close] <-]; split; first exact: outside.
    by rewrite /metric_closed_ball /mkset distance.
  - move=> [outside close].
    have recover : x+(y-x) = y by rewrite addrC subrK.
    exists (y-x); last exact: recover.
    split; first by rewrite /product_vertical_section /isakov_1_outside_compact_increments /preimage /mkset /= recover.
    have same := distance (y-x); rewrite recover in same.
    by move: close; rewrite /metric_closed_ball /mkset same.
have ratio : (fun s => (L (A s)/(euclidean_unit_ball_volume R n*s^+n)%:E)%E) =
    metric_ball_density n (measure_restrict L (~` K)) x.
  apply: funext=> s.
  by rewrite /metric_ball_density /measure_restrict -equal euclidean_lebesgue_translation.
change (positive_radius_upper_limit (fun s => (L (A s)/(euclidean_unit_ball_volume R n*s^+n)%:E)%E) = 0%E).
rewrite ratio; exact: density.
Qed.

End OutsideCompactIncrements.
