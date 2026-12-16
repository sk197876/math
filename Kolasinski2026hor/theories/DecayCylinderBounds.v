(** Kolasiński, Lemma 9.7(a), (c) and (1). Orthogonal coordinates
    relate the cylinder to the concentric balls. The height bound
    confines the part carried by the weight and excludes the outer
    cylinder annulus. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  MeasureUP MeasureBasic MeasureAlmostBasic MeasureSupport CoveringFamilyUP MetricClosedBalls
  EuclideanBallVolume MeasureSplit.
From Allard Require Import AllardGrassmann AllardBesicovitchMeasures.
From Menne2010 Require Import ApproximationStatement MultilayerStatements.
From Menne2012 Require Import ProjectionPairGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCylinderBounds.
Variables (R : realType) (k l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation n := (k+l)%N.
Local Notation B t := (@metric_closed_ball R (X n) (0:X n) t).
Local Notation U t := (@metric_open_ball R (X n) (0:X n) t).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Hypothesis projections : menne_3_14_projections T p q.
Local Notation C s h := (menne_cylinder T (0:X n) s h%:E).

Local Lemma cylinder_coordinates s h z : C s h z <-> N k (p z) <= s /\ N l (q z) <= h.
Proof.
have [on_p on_q _] := menne_projection_norms projections z.
by rewrite /menne_cylinder /mkset subr0 on_p on_q lee_fin.
Qed.

Local Lemma centre_distance z : mdist (0 : X n) z = N n z.
Proof. by rewrite inner_metric_distanceE sub0r inner_normN. Qed.

Local Lemma cylinder_square_bound s h z : 0 <= s -> 0 <= h -> C s h z -> N n z ^+ 2 <= s ^+ 2 + h ^+ 2.
Proof.
move=> s0 h0 /cylinder_coordinates [pz qz].
have [_ _ exact_norm] := menne_projection_norms projections z.
rewrite exact_norm.
exact: lerD (lerXn2r 2 (inner_norm_nonnegative (IP k) _) s0 pz)
  (lerXn2r 2 (inner_norm_nonnegative (IP l) _) h0 qz).
Qed.

Theorem mk2_9_7_cylinder_neighbourhood r : 0 < r -> menne_ball_union (C r r) (2*r) `<=` U (4*r).
Proof.
move=> r0 z [x Cx near].
have sqrt_bound := cylinder_square_bound (ltW r0) (ltW r0) Cx.
have x_radius : N n x < 2*r.
  move: sqrt_bound; rewrite !expr2; nra.
rewrite /metric_open_ball /mkset centre_distance.
have compare := metric_triangle (0:X n) x z.
rewrite !centre_distance in compare.
apply: le_lt_trans compare _.
have strict := ltrD x_radius near.
have radius_sum : 2*r+2*r = 4*r by ring.
by rewrite radius_sum in strict.
Qed.

Theorem mk2_9_7_stationary_ball_cylinder s : B s `<=` C s s.
Proof.
move=> z inside; apply/cylinder_coordinates.
have [p_contract q_contract] := menne_projection_contract projections z.
have radial : N n z <= s by move: inside; rewrite /metric_closed_ball /mkset centre_distance.
exact: (conj (le_trans p_contract radial) (le_trans q_contract radial)).
Qed.

Lemma mk2_9_7_cylinder_fourfold s : 0 < s -> C s s `<=` B (4*s).
Proof.
move=> s0 z Cz.
have square_bound := cylinder_square_bound (ltW s0) (ltW s0) Cz.
rewrite /metric_closed_ball /mkset centre_distance.
move: square_bound; rewrite !expr2; nra.
Qed.

Variables (mu : set (X n) -> \bar R) (r : R).

(** The sharper cylinder inclusion used in 9.6 after (13).
    Squared normal height is at most twice the squared slope
    tolerance times the squared cylinder radius. *)
Theorem mk2_9_6_supported_cylinder_radius (s eta : R) :
  0 < s -> 0 <= eta ->
  (forall z, measure_support mu z -> N n z <= 2*s -> N l (q z) <= eta*N n z) ->
  measure_support mu `&` C s s `<=` B (Num.sqrt (1+2*eta^+2)*s).
Proof.
move=> s0 eta0 height z [supported Cz].
have first := cylinder_square_bound (ltW s0) (ltW s0) Cz.
have norm0 := inner_norm_nonnegative (IP n) z.
have rough : N n z <= 2*s by move: first; rewrite !expr2; nra.
have [pz _] := (cylinder_coordinates _ _ _).1 Cz.
have [ _ _ orthogonal_split ] := menne_projection_norms projections z.
have q_height := height z supported rough.
have hp2 := lerXn2r 2 (inner_norm_nonnegative (IP k) _) (ltW s0) pz.
have hq2 := lerXn2r 2 (inner_norm_nonnegative (IP l) _) (mulr_ge0 eta0 norm0) q_height.
rewrite exprMn in hq2.
have hq2_bound := le_trans hq2 (@ler_wpM2l R (eta^+2) (sqr_ge0 eta) _ _ first).
have norm_square := lerD hp2 hq2_bound.
have norm_factored : s^+2 + eta^+2 * (s^+2+s^+2) = (1+2*eta^+2)*s^+2 by ring.
rewrite norm_factored -orthogonal_split in norm_square.
have scale0 : 0 <= 1+2*eta^+2 by rewrite addr_ge0 ?mulr_ge0 ?sqr_ge0 ?ler0n.
pose radius := Num.sqrt (1+2*eta^+2)*s.
have radius0 : 0 <= radius by rewrite /radius mulr_ge0 ?sqrtr_ge0 ?ltW.
have squared : (N n z)^+2 <= radius^+2.
  by rewrite /radius exprMn (sqr_sqrtr scale0).
rewrite /metric_closed_ball /mkset centre_distance.
change (is_true (N n z <= radius)).
by move: squared; rewrite ler_pXn2r ?nnegrE.
Qed.

Theorem mk2_9_7_support_cylinder_control s :
  0 < s <= r ->
  (forall z, measure_support mu z -> N n z <= 2*r -> N l (q z) <= (1/4)*N n z) ->
  measure_support mu `&` C s r `<=` B (2*s).
Proof.
move=> /andP[s0 sr] height z [supported Cz].
have r0 := lt_le_trans s0 sr.
have first := cylinder_square_bound (ltW s0) (ltW r0) Cz.
have rough : N n z <= 2*r.
  have size := lerXn2r 2 (ltW s0) (ltW r0) sr.
  move: first size; rewrite !expr2; nra.
have [pz _] := (cylinder_coordinates _ _ _).1 Cz.
have [_ _ exact_norm] := menne_projection_norms projections z.
have q_size := height z supported rough.
have norm0 := inner_norm_nonnegative (IP n) z.
have proj0 := inner_norm_nonnegative (IP l) (q z).
have q4 := mulr_ge0 (ltW (divr_gt0 (@ltr01 R) (ltr0n R 4))) norm0.
have q_square := lerXn2r 2 proj0 q4 q_size.
have p_square := lerXn2r 2 (inner_norm_nonnegative (IP k) _) (ltW s0) pz.
rewrite /metric_closed_ball /mkset centre_distance.
move: exact_norm q_square p_square; rewrite !expr2; nra.
Qed.

Theorem mk2_9_7_cylinder_annulus_null (delta : R) :
  is_measure mu -> 0 < r -> 0 < delta < 1/2 ->
  (forall z, measure_support mu z -> N n z <= 2*r -> N l (q z) <= ((1-2*delta)/4)*N n z) ->
  mu (C r ((1+delta)*r) `\` C r ((1-2*delta)*r)) = 0%E.
Proof.
move=> hm r0 /andP[delta0 delta_half] height.
apply: (measure_null_subset hm _ (@allard_support_complement_null R n mu hm)).
move=> z [outer not_inner] supported; apply: not_inner.
have h0 : 0 <= (1+delta)*r by rewrite mulr_ge0 ?addr_ge0 ?ler01 ?ltW.
have h_bound : (1+delta)*r <= (3/2)*r.
  apply: (@ler_wpM2r R _ (ltW r0)).
  have three_halves : (3/2:R) = 1+1/2 by field.
  by rewrite three_halves lerD2l; exact: ltW delta_half.
have norm_square := cylinder_square_bound (ltW r0) h0 outer.
have comparison := lerXn2r 2 h0 (le_trans h0 h_bound) h_bound.
have rough : N n z <= 2*r by move: norm_square comparison; rewrite !expr2; nra.
have half_positive : 0 <= 1-2*delta.
  rewrite subr_ge0 mulrC -ler_pdivlMr ?ltr0n //; exact: ltW delta_half.
have factor0 : 0 <= (1-2*delta)/4 by rewrite divr_ge0 ?ler0n.
have scaled := @ler_wpM2l R _ factor0 _ _ rough.
have q_bound : N l (q z) <= (1-2*delta)*r.
  apply: le_trans (height z supported rough) (le_trans scaled _).
  by rewrite !mulrA; nra.
apply/cylinder_coordinates; split; last exact: q_bound.
exact: ((cylinder_coordinates _ _ _).1 outer).1.
Qed.

Theorem mk2_9_7_cylinder_mass_upper (Q : nat) s :
  is_measure mu -> (0 < Q)%N -> 0 < s ->
  (mu (B (4*s)) <= ((Q%:R+1/2)*euclidean_unit_ball_volume R k*(4*s)^+k)%:E)%E ->
  (mu (C s s) <= (2*Q%:R*euclidean_unit_ball_volume R k*(4*s)^+k)%:E)%E.
Proof.
move=> hm Q0 s0 mass_B.
apply: le_trans (measure_mono hm (mk2_9_7_cylinder_fourfold s0)) _.
apply: le_trans mass_B _; rewrite lee_fin.
have omega_nonneg := ltW (@euclidean_unit_ball_volumeE R k).2.
have power_nonneg : 0 <= (4*s)^+k by rewrite exprn_ge0 ?mulr_ge0 ?ler0n ?ltW.
have one_Q : (1:R) <= Q%:R by rewrite ler1n.
have half_Q : (1/2:R) <= Q%:R.
  apply: le_trans _ one_Q.
  by rewrite ler_pdivrMr ?ltr0n ?mul1r ?ler1n.
apply: (@ler_wpM2r R _ power_nonneg); apply: (@ler_wpM2r R _ omega_nonneg).
have twice : 2*Q%:R = Q%:R+Q%:R :> R by rewrite mulr_natl mulr2n.
by rewrite twice lerD2l.
Qed.

(** The lower bounds of (b) and (d), once 9.6(4) has been applied
    on the concentric ball. *)
Theorem mk2_9_7_cylinder_mass_lower (Q : nat) s :
  is_measure mu ->
  ((Q%:R*euclidean_unit_ball_volume R k*s^+k)%:E <= mu (B s))%E ->
  ((Q%:R*euclidean_unit_ball_volume R k*s^+k)%:E <= mu (C s s))%E.
Proof.
move=> hm lower; apply: le_trans lower _.
exact (@measure_mono R (X n) mu hm (B s) (C s s) (@mk2_9_7_stationary_ball_cylinder s)).
Qed.

(** Part (e). The cone height bound localises the weight of the
    cylinder to the ball where 9.2(8) bounds the density exception. *)
Theorem mk2_9_7_cylinder_density_exception (D : set (X n)) (s epsilon : R) :
  is_measure mu -> 0 < s <= r -> 0 < epsilon ->
  (forall z, measure_support mu z -> N n z <= 2*r -> N l (q z) <= (1/4)*N n z) ->
  (mu (B (2*s) `\` D) <= ((epsilon/2)*s^+k)%:E)%E ->
  (mu (C s r `\` D) < (epsilon*s^+k)%:E)%E.
Proof.
move=> hm /[dup] s_range /andP[s0 _] epsilon0 height bound.
have support_ball := mk2_9_7_support_cylinder_control s_range height.
have cover : (C s r `\` D) `<=` (~` measure_support mu) `|` (B (2*s) `\` D).
  move=> z [cylinder_z outside_D]; case: (pselect (measure_support mu z))=> [support_z | absent].
  - by right; split; first exact: support_ball z (conj support_z cylinder_z).
  by left.
have measure_bound := @measure_binary_cover R (X n) mu hm
  (C s r `\` D) (~` measure_support mu) (B (2*s) `\` D) cover.
rewrite (@allard_support_complement_null R n mu hm) add0e in measure_bound.
apply: le_lt_trans (le_trans measure_bound bound) _.
rewrite lte_fin ltr_pM2r ?exprn_gt0 //.
by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
Qed.

End DecayCylinderBounds.
