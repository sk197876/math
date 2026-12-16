(** Kolasiński, Lemma 9.3. Translate each point in the
    multiple point map by the comparison height. *)
From mathcomp Require Import all_boot all_order all_algebra fingroup perm finmap boolp classical_sets
  reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  MetricClosedBalls CoveringFamilyUP RealMetricBackground NormDifferentialUP PartialFunctionUP PartialFunctionBasic
  EuclideanApproximateContext EuclideanLebesgueDimensions CenteredBallRelations LocalZeroDensity.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints ApproximateAffineUniqueness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonMultiplePointTranslation.
Variables (R : realType) (k l Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N := (inner_norm (IP l)).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Local Notation G := (@menne_matching_distance R (X l) Q).
Local Notation atoms := (@menne_qpoint_atoms (X l) Q).
Local Notation from_tuple := (@menne_qpoint_of_tuple (X l) Q).
Local Notation tuple_shift u a := ([tuple (tnth a j+u : X l) | j < Q]).

Definition mk2_9_3_translate_multiple_point (u : E l) (A : MP) : MP := from_tuple (tuple_shift u (atoms A)).
Local Notation translate := mk2_9_3_translate_multiple_point.

Lemma mk2_9_3_translate_multiple_point_tuple (u : E l) (a : Q.-tuple (X l)) :
  translate u (from_tuple a) = from_tuple (tuple_shift u a).
Proof.
rewrite /translate; apply/menne_qpoint_of_tuple_perm.
have [p same] := (menne_qpoint_of_tuple_perm _ _).1 (menne_qpoint_atomsK (from_tuple a)).
by exists p=> j; rewrite !tnth_mktuple same.
Qed.

Lemma mk2_9_3_translate_multiple_point_isometry (u : E l) (A B : MP) :
  G (translate u A) (translate u B) = G A B.
Proof.
rewrite /translate menne_matching_distanceE /menne_matching_distance.
have cost p : menne_matching_length (tuple_shift u (atoms A)) (tuple_shift u (atoms B)) p =
    menne_matching_length (atoms A) (atoms B) p.
  rewrite /menne_matching_length; congr Num.sqrt; apply: eq_bigr=> j _.
  by rewrite !tnth_mktuple !inner_metric_distanceE opprD addrACA subrr addr0.
apply/eqP; rewrite eq_le; apply/andP; split.
- apply: le_trans (menne_tuple_distance_le _ _ (menne_optimal_matching (atoms A) (atoms B))) _.
  by rewrite cost.
rewrite /menne_tuple_distance [in leRHS]cost.
exact: menne_tuple_distance_le.
Qed.

Lemma mk2_9_3_translate_multiple_point_displacement (u v : E l) (A : MP) :
  G (translate u A) (translate v A) <= Num.sqrt (Q%:R)*N (u-v).
Proof.
rewrite /translate menne_matching_distanceE.
pose identity : 'S_Q := 1%g.
apply: le_trans (menne_tuple_distance_le _ _ identity) _.
rewrite /menne_matching_length.
have -> : \sum_j (mdist (tnth (tuple_shift u (atoms A)) j) (tnth (tuple_shift v (atoms A)) (identity j)))^+2 =
    Q%:R*(N (u-v))^+2.
  transitivity (\sum_(j < Q) (N (u-v))^+2).
  - apply: eq_bigr=> j _.
    by rewrite /identity perm1 !tnth_mktuple inner_metric_distanceE opprD addrACA subrr add0r.
  by rewrite sumr_const card_ord mulr_natl.
by rewrite sqrtrM ?ler0n // sqrtr_sqr ger0_norm ?inner_norm_nonnegative.
Qed.

Lemma mk2_9_3_translate_multiple_point_affine (u : E l) (D : Hom (E k) (E l))
    (b : 'I_Q -> E l) (F : 'I_Q -> Hom (E k) (E l)) (x : E k) :
  translate (u+D x) (menne_affine_multiple_point b F x) =
  menne_affine_multiple_point (fun j => b j+u) (fun j => F j+D) x.
Proof.
rewrite /menne_affine_multiple_point mk2_9_3_translate_multiple_point_tuple.
congr (from_tuple _); apply: eq_from_tnth=> j.
by rewrite !tnth_mktuple hom_addE addrACA.
Qed.

Theorem mk2_9_3_translated_affine_model (A : set (X k)) (f : X k -> MP)
    (W : set (E k)) (v : E k -> E l) (a : E k) (Dv : Hom (E k) (E l))
    (b : 'I_Q -> E l) (F : 'I_Q -> Hom (E k) (E l)) :
  A `<=` W -> has_norm_differential (inner_norm (IP k)) N W v a Dv ->
  menne_approximate_affine_model A f a (menne_affine_multiple_point b F) ->
  menne_approximate_affine_model A (fun x => translate (-v x) (f x)) a
    (menne_affine_multiple_point (fun j => b j-v a) (fun j => F j-Dv)).
Proof.
move=> included diff affine.
split; first exact affine.1.
move=> U U0.
have [e e0 ball_U] := (metricType_numDomainType.nbhs_mdistP (0:real_line_metric R) U).1 U0.
pose rootQ := Num.sqrt (Q%:R : R).
pose e' := e/(2*(rootQ+1)).
have q0 : 0 <= rootQ := sqrtr_ge0 _.
have sum0 : 0 < rootQ+1 by lra.
have denom0 : 0 < 2*(rootQ+1) := mulr_gt0 (ltr0n R 2) sum0.
have e'0 : 0 < e' := divr_gt0 e0 denom0.
have [d [d0 remainder]] := norm_differential_remainder diff e'0.
have old := menne_affine_model_good_density affine (divr_gt0 e0 (ltr0n R 2)).
pose B := @metric_open_ball R (X k) a d.
have Ba : B a by rewrite /B /metric_open_ball /mkset mdistxx.
refine (@local_zero_density_mono R (X k) (@euclidean_lebesgue_measure R k)
  (@centered_closed_ball_relation R (X k)) _ _ B a (euclidean_approximate_context R k)
  (@metric_open_ball_open R (X k) a d) Ba _ old).
move=> x Bx missing [Ax [xa close_f]].
apply: missing.
pose w := x-a.
have sum_x : a+w = x by rewrite /w addrC subrK.
have w0 : 0 < inner_norm (IP k) w.
  by rewrite /w inner_norm_gt0 subr_eq0.
have near_w : inner_norm (IP k) w < d.
  by move: Bx; rewrite /B /metric_open_ball /mkset inner_metric_distanceE -opprB inner_normN.
have close_v := remainder w (ltac:(by rewrite sum_x; exact: included x Ax)) near_w.
rewrite sum_x in close_v.
have model_eq : menne_affine_multiple_point (fun j => b j-v a) (fun j => F j-Dv) w =
    translate (-(v a+Dv w)) (menne_affine_multiple_point b F w).
  have centre : -(v a+Dv w) = (-v a)+(-Dv) w.
    by rewrite opprD -[(-Dv)]sub0r (linB (hom_eval_linear _)) hom_zeroE sub0r.
  by rewrite centre mk2_9_3_translate_multiple_point_affine.
have G_bound : G (translate (-v x) (f x))
    (menne_affine_multiple_point (fun j => b j-v a) (fun j => F j-Dv) w) < e*inner_norm (IP k) w.
  rewrite model_eq.
  pose P := menne_affine_multiple_point b F w.
  have tri := menne_matching_distance_triangle (translate (-v x) (f x)) (translate (-v x) P)
    (translate (-(v a+Dv w)) P).
  rewrite mk2_9_3_translate_multiple_point_isometry in tri.
  have gap := mk2_9_3_translate_multiple_point_displacement (-v x) (-(v a+Dv w)) P.
  have difference : -v x - -(v a+Dv w) = -(v x-v a-Dv w).
    by rewrite opprK !opprB (addrA (-v x) (v a) (Dv w)) [(-v x+v a)]addrC [v a-v x+Dv w]addrC.
  rewrite difference inner_normN in gap.
  apply: le_lt_trans (le_trans tri (lerD (lexx _) gap)) _.
  apply: lt_le_trans (ltr_leD close_f (ler_wpM2l q0 close_v)) _.
  have numeric : rootQ*e' <= e/2.
    have factor : rootQ*e' = (e/2*rootQ)/(rootQ+1) by rewrite /e' invfM; ring.
    rewrite factor ler_pdivrMr //.
    by rewrite mulrDr mulr1 lerDl; exact: ltW (divr_gt0 e0 (ltr0n R 2)).
  have reorganise : e/2*inner_norm (IP k) w+rootQ*(e'*inner_norm (IP k) w) =
      (e/2+rootQ*e')*inner_norm (IP k) w by ring.
  have half : e/2+e/2 = e.
    have twice : e+e=e*2 by rewrite mulr_natr mulr2n.
    rewrite -mulrDl twice -mulrA.
    by rewrite mulfV ?(lt0r_neq0 (ltr0n R 2)) // mulr1.
  have size : e/2+rootQ*e' <= e by have bound := lerD (lexx (e/2)) numeric; rewrite half in bound.
  rewrite reorganise.
  exact: (ler_wpM2r (ltW w0) size).
pose value := G (translate (-v x) (f x))
    (menne_affine_multiple_point (fun j => b j-v a) (fun j => F j-Dv) w) / inner_norm (IP k) w.
exists (value : real_line_metric R); split; first exact (conj (conj Ax xa) erefl).
apply: ball_U.
change (is_true (`|(0:R)-value| < e)).
rewrite sub0r normrN.
have value0 : 0 <= value by rewrite /value divr_ge0 ?menne_tuple_distance_ge0 ?ltW.
by rewrite (ger0_norm value0) /value ltr_pdivrMr.
Qed.

End ComparisonMultiplePointTranslation.
