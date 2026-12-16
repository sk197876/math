(** Isakov (1987), proof of Theorem 1, pp. 282–283. Translate
    the exceptional increment sets to the two original balls.
    On the remaining lens both Taylor errors are small, so
    Lemma 1 controls every normalised polynomial coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  RealNormUP HilbertFormCompactness
  EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanClosedBallVolume EuclideanBallVolume
  EuclideanLebesgueTranslation EuclideanCoordinateMetric SymmetricMultiIndices ProductSections MetricClosedBalls CoveringFamilyUP.
From Isakov1987 Require Import ApproximateJet CompactTaylorRemainder UniformTaylorGoodSet
  PolynomialSampling TwoCentreCoefficientBound TwoCentreNormalisation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UniformTaylorComparison.
Variables (R : realType) (n m r : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation M := (symmetric_multi_index n).
Local Notation zero_index := ([ffun _ : 'I_n => 0%N]).
Local Notation B a u := (@metric_open_ball R X a u).
Local Notation K a u := (@metric_closed_ball R X a u).
Local Notation degree_indices := (@isakov_lemma_1_degree_indices n r).
Local Notation count := (#|degree_indices|).
Local Notation value := (@isakov_lemma_1_polynomial_value R n r).
Local Notation normalise := (@isakov_1_normalise R n).
Local Notation epsilon j := ((j.+1%:R:R)^-1).
Variables (C : set X) (f : M -> X -> Y).
Local Notation S j := (@isakov_1_exceptional_taylor_increments R n m r C f j).
Local Notation T := (@isakov_1_taylor_polynomial R n m r f zero_index).

Definition isakov_translated_increment_exception (S' : set (X * X)) (a : X) (t : R) : set X :=
  [set z | S' (a,z-a) /\ K a t z].

Lemma isakov_translated_increment_exception_mass (S' : set (X * X)) (a : X) (t : R) :
  L (isakov_translated_increment_exception S' a t) = L (product_vertical_section S' a `&` K (0:X) t).
Proof.
have translated : isakov_translated_increment_exception S' a t = (fun z : X => (a+z : X)) @`
    (product_vertical_section S' a `&` K (0:X) t).
  apply/seteqP; split=> z.
  - move=> [bad close]; exists (z-a); last by rewrite addrC subrK.
    split; first exact: bad.
    change (is_true (mdist (0:X) (z-a) <= t)).
    rewrite (metric_sym (0:X) (z-a)) inner_metric_distanceE subr0.
    by move: close; rewrite /metric_closed_ball /mkset /= (metric_sym a z) inner_metric_distanceE.
  - move=> [u [bad close] <-]; split.
    + by rewrite (addrC a u) addrK.
    + by move: close; rewrite /metric_closed_ball /mkset /= !inner_metric_distanceE opprD addrA subrr !add0r.
by rewrite translated euclidean_lebesgue_translation.
Qed.

Definition isakov_1_translated_exception (j : nat) (a : X) (t : R) : set X :=
  isakov_translated_increment_exception (S j) a t.
Local Notation E j a t := (isakov_1_translated_exception j a t).

Lemma isakov_1_translated_exception_mass j (a : X) (t : R) :
  L (E j a t) = L (product_vertical_section (S j) a `&` K (0:X) t).
Proof. exact: isakov_translated_increment_exception_mass. Qed.

Lemma isakov_1_taylor_error_off_exception j (a z : X) (t : R) :
  C a -> a <> z -> B a t z -> ~ E j a t z ->
  N m (f zero_index z-T a z) <= epsilon j*(N n (z-a))^+r.
Proof.
move=> Ca different near not_exception.
have not_bad : ~ S j (a,z-a) by move=> bad; apply: not_exception; split=> //; exact: ltW near.
have Cz : C z.
  apply: contrapT=> outside; apply: not_bad; right.
  by rewrite /isakov_1_outside_compact_increments /preimage /mkset /= addrC subrK.
rewrite leNgt; apply/negP=> error; apply: not_bad; left.
rewrite /isakov_1_taylor_bad_increments /isakov_taylor_bad_increments /isakov_taylor_bad_increments_for_gauge /mkset /= (addrC a (z-a)) subrK.
split=> //; split=> //; split=> //.
by move/eqP; rewrite subr_eq0=> /eqP equal; exact: different (esym equal).
Qed.

Theorem isakov_uniform_lens_comparison_coefficients (p : nat) :
  exists q A : R, 0 < q /\ 0 < A /\
    forall (x y : X) (eta b : R) (S' : set (X * X)) (c : 'I_m -> R_n R count),
      let d := N n (y-x) in
      0 < d -> 0 <= eta -> 0 <= b -> 2*eta*(2:R)^+n < q ->
      (L (product_vertical_section S' x `&` K (0%R:X) d) <= (eta*omega*d^+n)%:E)%E ->
      (L (product_vertical_section S' y `&` K (0%R:X) d) <= (eta*omega*d^+n)%:E)%E ->
      (forall z, B x d z -> B y d z -> ~ isakov_translated_increment_exception S' x d z ->
        N m (f zero_index z-T x z) <= b*(N n (z-x))^+p) ->
      (forall z, B x d z -> B y d z -> ~ isakov_translated_increment_exception S' y d z ->
        N m (f zero_index z-T y z) <= b*(N n (z-y))^+p) ->
      (forall i z, value (c i) (normalise x y z) = (T x z-T y z) i) ->
      forall i j, `|c i j| <= A*(2*b*d^+p).
Proof.
have [q [A [q0 [A0 bound]]]] := @isakov_1_two_centre_coefficient_bound R n r.
exists q, A; split=> //; split=> // x y eta b S' c d d0 eta0 b0 gamma mass_x mass_y good_x good_y evaluation i j.
pose E' a := isakov_translated_increment_exception S' a d.
have volume a : L (B a d) = (omega*d^+n)%:E.
  have -> : B a d = [set z : X | `|z-a| < d].
    by apply/seteqP; split=> z; rewrite /metric_open_ball /mkset /= metric_sym inner_metric_distanceE inner_norm_topologyE.
  by rewrite euclidean_ball_measure.
have mass a : (L (product_vertical_section S' a `&` K (0%R:X) d) <= (eta*omega*d^+n)%:E)%E ->
    (L (E' a) <= eta%:E * L (B a d))%E.
  by rewrite /E' isakov_translated_increment_exception_mass volume -EFinM mulrA.
have error0 : 0 <= 2*b*d^+p := mulr_ge0 (mulr_ge0 (ler0n R 2) b0) (exprn_ge0 _ (ltW d0)).
apply: (bound x y (E' x) (E' y) (c i) eta _ d0 eta0 error0 gamma (mass x mass_x) (mass y mass_y)).
move=> z [[near_x near_y] outside].
have error_x := good_x z near_x near_y (fun bad => outside (or_introl bad)).
have error_y := good_y z near_x near_y (fun bad => outside (or_intror bad)).
have powers a : B a d z -> (N n (z-a))^+p <= d^+p.
  move=> close.
  have size : N n (z-a) <= d.
    by move: close; rewrite /metric_open_ball /mkset (metric_sym a z) inner_metric_distanceE; exact: ltW.
  by apply: lerXn2r; rewrite ?nnegrE ?inner_norm_nonnegative ?(ltW d0).
rewrite evaluation.
apply: le_trans (@euclidean_coordinate_norm_bound R m i (T x z-T y z)) _.
have difference : T x z-T y z = -(f zero_index z-T x z)+(f zero_index z-T y z).
  by rewrite opprB [f zero_index z-T y z]addrC addrACA addNr addr0.
rewrite difference.
apply: le_trans (real_seminorm_triangle (inner_norm_real_norm (@euclidean_inner_productP R m)).1 _ _) _.
rewrite inner_normN.
have a_le := le_trans error_x (@ler_wpM2l R b b0 _ _ (powers x near_x)).
have b_le := le_trans error_y (@ler_wpM2l R b b0 _ _ (powers y near_y)).
apply: le_trans (lerD a_le b_le) _.
have -> : b * d^+p + b * d^+p = 2 * b * d^+p by ring.
exact: lexx.
Qed.

Theorem isakov_1_uniform_comparison_coefficients :
  exists q A : R, 0 < q /\ 0 < A /\
    forall (x y : X) (j : nat) (eta : R) (c : 'I_m -> R_n R count),
      let d := N n (y-x) in
      C x -> C y -> 0 < d -> 0 <= eta -> 2*eta*(2:R)^+n < q ->
      (L (product_vertical_section (S j) x `&` K (0%R:X) d) <= (eta*omega*d^+n)%:E)%E ->
      (L (product_vertical_section (S j) y `&` K (0%R:X) d) <= (eta*omega*d^+n)%:E)%E ->
      (forall i z, value (c i) (normalise x y z) = (T x z-T y z) i) ->
      forall i p, `|c i p| <= A*(2*epsilon j*d^+r).
Proof.
have [q [A [q0 [A0 compare]]]] := isakov_uniform_lens_comparison_coefficients r.
exists q, A; split=> //; split=> // x y j eta c d Cx Cy d0 eta0 gamma mass_x mass_y evaluation.
have eps0 : 0 <= epsilon j by rewrite invr_ge0 ler0n.
have xy_dist : mdist y x = d by rewrite inner_metric_distanceE.
have yx_dist : mdist x y = d by rewrite metric_sym xy_dist.
apply: (compare x y eta (epsilon j) (S j) c d0 eta0 eps0 gamma mass_x mass_y _ _ evaluation).
- move=> z near_x near_y outside.
  have x_ne_z : x <> z by move=> equal; subst z; move: near_y; rewrite /metric_open_ball /mkset xy_dist ltxx.
  exact: (@isakov_1_taylor_error_off_exception j x z d Cx x_ne_z near_x outside).
- move=> z near_x near_y outside.
  have y_ne_z : y <> z by move=> equal; subst z; move: near_x; rewrite /metric_open_ball /mkset yx_dist ltxx.
  exact: (@isakov_1_taylor_error_off_exception j y z d Cy y_ne_z near_y outside).
Qed.

End UniformTaylorComparison.
