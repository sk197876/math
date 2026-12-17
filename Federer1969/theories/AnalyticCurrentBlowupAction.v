(** Federer (1969), 4.3.18, p. 459. The simultaneous time and
    space dilation is a linear automorphism. It preserves the
    positive-time block and acts at time zero by spatial dilation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  NormRegularity NormRegularityOperations NormOpenDomainLaws NormFiniteLinearBound NormDiffeomorphismUP
  NormDiffeomorphismComposition EuclideanOneCoordinate EuclideanBlockCoordinates
  EuclideanBlockLinearMaps EuclideanScalarCoordinateMaps AnalyticCurrentBlowupMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticCurrentBlowupAction.
Variable R : realType.
Variable n : nat.
Local Notation d := (1+n)%N.
Local Notation X := (R_n R d).
Local Notation Y := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation Full := (@setT X).
Local Notation p := (@analytic_blowup_time R n).
Local Notation q := (@analytic_blowup_space R n).
Local Notation J := (@analytic_blowup_pair R n).
Local Notation a := (@analytic_blowup_action R n).
Local Notation h := (@analytic_blowup_product R n).
Local Notation P := (hom_as_linear (@euclidean_scalar_coordinate_map R d (lshift n (@ord0 0)))).
Local Notation Q := (hom_as_linear (@euclidean_last_block_map R 1 n)).

Local Lemma blowup_action_coordinate_inj x y : p x = p y -> q x = q y -> x = y.
Proof. by move=> hp hq; rewrite -(analytic_blowup_pair_eta x) hp hq analytic_blowup_pair_eta. Qed.

Local Lemma blowup_action_first w : P w = p w.
Proof. by rewrite /analytic_blowup_time /euclidean_one_project /euclidean_block_split ffunE. Qed.

Local Lemma blowup_action_last w : Q w = q w.
Proof. by []. Qed.

(** Source for [analytic_blowup_action_composite]: composition of
    the automorphisms in Federer 4.3.18, p. 459. *)
Lemma analytic_blowup_action_composite r s w : a r (a s w) = a (r*s) w.
Proof.
apply: blowup_action_coordinate_inj.
- rewrite /a !analytic_blowup_pair_time.
  by rewrite mulrA invfM.
- by rewrite /a !analytic_blowup_pair_space scalerA.
Qed.

(** Source for [analytic_blowup_action_one]: the action of the
    scale one in Federer 4.3.18, p. 459. *)
Lemma analytic_blowup_action_one w : a 1 w = w.
Proof. by rewrite /a invr1 mul1r scale1r analytic_blowup_pair_eta. Qed.

(** Source for [analytic_blowup_action_linear]: linearity of the
    automorphism in Federer 4.3.18, p. 459. *)
Lemma analytic_blowup_action_linear r : linear (a r).
Proof.
move=> c x y; apply: blowup_action_coordinate_inj.
- change (p (J (r^-1 * p (c *: x+y)) (r *: q (c *: x+y))) = p (c *: a r x+a r y)).
  rewrite analytic_blowup_pair_time -!blowup_action_first !linearP
    !blowup_action_first /a !analytic_blowup_pair_time.
  change ((r^-1 * (c * p x + p y) : R) = c * (r^-1 * p x) + r^-1 * p y).
  by ring.
- change (q (J (r^-1 * p (c *: x+y)) (r *: q (c *: x+y))) = q (c *: a r x+a r y)).
  rewrite analytic_blowup_pair_space -!blowup_action_last !linearP
    !blowup_action_last /a !analytic_blowup_pair_space ?scalerDr ?scalerA.
  by rewrite ?[r*c]mulrC.
Qed.

Local Definition action_map r : Hom X X :=
  @HomMap R X X (a r) (introT (asboolP _) (analytic_blowup_action_linear r)).

Local Lemma action_map_bound r : norm_bounded_linear N N (action_map r).
Proof.
exact: (@norm_finite_linear_bounded R X X N N hN hN d
  (@coordinate_basis R d) (@coordinate_basisP R d) (action_map r)).
Qed.

(** Source for [analytic_blowup_action_class]: the smooth linear
    map used for pushforward in Federer 4.3.18, p. 459. *)
Lemma analytic_blowup_action_class r : norm_class_all_orders hN hN Full (a r).
Proof.
move=> k; change (norm_class hN hN Full (action_map r) k).
exact: (@norm_class_linear R X X N N hN hN Full (action_map r) k
  (fun x _ => @norm_full_domain_interior R X N x) (action_map_bound r)).
Qed.

(** Source for [analytic_blowup_action_diffeomorphism]: the
    inverse automorphism in Federer 4.3.18, p. 459 has reciprocal scale. *)
Lemma analytic_blowup_action_diffeomorphism r : 0 < r ->
  is_norm_diffeomorphism hN hN Full Full (a r) (a r^-1) 1%N.
Proof.
move=> hr; apply: (@norm_linear_diffeomorphism R X X N N hN hN
  (action_map r) (action_map r^-1) 1%N (action_map_bound r) (action_map_bound r^-1)).
- by move=> w; change (a r^-1 (a r w)=w); rewrite analytic_blowup_action_composite mulVf ?analytic_blowup_action_one ?gt_eqF.
- by move=> w; change (a r (a r^-1 w)=w); rewrite analytic_blowup_action_composite mulfV ?analytic_blowup_action_one ?gt_eqF.
Qed.

(** Source for [analytic_blowup_action_block]: the equality
    of the image with A in Federer 4.3.18, p. 459. *)
Lemma analytic_blowup_action_block (B : set Y) r : 0 < r ->
  let A := [set w | 0 < p w /\ B (h w)] in a r @` A = A.
Proof.
move=> hr A; apply/seteqP; split=> w.
- move=> [u [hP hU] <-]; split.
  + by rewrite /a analytic_blowup_pair_time mulr_gt0 ?invr_gt0.
  + by rewrite analytic_blowup_action_product.
- move=> [hP hW]; exists (a r^-1 w).
  + split; first by rewrite /a analytic_blowup_pair_time invrK mulr_gt0.
    by rewrite analytic_blowup_action_product ?invr_gt0.
  by rewrite analytic_blowup_action_composite mulfV ?analytic_blowup_action_one ?gt_eqF.
Qed.
End AnalyticCurrentBlowupAction.
