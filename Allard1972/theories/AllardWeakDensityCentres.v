(** Allard (1972), proof of 5.4, p. 450. The support
    of the restricted weight in 2.7(2) supplies nearby
    centres in the density stratum and the variation
    ratio set. The centres retain the variation bound
    for the original weight. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic MeasureRestriction
  MeasureRestrictionSupport MeasureSupport MeasureSupportLaws MetricSetSeparationInfimum
  ExtendedRealBounds ExtendedRealBoundsUP.
From Allard Require Import AllardBesicovitchMeasures AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakDensityCentres.
Variables (R : realType) (n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation B := (@metric_closed_ball R X).
Variables (W : set X) (mu_ eta_ : nat -> set X -> \bar R) (G : nat -> set X).
Local Notation good_weight i := (measure_restrict (mu_ i) (G i)).
Local Notation local_variation i := (measure_restrict (eta_ i) W).
Local Notation ratio i p := (allard_ratio_set W (good_weight i) (local_variation i) p).
Local Notation carrier i p :=
  (measure_support (measure_restrict (good_weight i) (ratio i p))).

Theorem allard_5_4_centres_from_support (a : X) (D : R) (p : nat) :
  (forall i, is_measure (mu_ i)) -> 0 < D -> B a (2*D) `<=` W ->
  limn_einf (fun i => metric_set_distance_infimum [set a] (carrier i p)) = 0%E ->
  forall N e, 0 < e -> exists i y, (N <= i)%N /\ mdist a y < e /\
      B y D `<=` W /\ G i y /\
      forall r, 0 < r -> r < D -> (eta_ i (B y r) <= p%:R%:E * mu_ i (B y r))%E.
Proof.
move=> measure_mu D0 in_W lower N e e0.
pose v := Num.min D e / 2.
have v0 : 0 < v by rewrite /v divr_gt0 ?lt_min ?D0 ?e0 ?ltr0n.
have two_v : 2*v = Num.min D e by rewrite /v mulrCA mulfV ?pnatr_eq0 // mulr1.
have vD : 2*v <= D by rewrite two_v ge_min lexx.
have ve : 2*v <= e by rewrite two_v ge_min lexx orbT.
pose f i := metric_set_distance_infimum [set a] (carrier i p).
have some_i : exists2 i, (N <= i)%N & (f i < v%:E)%E.
  apply: contrapT=> none.
  have h : (v%:E <= einfs f N)%E.
    apply: le_ereal_inf_tmp=> _ [i Ni <-].
    rewrite leNgt; apply/negP=> smaller; apply: none; by exists i.
  have h' : (einfs f N <= limn_einf f)%E.
    rewrite limn_einfE; apply: ereal_sup_ubound; by exists N.
  by move: (le_trans h h'); rewrite /f lower lee_fin leNgt v0.
have [i Ni near_support] := some_i.
have [b bs near_b] : exists2 b, carrier i p b & mdist a b < v.
  apply: contrapT=> none.
  have h : (v%:E <= f i)%E.
    apply: extended_real_inf_greatest=> _ [x [xa [b [bs ->]]]].
    change (x = a) in xa; subst x.
    rewrite lee_fin leNgt; apply/negP=> near_b; apply: none; by exists b.
  by move: (lt_le_trans near_support h); rewrite ltxx.
pose rho := measure_restrict (good_weight i) (ratio i p).
have measure_rho : is_measure rho :=
  measure_restrict_is_measure (measure_restrict_is_measure (measure_mu i) (G i)) (ratio i p).
pose O := metric_open_ball b v.
have open_O := @metric_open_ball_open R X b v.
have in_O : O b by rewrite /O /metric_open_ball /= mdistxx.
have positive := (measure_support_positive_neighborhood measure_rho
  (measure_support_specification rho) b).1 bs O open_O in_O.
have [y [Gy [ratio_y Oy]]] : exists y, (G i `&` (ratio i p `&` O)) y.
  apply: contrapT=> none.
  have empty : G i `&` (ratio i p `&` O) = set0.
    by apply/seteqP; split=> y // inside; apply: none; exists y.
  by move: positive; rewrite /rho /measure_restrict empty (measure_empty (measure_mu i)) ltxx.
have ay : mdist a y < 2*v.
  apply: le_lt_trans (metric_triangle a b y) _.
  have h := ltrD near_b Oy.
  by rewrite mulr_natl mulr2n.
have ball_inside : B y D `<=` W.
  move=> x yx; apply: in_W.
  have h := le_trans (metric_triangle a y x) (lerD (ltW (lt_le_trans ay vD)) yx).
  by change (is_true (mdist a x <= 2*D)); rewrite mulr_natl mulr2n.
have distance : (D%:E <= metric_set_distance_infimum [set y] (~` W))%E.
  apply: extended_real_inf_greatest=> _ [z [zy [x [outside ->]]]].
  change (z = y) in zy; subst z.
  rewrite lee_fin leNgt; apply/negP=> close_x; apply: outside.
  exact: ball_inside x (ltW close_x).
exists i, y; split=> //; split; first exact: lt_le_trans ay ve.
split=> //; split=> // r r0 rD.
have inside_r : B y r `<=` W.
  move=> x hx; exact: ball_inside x (le_trans hx (ltW rD)).
have strict : (r%:E < metric_set_distance_infimum [set y] (~` W))%E.
  apply: lt_le_trans _ distance; by rewrite lte_fin.
have h := ratio_y.2 r r0 strict.
rewrite (measure_restrict_subset_value _ inside_r) in h.
apply: le_trans h _; apply: lee_wpmul2l; first by rewrite lee_fin ler0n.
by apply: (measure_mono (measure_mu i))=> x [].
Qed.

End WeakDensityCentres.
