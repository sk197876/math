(** OpenAI (2026), Corollary 2.8. The number of enlarged
    balls through a point. See blueprint lt:weightedballs. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp cardinality classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import CoveringFamilyUP MetricClosedBalls EuclideanInnerProduct InnerMetric.
From Federer Require Import EuclideanUniformBallPacking BoundedRadiusFivefoldCover.
From OpenAI2026aer Require Import GaussianRadius.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope card_scope.

Section GaussianPacking.
Variables (R : realType) (m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Variables (x : X) (s t : R).
Local Notation B := (@metric_open_ball R X).
Local Notation C := (@metric_closed_ball R X).
Local Notation r := (aer_gaussian_radius x s).
Local Notation h y := (r y/24).
Local Notation I := (C x (t*s)).
Local Notation O := (C x ((t+1)*s)).
Local Notation disjoint S := (forall y z, S y -> S z -> y != z ->
  forall w, C y (h y) w -> C z (h z) w -> False).
Hypothesis sp : 0 < s.

(** Source for [aer_gaussian_core]: blueprint lt:weightedballs.
    A fivefold enlargement of the disjoint closed balls lies
    in the open ball used for the scalar estimate. *)
Lemma aer_gaussian_core y :
  [ /\ 0 < h y, h y <= r y & C y (5*h y) `<=` B y (r y/4) ].
Proof.
have pos := (andP (aer_gaussian_radius_range x sp y)).1.
split; first by rewrite divr_gt0.
- by rewrite ler_pdivrMr //; apply: (ler_peMr (ltW pos)); rewrite ler1n.
move=> z hz; apply: (le_lt_trans hz); by lra.
Qed.

(** Source for [aer_gaussian_packing]: blueprint
    eq:lt:weighted-scalar. The disjoint balls for the enlarged
    balls through z have radii at least half the radius at z.
    They lie in the ball of fifty times that radius. *)
Theorem aer_gaussian_packing (S : set X) (z : X) :
  disjoint S -> (forall y, S y -> C y (r y) z) ->
  finite_set S /\ ((#|` fset_set S|)%:R : R) <= 100^+m.
Proof.
move=> separate hit.
have hpos := (andP (aer_gaussian_radius_range x sp z)).1.
have hp := divr_gt0 hpos (ltr0n R 24).
have lp := divr_gt0 hp (ltr0n R 2).
have up := mulr_ge0 (ler0n R 50) (ltW hp).
have near y (sy : S y) := le_trans (hit _ sy) (andP (aer_gaussian_radius_range x sp y)).2.
have lower y (sy : S y) : h z/2 <= h y.
  have le := near _ sy; rewrite metric_sym in le.
  have twice := aer_gaussian_radius_double x sp le.
  by lra.
have contain y (sy : S y) : C y (h y) `<=` C z (50*h z).
  move=> w hw; apply: (le_trans (metric_triangle z y w)).
  have yz := hit _ sy.
  have twice := aer_gaussian_radius_double x sp (near _ sy).
  rewrite metric_sym; apply: (le_trans (lerD yz hw)); by lra.
split; first exact (euclidean_uniform_ball_packing_finite lp lower contain separate).
have bd := euclidean_uniform_ball_packing_bound lp up lower contain separate.
have eq : 50*h z = 100*(h z/2) by lra.
by rewrite eq [(100*_)^+m]exprMn (ler_pM2r (exprn_gt0 m lp)) in bd.
Qed.
(** Source for [aer_gaussian_cover]: blueprint lt:weightedballs,
    eq:lt:weighted-scalar. The lower bound on the radii in
    the given region makes the selected family finite. *)
Theorem aer_gaussian_cover :
  0 <= t ->
  exists S : set X, [ /\ finite_set S, S `<=` I, disjoint S &
    forall z, I z -> exists y, S y /\ B y (r y/4) z ].
Proof.
move=> tn.
have pos y (_ : I y) : 0 < h y by have [p0 _ _] := aer_gaussian_core y.
have hi y (_ : I y) : h y <= s.
  have [_ le _] := aer_gaussian_core y.
  exact (le_trans le (andP (aer_gaussian_radius_range x sp y)).2).
have bound : exists M, forall y, I y -> h y <= M by exists s.
have raw := bounded_radius_disjoint_fivefold_cover pos bound.
destruct raw as [S [sub [dis cover]]].
have sep : disjoint S.
  move=> y z sy sz /eqP ne w hy hz.
  have both : (C y (h y) `&` C z (h z)) w := conj hy hz.
  by rewrite (dis _ _ sy sz ne) in both.
have tp : 0 < 1+t by apply: (lt_le_trans ltr01); rewrite lerDl.
have lp := divr_gt0 (divr_gt0 sp tp) (ltr0n R 24).
have low y (sy : S y) : s/(1+t)/24 <= h y.
  exact (ler_wpM2r (ltW (ltac:(by rewrite invr_gt0) : 0 < (24:R)^-1))
    (aer_gaussian_radius_lower sp (sub _ sy))).
have outer y (sy : S y) : C y (h y) `<=` O.
  have [_ le _] := aer_gaussian_core y.
  move=> z hz; apply: (aer_gaussian_enclosure sp (sub _ sy)).
  exact (le_trans hz le).
exists S; split=> //.
- exact (euclidean_uniform_ball_packing_finite lp low outer sep).
move=> z iz; have [y sy near] := cover _ iz.
have [_ _ inc] := aer_gaussian_core y.
by exists y; split=> //; exact (inc z near).
Qed.
End GaussianPacking.
