(** OpenAI (2026), Lemma 2.7. Estimate the mass over
    centres for which some enlargement has excessive energy. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic.
From Federer Require Import IndexedBallSelection EuclideanMetricSeparability
  BallCoverMeasureBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DescentCover.
Variables (R : realType) (m : nat) (X : choiceType).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation B := (@metric_open_ball R Y).
Local Notation C := (@metric_closed_ball R Y).
Variable psi : Y -> X.
Local Notation patch y r := (psi @` (B y r)).
Variables (tau nu : set X -> \bar R).
Hypotheses (mt : is_measure tau) (mn : is_measure nu).
Variable A : set Y.
Hypotheses (inj : forall x y, A x -> A y -> psi x = psi y -> x = y)
  (meas : forall y r, B y r `<=` A -> measure_measurable tau (patch y r)).

(** Source for [aer_descent_cover]: blueprint lt:config,
    eq:lt:increment-two and eq:lt:config-moment. Select
    disjoint balls at the first crossings of an energy level.
    The charge is on the open balls. The fivefold dilations
    used to cover the centres are closed. *)
Theorem aer_descent_cover (T : set Y) (c L : R) :
  0 <= c ->
  (forall y, T y -> exists r : R,
    [ /\ 0 < r <= L, B y r `<=` A &
      (nu (psi @` C y (5*r)) <= c%:E * tau (patch y r))%E ]) ->
  (nu (psi @` T) <= c%:E * tau (psi @` A))%E.
Proof.
move=> cn balls.
pose I := [the choiceType of (Y * R)%type].
pose centre := fun i : I => i.1.
pose radius := fun i : I => i.2.
pose F := [set i : I | [ /\ T i.1, 0 < i.2 <= L, B i.1 i.2 `<=` A &
  (nu (psi @` C i.1 (5*i.2)) <= c%:E * tau (patch i.1 i.2))%E ]].
have pos i : F i -> 0 < radius i by move=> [_ /andP[hi _] _ _].
have bound : exists M, forall i, F i -> radius i <= M.
  by exists L=> i [_ /andP[_ hi] _ _].
have raw :=
  @indexed_bounded_radius_disjoint_fivefold_cover R Y I F centre radius
    (euclidean_metric_separable R m) pos bound.
destruct raw as [J [sub [count [dis [_ cov]]]]].
have inc : T `<=` centre @` F.
  move=> y ty; have [r [rr be low]] := balls y ty.
  by exists (y,r)=> //; split.
apply: (@disjoint_reference_cover_measure_bound R X I tau nu (psi @` T) (psi @` A)
  J (fun i => patch i.1 i.2) (fun i => psi @` C i.1 (5*i.2))
  c mt mn cn count).
- move=> x [y ty <-]; have [i ji cy] := cov y (inc y ty).
  by exists i=> //; exists y.
- move=> i ji x [y by' <-]; have [_ _ ba _] := sub i ji.
  by exists y=> //; exact (ba _ by').
- by move=> i ji; have [_ _ ba _] := sub i ji; exact (@meas _ _ ba).
- move=> i j ji jj ne; apply/seteqP; split=> // x [[y yi <-] [z zj same]].
  have [_ _ bi _] := sub i ji; have [_ _ bj _] := sub j jj.
  have eq : z = y := @inj z y (bj _ zj) (bi _ yi) same.
  subst z.
  have empty := dis i j ji jj ne.
  have both : (C (centre i) (radius i) `&` C (centre j) (radius j)) y :=
    conj (ltW yi) (ltW zj).
  by rewrite empty in both.
by move=> i ji; have [_ _ _ bd] := sub i ji.
Qed.
(** Source for [aer_crossing_measure]: blueprint lt:config,
    eq:lt:increment-two. At the first scale where the energy
    exceeds u the preceding ball controls the mass of the
    fivefold dilation. *)
Theorem aer_crossing_measure (T : set Y) (u M s d : R) :
  0 < u -> 0 <= M -> (tau (psi @` A) <= (d*s^+m)%:E)%E ->
  (forall y, T y -> exists r : R, [ /\ 0 < r <= s, B y (4*r) `<=` A,
    ((u*r^+m)%:E <= tau (patch y (4*r)))%E &
    (nu (psi @` C y (5*(4*r))) <= (M*r^+m)%:E)%E ]) ->
  (nu (psi @` T) <= (M*(d/u)*s^+m)%:E)%E.
Proof.
move=> up m0 total balls.
have nn := divr_ge0 m0 (ltW up).
have ne : (0 <= (M/u)%:E)%E by rewrite lee_fin.
have cap : (nu (psi @` T) <= (M/u)%:E * tau (psi @` A))%E.
  apply: (@aer_descent_cover T (M/u) (4*s) nn)=> y ty.
  have [r [/andP [rp rs] ba lo hi]] := balls _ ty.
  exists (4*r); split=> //.
  - by rewrite mulr_gt0 ?ltr0n // ler_pM2l ?ltr0n.
  apply: (le_trans hi); apply: (le_trans _ (lee_wpmul2l ne lo)).
  by rewrite -EFinM lee_fin mulrA divfK ?gt_eqF.
apply: (le_trans cap); apply: (le_trans (lee_wpmul2l ne total)).
by rewrite -EFinM lee_fin !mulrA [M/u*d]mulrAC.
Qed.
End DescentCover.
