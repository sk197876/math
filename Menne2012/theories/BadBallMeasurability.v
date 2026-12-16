(** Menne (2012), Lemma 3.14(2), pp. 16–17, used in Lemma 5.7(2).
    A strict bad-ball inequality persists at a slightly larger radius.
    The rational radius and rational mass thresholds give a countable
    Borel description. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology lra.
From Federer Require Import MetricClosedBalls MeasureUP MeasureBasic
  MeasureDerivationContext CoveringFamilyLaws ClosedBallMeasureContinuity
  ExtendedRealReciprocalBounds ExtendedRealOrderTopology TopologicalBorel
  BorelFamilyBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BadBallMeasurability.
Variables (R : realType) (X : metricType R).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation Mass := (set X -> \bar R).

Lemma menne_closed_ball_strict_upper_open (mu : Mass) (r : R) (c : \bar R) :
  is_derivation_measure mu -> 0 <= r ->
  open [set x | (mu (Ball x r) < c)%E].
Proof.
move=> hmu hr; rewrite openE=> a ha.
have [e [positive_e bound]] := closed_ball_mass_right_neighbourhood hmu hr ha.
apply: (metricType_numDomainType.nbhs_mdistP a _).2.
exists e=> // x hx.
apply: le_lt_trans _ bound.
apply: (measure_mono (derivation_measure_law hmu))=> z hz.
have triangle := metric_triangle a x z.
by rewrite [r + e]addrC; exact: le_trans triangle (lerD (ltW hx) hz).
Qed.

Lemma menne_closed_ball_strict_lower_borel (mu : Mass) (r c : R) :
  is_derivation_measure mu -> 0 <= r ->
  borel_set [set x | (c%:E < mu (Ball x r))%E].
Proof.
move=> hmu hr.
pose A n := [set x | (mu (Ball x r) < (c + (n.+1%:R : R)^-1)%:E)%E].
have e : [set x | (c%:E < mu (Ball x r))%E] = ~` \bigcap_n A n.
  apply/seteqP; split=> x.
  - move=> lower all_upper.
    have upper : (mu (Ball x r) <= c%:E)%E.
      apply: extended_real_reciprocal_upper_bound=> n.
      exact: ltW (all_upper n I).
    have hyp : (c%:E < mu (Ball x r))%E := lower.
    by move: hyp; rewrite ltNge upper.
  - move=> some_upper.
    change (c%:E < mu (Ball x r))%E.
    rewrite ltNge; apply/negP=> upper.
    apply: some_upper=> n _.
    apply: le_lt_trans upper _.
    by rewrite lte_fin ltrDl invr_gt0 ltr0n.
rewrite e; apply: borel_set_complement.
apply: borel_set_countable_intersection (countableP _) _ _.
- by exists 0%N.
- move=> n _; apply: open_borel_set.
  exact: menne_closed_ball_strict_upper_open hmu hr.
Qed.

Local Lemma closed_ball_mass_finite (mu : Mass) x r :
  is_derivation_measure mu -> 0 <= r -> mu (Ball x r) \is a fin_num.
Proof.
move=> hmu hr.
rewrite (ge0_fin_numE (measure_nonnegative (derivation_measure_law hmu) _)).
exact: (@derivation_measure_bounded_finite R X mu hmu (Ball x r)
  (@covering_closed_ball_bounded R X x r hr)).
Qed.

Theorem menne_bad_ball_locus_borel (mu nu : Mass) (v : R -> R) (rmax : R) :
  is_derivation_measure mu -> is_derivation_measure nu ->
  (forall a b, 0 <= a -> a <= b -> v a <= v b) ->
  (forall a c, 0 <= a -> v a < c -> exists2 b, a < b & v b < c) ->
  borel_set [set x | exists r, 0 < r < rmax /\
    v (fine (mu (Ball x r))) < fine (nu (Ball x r))].
Proof.
move=> hmu hnu mono_v right_v.
pose C := [set p : rat * rat * rat |
  (0 < (ratr p.1.1 : R) < rmax) /\ v (ratr p.1.2) < ratr p.2].
pose F (p : rat * rat * rat) := [set x |
  (mu (Ball x (ratr p.1.1)) < (ratr p.1.2 : R)%:E)%E /\
  ((ratr p.2 : R)%:E < nu (Ball x (ratr p.1.1)))%E].
have e : [set x | exists r, 0 < r < rmax /\
    v (fine (mu (Ball x r))) < fine (nu (Ball x r))]
    = \bigcup_(p in C) F p.
  apply/seteqP; split=> x.
  - move=> [r [/andP [hr hrmax] bad]].
    pose m := fine (mu (Ball x r)).
    pose n := fine (nu (Ball x r)).
    have m_nonnegative : 0 <= m := fine_ge0
      (measure_nonnegative (derivation_measure_law hmu) _).
    have [b lower_b upper_b] := right_v m n m_nonnegative bad.
    have [s [ms sb]] := @extended_rationals_order_dense R m%:E b%:E
      (ltac:(by rewrite lte_fin)).
    rewrite !lte_fin in ms sb.
    have hvs : v (ratr s) < n := le_lt_trans
      (mono_v _ _ (le_trans m_nonnegative (ltW ms)) (ltW sb)) upper_b.
    have [t [vt tn]] := @extended_rationals_order_dense R (v (ratr s))%:E n%:E
      (ltac:(by rewrite lte_fin)).
    rewrite !lte_fin in vt tn.
    have [d [hd m_upper]] := @closed_ball_mass_right_neighbourhood
      R X mu x r (ratr s)%:E hmu (ltW hr)
      (ltac:(by rewrite -(fineK (@closed_ball_mass_finite mu x r hmu (ltW hr)))
        lte_fin)).
    have rmid : r < Num.min (r + d) rmax by rewrite lt_min ltrDl hd hrmax.
    have [q [rq qr]] := @extended_rationals_order_dense R r%:E
      (Num.min (r + d) rmax)%:E (ltac:(by rewrite lte_fin)).
    rewrite !lte_fin in rq qr.
    move: qr; rewrite lt_min=> /andP [qrd qrmax].
    exists (q,s,t).
    + by split=> //; apply/andP; split=> //; exact: lt_trans hr rq.
    + split=> /=.
      * have subset_large : Ball x (ratr q) `<=` Ball x (r + d).
          by move=> z hz; exact: le_trans hz (ltW qrd).
        exact: le_lt_trans (measure_mono (derivation_measure_law hmu)
          subset_large) m_upper.
      * have subset_small : Ball x r `<=` Ball x (ratr q).
          by move=> z hz; exact: le_trans hz (ltW rq).
        apply: lt_le_trans _
          (measure_mono (derivation_measure_law hnu) subset_small).
        by rewrite -(fineK (@closed_ball_mass_finite nu x r hnu (ltW hr))) lte_fin.
  - move=> [[[q s] t] /=[/andP [hq hqr] vst] /=[ms tn]].
    exists (ratr q); split; first by apply/andP.
    rewrite -(fineK (@closed_ball_mass_finite mu x (ratr q) hmu (ltW hq)))
      lte_fin in ms.
    rewrite -(fineK (@closed_ball_mass_finite nu x (ratr q) hnu (ltW hq)))
      lte_fin in tn.
    apply: le_lt_trans (mono_v _ _ _ (ltW ms)) (lt_trans vst tn).
    exact: fine_ge0 (measure_nonnegative (derivation_measure_law hmu) _).
have borel_F p : C p -> borel_set (F p).
  move=> [range_p _].
  have hp : (0 < (ratr p.1.1 : R)) := (andP range_p).1.
  apply: (borel_family_binary_intersection (borel_sets_family X)).
  - apply: open_borel_set.
    exact: menne_closed_ball_strict_upper_open hmu (ltW hp).
  - exact: menne_closed_ball_strict_lower_borel hnu (ltW hp).
rewrite e.
exact (@borel_set_countable_union X _ C F (countableP _) borel_F).
Qed.

End BadBallMeasurability.
