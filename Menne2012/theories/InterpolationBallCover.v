(** Menne (2012), proof of Lemma 6.3, p. 38. Choose a maximal
    family of pairwise disjoint half-radius insets. Their positive
    common lower mass makes the family finite. Maximality gives a
    cover by the corresponding full-radius insets. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology cardinality.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  CoveringFamilyUP MetricClosedBalls EuclideanBallVolume EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  TopologicalBorel MeasureUP MeasureBasic MeasureDisjointSupport
  NonnegativeSum NonnegativeSumConstant CountablyClosedFamilyUP
  MaximalDisjointFamilyUP MaximalDisjointFamilySealed MaximalDisjointFamilyInsertion.
From Menne2012 Require Import InterpolationBallIntersection InterpolationBallPacking.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope fset_scope.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationBallCover.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation U x r := (@metric_open_ball R X x r).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Variables (a : X) (r rho : R).
Local Notation E b t := (U a r `&` U b t).

Theorem menne_6_3_maximal_inset_cover : 0 < rho <= 2*r ->
  exists S : {fset X},
    (forall b, b \in S -> U a r b) /\
    (forall b c, b \in S -> c \in S -> b != c -> forall y, E b (rho/2) y -> E c (rho/2) y -> False) /\
    U a r `<=` \bigcup_(b in [set` S]) E b rho.
Proof.
move=> /andP[rho0 rho_r].
have r0 : 0 < r.
  by move: (lt_le_trans rho0 rho_r); rewrite -{1}(mulr0 (2:R)) ltr_pM2l ?ltr0n.
pose t := rho/2.
have t0 : 0 < t by rewrite /t divr_gt0 ?ltr0n.
have t_rho : t <= rho by rewrite /t ler_pdivrMr ?ltr0n // mulr_natr mulr2n lerDl (ltW rho0).
have t_range : 0 < t <= 2*r by rewrite t0 (le_trans t_rho rho_r).
pose D b := E b t.
pose P := D @` U a r.
pose G := @MaximalDisjointFamily.value X P.
have maximal := @MaximalDisjointFamily.laws X P.
have members F : G F -> exists b, U a r b /\ D b = F.
  by move=> GF; have [b Ub eq_F] := maximal_disjoint_family_members maximal GF; exists b.
have representatives F : exists b, G F -> U a r b /\ D b = F.
  case: (pselect (G F))=> [GF|not_G].
  - have [b hb] := members F GF; by exists b.
  - by exists a; move=> GF; exfalso; exact: not_G GF.
have [centre choose_centre] := choice representatives.
have volume b s : 0 < s -> Leb (U b s) = (omega*s^+m)%:E.
  move=> s0.
  have compare : U b s = [set y : X | `|y-b| < s].
    by apply/seteqP; split=> y; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE inner_norm_topologyE.
  by rewrite compare euclidean_ball_measure.
have lower F : G F -> ((omega*(t/2)^+m)%:E <= Leb F)%E.
  move=> GF; have [b [Ub equal]] := members F GF.
  rewrite -equal.
  have sub := @menne_6_2_ball_intersection R m a b r t t_range Ub.
  rewrite -(volume (menne_6_2_centre a b t) _ (divr_gt0 t0 (ltr0n R 2))).
  exact: (@measure_mono R X Leb LM (U (menne_6_2_centre a b t) (t/2)) (D b) sub).
have contained F : G F -> F `<=` U a r.
  by move=> GF; have [b [_ <-]] := members F GF; move=> y [].
have measured F : G F -> measure_measurable Leb F.
  move=> GF; have [b [_ <-]] := members F GF.
  apply: euclidean_borel_measurable; apply: open_borel_set.
  exact: openI (metric_open_ball_open a r) (metric_open_ball_open b t).
have disjoint := maximal_disjoint_family_disjoint maximal.
have finite_G : finite_set G.
  apply: contrapT=> infinite_G.
  have sum_upper := @measure_disjoint_sum_bound R X [the choiceType of set X] Leb LM (U a r) G id
    contained measured disjoint.
  have sum_lower := @nonnegative_sum_mono R [the choiceType of set X] G
    (fun _ => (omega*(t/2)^+m)%:E) Leb lower.
  have mass0 : 0 < omega*(t/2)^+m := mulr_gt0 (@euclidean_unit_ball_volumeE R m).2
    (exprn_gt0 m (divr_gt0 t0 (ltr0n R 2))).
  have impossible := le_trans sum_lower sum_upper.
  rewrite (nonnegative_sum_infinite_constant mass0 infinite_G) (volume a _ r0) in impossible.
  by move: (le_lt_trans impossible (ltry _)); rewrite ltxx.
pose centres := centre @` G.
have finite_centres := finite_image centre finite_G.
pose S := fset_set centres.
have membership : [set` S] = centres := fset_setK finite_centres.
exists S.
split.
- move=> b; change ([set` S] b -> U a r b); rewrite membership.
  by move=> [F GF <-]; exact: (choose_centre F GF).1.
split.
- move=> b c bS cS.
  have b_in : [set` S] b := bS.
  have c_in : [set` S] c := cS.
  rewrite membership in b_in c_in.
  move: b_in c_in => [F GF <-] [H GH <-] /eqP unequal y by' cy.
  have [Ub Fb] := choose_centre F GF.
  have [Uc Hc] := choose_centre H GH.
  have different : F <> H by move=> same; apply: unequal; rewrite same.
  have overlap : (F `&` H) y by rewrite -Fb -Hc; split.
  by move: overlap; rewrite (disjoint F H GF GH different).
move=> x Ux.
have eligible : P (D x) by exists x.
have meets : exists F y, G F /\ F y /\ D x y.
  apply: contrapT=> none.
  have separated F : G F -> F `&` D x = set0.
    move=> GF; apply/seteqP; split=> y; last by case.
    by move=> [Fy Dy]; exfalso; apply: none; exists F, y.
  have empty := maximal_disjoint_family_no_new_piece maximal eligible separated.
  have in_own : D x x by split=> //; rewrite /metric_open_ball /mkset mdistxx.
  by move: in_own; rewrite empty.
have [F [y [GF [Fy [_ xy]]]]] := meets.
have [Ub Fb] := choose_centre F GF.
have inset_y : D (centre F) y by rewrite Fb.
have by' : U (centre F) t y := inset_y.2.
exists (centre F); first by rewrite membership; exists F.
split; first exact: Ux.
apply: le_lt_trans (metric_triangle (centre F) y x) _.
rewrite (metric_sym y x) [ltRHS](splitr rho); exact: ltrD by' xy.
Qed.

Theorem menne_6_3_inset_cover : 0 < rho <= 2*r ->
  exists S : {fset X},
    (forall b, b \in S -> U a r b) /\
    U a r `<=` \bigcup_(b in [set` S]) E b rho /\
    forall x, (#|`[fset b in S | `[< exists y, E x rho y /\ E b rho y >]]| <= 2^(4 * m))%N.
Proof.
move=> range.
have [S [inside [disjoint covers]]] := menne_6_3_maximal_inset_cover range.
exists S; split=> //; split=> // x.
pose neighbours := [fset b in S | `[< exists y, E x rho y /\ E b rho y >]].
have in_S b : b \in neighbours -> b \in S by rewrite /neighbours inE=> /andP[].
have meets b : b \in neighbours -> exists y, E x rho y /\ E b rho y.
  by rewrite /neighbours inE=> /andP[ _ /asboolP].
exact: (@menne_6_3_inset_overlap_bound R m a x r rho neighbours range
  (fun b hb => inside b (in_S b hb)) meets
  (fun b c hb hc => disjoint b c (in_S b hb) (in_S c hc))).
Qed.

End InterpolationBallCover.
