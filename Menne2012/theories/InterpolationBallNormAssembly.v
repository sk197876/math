(** Menne (2012), proof of Lemma 6.3, pp. 37–38.
    Assemble the actual ball and patch seminorms for q = s = 2
    and xi = 1 using the maximal disjoint half-radius cover. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology bigop ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  EuclideanBallVolume InnerMetric InnerNorm CoveringFamilyUP MetricClosedBalls TopologicalBorel
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP RealPower.
From GT2001 Require Import MollificationLpRestriction.
From Menne2012 Require Import InterpolationBallCover InterpolationCoverScale InterpolationCoverLp
  InterpolationCoverNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationBallNormAssembly.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation B := (@metric_open_ball R X).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variables (a : X) (r lambda p Gamma : R) (A : set X) (u f : X -> R).
Local Notation U := (B a r).
Local Notation rho := (@menne_6_3_cover_scale R m lambda).
Local Notation E b := (U `&` B b rho).
Local Notation L S q := (total_scalar_lp (measure_restrict Leb S) (q:R)%:E).
Local Notation N S q := (finite_total_scalar_lp_norm (measure_restrict Leb S) (q:R)%:E).
Local Notation upper := (Gamma*omega^-1*(2:R)^+(3 * m + 2)*real_power lambda (p^-1-(2:R)^-1)).
Local Notation lower := ((2:R)^+m.+1*real_power lambda ((2:R)^-1-1)).
Local Notation overlap := (2^(4 * m))%N.

Theorem menne_6_3_ltwo_ball_from_patches :
  (0 < m)%N -> 0 < lambda -> 0 < r -> lambda <= omega*r^+m/2 -> 0 <= Gamma ->
  measure_measurable Leb A -> A `<=` U -> L U 1 u -> L A 1 u -> L U 2 f ->
  (forall b, U b -> L (E b) 2 u /\ N (E b) 2 u <= upper*N (E b) 2 f+lower*N (A `&` E b) 1 u) ->
  L U 2 u /\ N U 2 u <=
    ((2:R)^+(4 * m + 1)*(Gamma*omega^-1*(2:R)^+(3 * m + 2)))*real_power lambda (p^-1-(2:R)^-1)*N U 2 f +
    (2:R)^+(5 * m + 2)*real_power lambda ((2:R)^-1-1)*N A 1 u.
Proof.
move=> dim lambda0 r0 lambda_cap Gamma0 measured_A AU Lu Lu_A Lf local.
have [_ [rho_range _]] := @menne_6_3_cover_scale_calculation R m lambda r dim lambda0 r0 lambda_cap.
have [S [inside_S [covers count]]] := @menne_6_3_inset_cover R m a r rho rho_range.
pose patch (i : S) := E (val i).
pose patch_A (i : S) := A `&` patch i.
have measured_U : measure_measurable Leb U := euclidean_borel_measurable (open_borel_set (metric_open_ball_open a r)).
have measured_patch i : measure_measurable Leb (patch i).
  exact: (euclidean_borel_measurable (open_borel_set (openI (metric_open_ball_open a r) (metric_open_ball_open (val i) rho)))).
have measured_patch_A i := measure_measurable_intersection LM measured_A (measured_patch i).
have inside i : patch i `<=` U by move=> x [].
have inside_A i : patch_A i `<=` A by move=> x [].
have cover : U `<=` \bigcup_i patch i.
  move=> x Ux; have [b bS xb] := covers x Ux.
  by exists (Sub b bS).
have cover_A : A `<=` \bigcup_i patch_A i.
  move=> x Ax; have [i _ Ux] := cover x (AU x Ax).
  by exists i; split.
have bound x : (#|[pred i : S | `[< patch i x >]]| <= overlap)%N.
  pose found := [fset b in S | `[< E b x >]]%fset.
  have size : #|`found| = #|[pred i : S | `[< patch i x >]]|.
    rewrite /found card_fset_sum1 -big_fset_condE big_seq_fsetE.
    exact: sum1_card.
  rewrite -size.
  case: (pselect (U x))=> Ux.
  - have [b _ xb] := covers x Ux.
    apply: leq_trans _ (count b).
    apply: fsubset_leq_card; apply/fsubsetP=> c.
    rewrite /found !inE; move=> /andP[cS /asboolP cx].
    by apply/andP; split=> //; apply/asboolP; exists x.
  have empty : found = fset0.
    apply/fsetP=> b; rewrite /found !inE.
    apply/negP=> /andP[_ /asboolP bx].
    exact: Ux bx.1.
  by rewrite empty cardfs0.
have bound_A x : (#|[pred i : S | `[< patch_A i x >]]| <= overlap)%N.
  apply: leq_trans _ (bound x); apply: subset_leq_card; apply/fintype.subsetP=> i.
  by move/asboolP=> h; apply/asboolP; exact: h.2.
have restriction B D (DB : D `<=` B) :
    measure_restrict (measure_restrict Leb B) D = measure_restrict Leb D.
  apply: funext=> H; rewrite /measure_restrict setIA.
  have -> : B `&` D=D by apply/seteqP; split=> x; [by move=> []|move=> Dx; split=> //; exact: DB].
  by [].
have one : 1 <= (2:R) by rewrite ler1n.
have f_patch i : L (patch i) 2 f /\ N (patch i) 2 f <= N U 2 f.
  have h := @gt_7_2_restriction_lp_bound R X (measure_restrict Leb U) (measure_restrict_is_measure LM U)
    2 one (patch i) (measure_restrict_measurable _ (measured_patch i)) f Lf.
  by rewrite (restriction _ _ (inside i)) in h.
have u_patch_A i : L (patch_A i) 1 u /\ N (patch_A i) 1 u <= N A 1 u.
  have h := @gt_7_2_restriction_lp_bound R X (measure_restrict Leb A) (measure_restrict_is_measure LM A)
    1 (lexx _) (patch_A i) (measure_restrict_measurable _ (measured_patch_A i)) u Lu_A.
  by rewrite (restriction _ _ (inside_A i)) in h.
have u_patch (i : S) := local (val i) (inside_S _ (valP i)).
have [Lu2 cover_u] := @menne_6_3_cover_scalar_lp_bounds R X _ Leb U patch overlap 2 u
  LM one measured_U measured_patch Lu.2.1 inside cover bound (fun i => (u_patch i).1).
have [_ cover_f] := @menne_6_3_cover_scalar_lp_bounds R X _ Leb U patch overlap 2 f
  LM one measured_U measured_patch Lf.2.1 inside cover bound (fun i => (f_patch i).1).
have [_ cover_u_A] := @menne_6_3_cover_scalar_lp_bounds R X _ Leb A patch_A overlap 1 u
  LM (lexx _) measured_A measured_patch_A Lu_A.2.1 inside_A cover_A bound_A (fun i => (u_patch_A i).1).
have positive V q v : L V q v -> 0 <= N V q v.
  by move=> v_L; exact: (function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (measure_restrict_is_measure LM V) q%:E) v_L).
have ranges i : 0 <= N (patch i) 2 u /\ 0 <= N (patch i) 2 f <= N U 2 f /\
    0 <= N (patch_A i) 1 u <= N A 1 u.
  split; first exact: positive _ _ _ (u_patch i).1.
  by split; apply/andP; split; [exact: positive _ _ _ (f_patch i).1|exact: (f_patch i).2|
    exact: positive _ _ _ (u_patch_A i).1|exact: (u_patch_A i).2].
have overlap1 : 1 <= (overlap%:R:R) by rewrite ler1n expn_gt0.
have upper0 : 0 <= upper.
  rewrite !mulr_ge0 ?exprn_ge0 ?real_power_nonnegative ?ler0n // invr_ge0.
  exact: ltW (@euclidean_unit_ball_volumeE R m).2.
have lower0 : 0 <= lower by rewrite mulr_ge0 ?exprn_ge0 ?real_power_nonnegative ?ler0n.
have gradient_exponent := andb_true_intro (conj one (lexx (2:R))).
have height_exponent := andb_true_intro (conj (lexx (1:R)) one).
have result := @menne_6_3_cover_norm_bound R _ 2 2 1 overlap%:R upper lower (N U 2 u) (N U 2 f) (N A 1 u)
  (fun i => N (patch i) 2 u) (fun i => N (patch i) 2 f) (fun i => N (patch_A i) 1 u)
  gradient_exponent height_exponent overlap1 upper0 lower0
  (positive _ _ _ Lu2) (positive _ _ _ Lf) (positive _ _ _ Lu_A) ranges (fun i => (u_patch i).2)
  (andP cover_u).1 (andP cover_f).2 (andP cover_u_A).2.
split=> //.
have scale : 2*(overlap%:R:R) = (2:R)^+(4 * m + 1) by rewrite natrX addn1 exprS.
have scale_lower : (2:R)^+(4 * m + 1)*(2:R)^+m.+1 = (2:R)^+(5 * m + 2).
  rewrite -exprD; congr ((2:R)^+_).
  by rewrite addnS (addnAC (4 * m)%N 1 m) addn1 addn2 [(5 * m)%N]mulSn (addnC m (4 * m)%N).
rewrite scale mulrDr in result.
have regroup : (2:R)^+(4 * m + 1)*(lower*N A 1 u) = (2:R)^+(5 * m + 2)*real_power lambda ((2:R)^-1-1)*N A 1 u.
  by rewrite !mulrA scale_lower.
rewrite regroup in result.
by rewrite !mulrA in result *.
Qed.

End InterpolationBallNormAssembly.
