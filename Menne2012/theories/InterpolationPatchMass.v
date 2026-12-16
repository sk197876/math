(** Menne (2012), proof of Lemma 6.3, p. 38. The local
    intersections have the required volume and keep at
    least half of it in the averaging subset A. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import EuclideanInnerProduct InnerMetric InnerNormedTopology InnerNorm
  MetricClosedBalls CoveringFamilyUP EuclideanBallVolume EuclideanLebesgueDimensions EuclideanLebesgueBoxes TopologicalBorel
  MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure.
From Menne2012 Require Import InterpolationBallIntersection InterpolationCoverScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationPatchMass.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation U := (@metric_open_ball R X).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variables (a b : X) (r lambda : R) (A : set X).
Local Notation rho := (@menne_6_3_cover_scale R m lambda).
Local Notation E := (U a r `&` U b rho).

Theorem menne_6_3_patch_measure_bounds :
  (0 < m)%N -> 0 < lambda -> 0 < r -> lambda <= omega*r^+m/2 -> U a r b ->
  measure_measurable Leb A -> (Leb (U a r `\` A) <= lambda%:E)%E ->
  measure_measurable Leb E /\ measure_measurable Leb (A `&` E) /\
  exists v w : R, Leb E = v%:E /\ Leb (A `&` E) = w%:E /\
    2*lambda <= v <= (2:R)^+m.+1*lambda /\ v/2 <= w <= v /\ lambda <= w.
Proof.
move=> dim lambda0 r0 lambda_cap inside measured_A missing.
have measure_Leb := @euclidean_lebesgue_is_measure R m.
have [_ [rho_range [full_volume half_volume]]] := @menne_6_3_cover_scale_calculation R m lambda r dim lambda0 r0 lambda_cap.
have /andP[rho0 rho_cap] := rho_range.
have volume x t : 0 < t -> Leb (U x t) = (omega*t^+m)%:E.
  move=> t0; have same : U x t = [set y : X | `|y-x| < t].
    by apply/seteqP; split=> y; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE inner_norm_topologyE.
  by rewrite same euclidean_ball_measure.
have measured_E : measure_measurable Leb E.
  apply: euclidean_borel_measurable; apply: open_borel_set.
  exact: openI (metric_open_ball_open a r) (metric_open_ball_open b rho).
have measured_AE := measure_measurable_intersection measure_Leb measured_A measured_E.
split=> //; split=> //.
have E_upper := @measure_mono R X Leb measure_Leb E (U b rho) (fun x hx => hx.2).
rewrite volume // full_volume in E_upper.
have E_finite : Leb E \is a fin_num.
  rewrite ge0_fin_numE ?measure_nonnegative //.
  exact: le_lt_trans E_upper (ltry _).
have AE_upper := @measure_mono R X Leb measure_Leb (A `&` E) E (fun x hx => hx.2).
have AE_finite : Leb (A `&` E) \is a fin_num.
  rewrite ge0_fin_numE ?measure_nonnegative //.
  exact: le_lt_trans (le_trans AE_upper E_upper) (ltry _).
pose v := fine (Leb E).
pose w := fine (Leb (A `&` E)).
have v_value : Leb E = v%:E := esym (fineK E_finite).
have w_value : Leb (A `&` E) = w%:E := esym (fineK AE_finite).
pose centre := menne_6_2_centre a b rho.
have sub := @menne_6_2_ball_intersection R m a b r rho rho_range inside.
have lower := @measure_mono R X Leb measure_Leb (U centre (rho/2)) E sub.
have half0 : 0 < rho/2 by rewrite divr_gt0 ?ltr0n.
rewrite (volume centre (rho/2) half0) half_volume v_value lee_fin in lower.
have diff_le := @measure_mono R X Leb measure_Leb (E `\` A) (U a r `\` A)
  (fun x hx => conj hx.1.1 hx.2).
have cap := le_trans diff_le missing.
have sum := leeD (lexx (Leb (A `&` E))) cap.
have partition : (Leb E = Leb (A `&` E)+Leb (E `\` A))%E.
  by rewrite [A `&` E]setIC; exact: measured_A E.
rewrite -partition v_value w_value -EFinD lee_fin in sum.
rewrite v_value lee_fin in E_upper.
rewrite w_value v_value lee_fin in AE_upper.
exists v,w; split=> //; split=> //; split; first by rewrite lower E_upper.
have hl : lambda <= v/2 by rewrite ler_pdivlMr ?ltr0n // mulrC.
have midpoint : v/2 <= w.
  have h : v <= w+v/2 := le_trans sum (lerD (lexx _) hl).
  have equal : v = v/2+v/2 by field.
  by rewrite {1}equal lerD2r in h.
split; first by rewrite midpoint AE_upper.
exact: le_trans hl midpoint.
Qed.

End InterpolationPatchMass.
