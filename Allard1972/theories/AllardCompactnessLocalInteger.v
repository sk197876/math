(** Allard (1972), Lemma 6.3, pp. 457–458, for the
    restriction to an open neighbourhood of the origin.
    Choose the two comparison balls and the splitting
    constant, select the good centres, then apply the
    projected fibre bound to the weak plane limit. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact MetricSubsetBackground MeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardWeakTopology
  AllardSplittingFinal AllardCompactnessParameters AllardCompactnessWeakData
  AllardCompactnessSelectSequence AllardCompactnessLocalTiltDecay AllardCompactnessFibreLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessLocalInteger.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation F := [set x : X | P x = x].
Variables (U : set X) (d : R).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation mu W := (@local_varifold_weight R n k U W).
Local Notation eta W := (@allard_local_total_first_variation R n k U W).
Variables (V_ : nat -> set L -> \bar R) (V : set L -> \bar R).

Theorem allard_6_3_local :
  (0 < k <= n)%N -> 0 < d -> open U -> U (0 : X) ->
  (forall i, is_local_integral_varifold (V_ i)) -> (forall i, (mu (V_ i) U < +oo)%E) ->
  (forall i C, compact C -> C `<=` U -> (eta (V_ i) C < +oo)%E) ->
  allard_local_varifold V -> (forall A, V A = (d%:E * @set_varifold R n k F (inc @` A))%E) ->
  (V_ : nat -> allard_weak_space R L) @ \oo --> (V : allard_weak_space R L) ->
  limn_esup (fun i => eta (V_ i) U) = 0%E ->
  exists q : nat, d = (q%:R : R) /\ (0 < q)%N.
Proof.
move=> dim d0 open_U origin_U integral_V_ finite_mass finite_variation is_V plane weak small_variation.
have [k0 kn] := andP dim.
have [nu [lambda [nu0 lower upper /andP [lambda1 lambda2] strict]]] :=
  @allard_6_3_enlargement_parameters R k d d0.
have [gamma gamma0 splitting] := @allard_6_2 R n k lambda 1 nu k0 lambda1 (lexx _) nu0.
have [h h0 inside] := (metricType_numDomainType.nbhs_mdistP (0 : X) U).1
  (open_nbhs_nbhs (conj open_U origin_U)).
pose r := h/(2*(lambda+1)).
have lam0 : 0 < lambda := lt_trans ltr01 lambda1.
have denominator0 : 0 < 2*(lambda+1) by rewrite mulr_gt0 ?ltr0n // addr_gt0.
have r0 : 0 < r by rewrite /r divr_gt0.
have radius : (lambda+1)*r = h/2.
  have factor : r = (h/2)/(lambda+1) by rewrite /r invfM mulrA.
  by rewrite factor mulrC divfK ?gt_eqF // addr_gt0.
pose C := metric_closed_ball (0 : X) ((lambda+1)*r).
pose D := metric_closed_ball (0 : X) (lambda*r).
have hhalf : h/2 < h.
  by rewrite ltr_pdivrMr ?ltr0n // -{1}(mulr1 h) ltr_pM2l ?ltr1n.
have C_U : C `<=` U.
  move=> x Cx; have bound : mdist (0:X) x <= (lambda+1)*r := Cx.
  rewrite radius in bound; exact: (inside x (le_lt_trans bound hhalf)).
have D_C : D `<=` C by move=> x Dx; apply: le_trans Dx _; rewrite mulrDl mul1r lerDl ltW.
have D_U : D `<=` U := subset_trans D_C C_U.
have rC0 : 0 < (lambda+1)*r by rewrite mulr_gt0 // addr_gt0.
have is_V_ i := (integral_V_ i).1.
have [outside_small [i0 bound_D]] := @allard_6_3_plane_weak_bounds R n k T U V_ V d lambda gamma r
  k0 d0 lambda1 gamma0 r0 open_U D_U is_V_ is_V plane weak.
have tilt_small := @allard_6_3_local_tilt_decay R n k T U d V_ V ((lambda+1)*r) D
  k0 open_U rC0 C_U (@euclidean_closed_metric_ball_compact R n 0 (lambda*r)) D_C is_V_ is_V plane weak.
have [A [theta [good density small_var small_tilt lost]]] :=
  @allard_6_3_select_good_sequence R n k T U V_ lambda gamma r lambda1 gamma0 r0 open_U
    integral_V_ finite_mass outside_small small_variation D_U tilt_small.
have [integer positive] := @allard_6_3_from_good_centres R n k nu T U V_ V A theta d lambda gamma r i0
  dim d0 lower lambda1 gamma0 r0 strict open_U D_U integral_V_ is_V plane weak finite_variation
  (fun i => conj (good i).1 (fun x Ax => ((good i).2 x Ax).1)) lost bound_D
  (fun i x Ax => ((good i).2 x Ax).2) density small_var small_tilt splitting.
by exists nu.-1.
Qed.

End CompactnessLocalInteger.
